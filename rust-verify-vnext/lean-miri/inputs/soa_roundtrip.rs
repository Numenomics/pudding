#![allow(dead_code)]
#![cfg_attr(miri_entry, no_main)]

mod report;

#[cfg(miri_entry)]
#[unsafe(no_mangle)]
pub fn miri_start(_argc: isize, _argv: *const *const u8) -> isize {
    main();
    0
}

// Relevant GpuError variant field types from numenomics-gpu/src/device.rs.
// This local enum omits other variants and the thiserror annotations.
#[derive(Debug)]
pub enum GpuError {
    ZeroSizedBuffer { batch_size: usize, dim: usize },
    InvalidLaunchShape(String),
    LaunchDimensionOverflow { detail: String },
    ShapeMismatch { expected: usize, actual: usize },
}

// numenomics-gpu/src/vnext_soa.rs: struct and selected methods.
/// Contiguous Structure-of-Arrays (SoA) particle buffer with warp-aligned stride.
///
/// Layout is `[dim, stride]` where `stride = ceil(n_particles / warp_align) * warp_align`,
/// so element `(coord, particle)` lives at flat index `coord * stride + particle`.
/// Adjacent GPU threads (particles `p, p+1, ..., p+31`) read contiguous memory addresses
/// for every coordinate `coord`, achieving 100% coalesced warp transactions.
#[derive(Clone, Debug, PartialEq)]
pub struct SoaParticleBuffer {
    dim: usize,
    n_particles: usize,
    warp_align: usize,
    stride: usize,
    data: Vec<f64>,
}

impl SoaParticleBuffer {
    /// Allocate a zero-initialized `[dim, stride]` SoA buffer aligned to `warp_align`.
    ///
    /// # Errors
    /// Returns [`GpuError::ZeroSizedBuffer`] if `dim == 0` or `n_particles == 0`,
    /// [`GpuError::InvalidLaunchShape`] if `warp_align == 0`, or
    /// [`GpuError::LaunchDimensionOverflow`] if `dim * stride` overflows `usize`.
    pub fn new(dim: usize, n_particles: usize, warp_align: usize) -> Result<Self, GpuError> {
        if dim == 0 || n_particles == 0 {
            return Err(GpuError::ZeroSizedBuffer {
                batch_size: n_particles,
                dim,
            });
        }
        if warp_align == 0 {
            return Err(GpuError::InvalidLaunchShape(
                "warp_align must be >= 1".to_owned(),
            ));
        }
        let stride = n_particles
            .checked_add(warp_align - 1)
            .map(|x| (x / warp_align) * warp_align)
            .ok_or_else(|| GpuError::LaunchDimensionOverflow {
                detail: format!("stride alignment overflows usize (n={n_particles}, align={warp_align})"),
            })?;
        let total_len = dim
            .checked_mul(stride)
            .ok_or_else(|| GpuError::LaunchDimensionOverflow {
                detail: format!("dim * stride overflows usize ({dim} * {stride})"),
            })?;
        Ok(Self {
            dim,
            n_particles,
            warp_align,
            stride,
            data: vec![0.0; total_len],
        })
    }

    /// Construct a coalesced SoA buffer by transposing a row-major `[n_particles, dim]` AoS slice.
    ///
    /// # Errors
    /// Returns [`GpuError::ShapeMismatch`] if `aos.len() != n_particles * dim`.
    pub fn from_aos(
        aos: &[f64],
        n_particles: usize,
        dim: usize,
        warp_align: usize,
    ) -> Result<Self, GpuError> {
        let mut buf = Self::new(dim, n_particles, warp_align)?;
        let expected = n_particles
            .checked_mul(dim)
            .ok_or_else(|| GpuError::LaunchDimensionOverflow {
                detail: format!("n_particles * dim overflows usize ({n_particles} * {dim})"),
            })?;
        if aos.len() != expected {
            return Err(GpuError::ShapeMismatch {
                expected,
                actual: aos.len(),
            });
        }
        for p in 0..n_particles {
            let row_base = p * dim;
            for d in 0..dim {
                buf.data[d * buf.stride + p] = aos[row_base + d];
            }
        }
        Ok(buf)
    }

    /// Transpose this SoA buffer back to a contiguous row-major `[n_particles, dim]` AoS vector.
    #[must_use]
    pub fn to_aos(&self) -> Vec<f64> {
        let mut aos = vec![0.0; self.n_particles * self.dim];
        for p in 0..self.n_particles {
            let row_base = p * self.dim;
            for d in 0..self.dim {
                aos[row_base + d] = self.data[d * self.stride + p];
            }
        }
        aos
    }

    /// Coalesced flat index `coord * stride + particle`.
    #[inline]
    #[must_use]
    pub const fn index(&self, coord: usize, particle: usize) -> usize {
        coord * self.stride + particle
    }
}

fn main() {
    let mut report = report::Report::new();
    let input = [1.25, -0.0, -2.0, 7.5, 0.125, -112.0];
    let Ok(buffer) = SoaParticleBuffer::from_aos(&input, 3, 2, 4) else {
        panic!("buffer construction failed");
    };
    assert!(buffer.stride == 4);
    assert!(buffer.index(1, 2) == 6);
    assert!(buffer.data[3].to_bits() == 0);
    assert!(buffer.data[7].to_bits() == 0);
    let output = buffer.to_aos();
    assert!(output.len() == input.len());
    for i in 0..input.len() {
        let bits = output[i].to_bits();
        assert!(bits == input[i].to_bits());
        report.word(bits);
    }
    report.flush();
}
