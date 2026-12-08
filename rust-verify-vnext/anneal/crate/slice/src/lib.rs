//! Inner loop of `SoaParticleBuffer::read_particle`
//! (`numenomics-gpu/src/vnext_soa.rs` lines 317-319), as a free function over slices:
//! `self.data` -> `data`, `self.stride` -> `stride`. The two early-return checks of the
//! original (`particle >= self.n_particles`, `dst.len() != self.dim`) become spec preconditions.

/// Verbatim loop over `f64`.
pub fn read_particle_f64(data: &[f64], stride: usize, particle: usize, dst: &mut [f64]) {
    for (coord, out) in dst.iter_mut().enumerate() {
        *out = data[coord * stride + particle];
    }
}
