//! Two-dimensional validation slice of LatentGeometry. The CGTT has one driver
//! a, conditional mean a² and positive scale 1+a². This gives a varying Jacobian
//! and allows exact dyadic examples without transcendental functions in Kani.

#[derive(Clone, Copy)]
pub struct Affine {
    pub center: [f64; 2],
    /// Lower triangle (L00, L10, L11), with nonzero diagonal.
    pub lower: [f64; 3],
}

impl Affine {
    pub const IDENTITY: Self = Self {
        center: [0.0; 2],
        lower: [1.0, 0.0, 1.0],
    };

    fn apply(self, [x, y]: [f64; 2]) -> [f64; 2] {
        let [a, b, c] = self.lower;
        [self.center[0] + a * x, self.center[1] + (b * x + c * y)]
    }

    fn solve(self, point: [f64; 2]) -> [f64; 2] {
        let [a, b, c] = self.lower;
        let x = (point[0] - self.center[0]) / a;
        [x, (point[1] - self.center[1] - b * x) / c]
    }

    fn transpose(self, [x, y]: [f64; 2]) -> [f64; 2] {
        let [a, b, c] = self.lower;
        [a * x + b * y, c * y]
    }

    fn log_det(self) -> f64 {
        self.lower[0].abs().ln() + self.lower[2].abs().ln()
    }
}

#[derive(Clone, Copy)]
pub struct Geometry {
    pub inner: Affine,
    pub pre: Option<Affine>,
}

impl Geometry {
    fn outer(self) -> Affine {
        self.pre.unwrap_or(Affine::IDENTITY)
    }

    pub fn to_theta(self, y: [f64; 2]) -> [f64; 2] {
        let [a, eps] = self.inner.apply(y);
        self.outer().apply([a, a * a + (1.0 + a * a) * eps])
    }

    pub fn from_theta(self, theta: [f64; 2]) -> [f64; 2] {
        let [a, b] = self.outer().solve(theta);
        self.inner.solve([a, (b - a * a) / (1.0 + a * a)])
    }

    pub fn abs_det(self, y: [f64; 2]) -> f64 {
        let a = self.inner.apply(y)[0];
        let [p, _, q] = self.outer().lower;
        let [s, _, t] = self.inner.lower;
        (p * q * (1.0 + a * a) * s * t).abs()
    }

    /// Base log density, score at theta and provenance in, latent values out.
    /// None denotes an unnormalized target.
    pub fn pullback<P>(
        self,
        y: [f64; 2],
        lp: f64,
        grad: [f64; 2],
        provenance: Option<P>,
        normalized: bool,
    ) -> (f64, [f64; 2], Option<P>) {
        let [a, eps] = self.inner.apply(y);
        let scale = 1.0 + a * a;
        let [u, v] = self.outer().transpose(grad);
        let score = self
            .inner
            .transpose([u + 2.0 * a * (1.0 + eps) * v + 2.0 * a / scale, scale * v]);
        let affine = if normalized {
            self.outer().log_det() + self.inner.log_det()
        } else {
            0.0
        };
        (
            lp + scale.ln() + affine,
            score,
            if normalized { provenance } else { None },
        )
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn near(a: f64, b: f64, tol: f64) {
        assert!((a - b).abs() <= tol * (1.0 + b.abs()), "{a} vs {b}");
    }

    fn normal(g: Geometry, y: [f64; 2], exact: bool) -> (f64, [f64; 2], Option<u8>) {
        let [x, z] = g.to_theta(y);
        g.pullback(y, -0.5 * (x * x + z * z), [-x, -z], Some(42), exact)
    }

    #[test]
    fn inverse_determinant_and_score_against_differences() {
        for pre in [
            None,
            Some(Affine {
                center: [1.0, -0.5],
                lower: [2.0, -0.7, 1.25],
            }),
        ] {
            for shear in [0.0, 0.375] {
                let g = Geometry {
                    inner: Affine {
                        center: [0.5, -1.0],
                        lower: [1.5, shear, 0.75],
                    },
                    pre,
                };
                for i in -4..=4 {
                    for j in -4..=4 {
                        let y = [i as f64 / 4.0, j as f64 / 4.0];
                        let theta = g.to_theta(y);
                        let (lp, grad, tag) = normal(g, y, true);
                        let (hmc, g_hmc, hmc_tag) = normal(g, y, false);
                        assert_eq!((tag, hmc_tag), (Some(42), None));
                        assert_eq!(grad, g_hmc);
                        near(
                            lp - hmc,
                            (1.5_f64 * 0.75 * if pre.is_some() { 2.5 } else { 1.0 }).ln(),
                            1e-12,
                        );
                        let mut jac = [[0.0; 2]; 2];
                        for k in 0..2 {
                            near(g.from_theta(theta)[k], y[k], 1e-12);
                            near(g.to_theta(g.from_theta(y))[k], y[k], 1e-12);
                            let h = 1e-5;
                            let (mut plus, mut minus) = (y, y);
                            plus[k] += h;
                            minus[k] -= h;
                            near(
                                grad[k],
                                (normal(g, plus, true).0 - normal(g, minus, true).0) / (2.0 * h),
                                1e-7,
                            );
                            for t in 0..2 {
                                jac[k][t] =
                                    (g.to_theta(plus)[t] - g.to_theta(minus)[t]) / (2.0 * h);
                            }
                        }
                        let det = (jac[0][0] * jac[1][1] - jac[0][1] * jac[1][0]).abs();
                        near(g.abs_det(y), det, 1e-8);
                        near(
                            lp + 0.5 * (theta[0] * theta[0] + theta[1] * theta[1]),
                            det.ln(),
                            1e-8,
                        );
                    }
                }
            }
        }
    }
}
