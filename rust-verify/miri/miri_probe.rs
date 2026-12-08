// Miri UB probe. Append to crates/numenomics-algo/src/transform.rs in a scratch copy of
// numenomics@d493d01 (never in the production tree); see ../README.md.
#[cfg(test)]
mod miri_ub {
    use super::*;
    use numenomics_core::oracle::{
        CapabilitySet, DensityEvaluator, DensitySemantics, DerivativeSource, ExecutionAffinity,
        OracleDescriptor, OracleKind,
    };

    fn desc(dim: usize) -> OracleDescriptor {
        OracleDescriptor {
            name: format!("miri_{dim}"),
            dim,
            kind: OracleKind::Density(DensitySemantics::unnormalized_lebesgue()),
            affinity: ExecutionAffinity::ConcurrentWorkers,
            capabilities: CapabilitySet::LOG_DENSITY | CapabilitySet::GRAD,
            grad_source: Some(DerivativeSource::Analytical),
            hessian_source: None,
            param_names: (0..dim).map(|j| format!("t{j}")).collect(),
        }
    }

    /// AR(1)-correlated Gaussian: precision tridiagonal, heterogeneous scales.
    struct Ar1 { dim: usize, rho: f64 }
    impl Ar1 {
        fn lp_grad(&self, x: &[f64], g: &mut [f64]) -> f64 {
            let c = 1.0 / (1.0 - self.rho * self.rho);
            let s = |i: usize| 0.5 + 0.25 * (i % 4) as f64;
            let y: Vec<f64> = (0..self.dim).map(|i| (x[i] - 1.0) / s(i)).collect();
            let mut lp = -0.5 * y[0] * y[0];
            let mut gy = vec![0.0; self.dim];
            gy[0] = -y[0];
            for i in 1..self.dim {
                let r = y[i] - self.rho * y[i - 1];
                lp -= 0.5 * c * r * r;
                gy[i] -= c * r;
                gy[i - 1] += c * r * self.rho;
            }
            for i in 0..self.dim { g[i] = gy[i] / s(i); }
            lp
        }
    }
    impl DensityEvaluator for Ar1 {
        fn dim(&self) -> usize { self.dim }
        fn log_density(&mut self, x: &[f64]) -> Result<EvalOutcome<f64>, OracleError> {
            let mut g = vec![0.0; self.dim];
            Ok(EvalOutcome::Finite(self.lp_grad(x, &mut g)))
        }
    }
    impl GradEvaluator for Ar1 {
        fn log_density_grad(&mut self, x: &[f64], g: &mut [f64]) -> Result<EvalOutcome<f64>, OracleError> {
            Ok(EvalOutcome::Finite(self.lp_grad(x, g)))
        }
    }

    /// Neal funnel: v ~ N(0, 3^2), x_i | v ~ N(0, e^v).
    struct Funnel { dim: usize }
    impl Funnel {
        fn lp_grad(&self, x: &[f64], g: &mut [f64]) -> f64 {
            let v = x[0];
            let mut lp = -v * v / 18.0;
            g[0] = -v / 9.0;
            for i in 1..self.dim {
                let e = (-v).exp();
                lp += -0.5 * x[i] * x[i] * e - 0.5 * v;
                g[i] = -x[i] * e;
                g[0] += 0.5 * x[i] * x[i] * e - 0.5;
            }
            lp
        }
    }
    impl DensityEvaluator for Funnel {
        fn dim(&self) -> usize { self.dim }
        fn log_density(&mut self, x: &[f64]) -> Result<EvalOutcome<f64>, OracleError> {
            let mut g = vec![0.0; self.dim];
            Ok(EvalOutcome::Finite(self.lp_grad(x, &mut g)))
        }
    }
    impl GradEvaluator for Funnel {
        fn log_density_grad(&mut self, x: &[f64], g: &mut [f64]) -> Result<EvalOutcome<f64>, OracleError> {
            Ok(EvalOutcome::Finite(self.lp_grad(x, g)))
        }
    }

    fn op_name(a: &AffineWhitening) -> &'static str {
        match a.op {
            AffineOperator::Identity => "Identity",
            AffineOperator::Diagonal { .. } => "Diagonal",
            AffineOperator::DenseSpd { .. } => "DenseSpd",
            AffineOperator::Dplr { .. } => "Dplr",
        }
    }

    /// Drive every runtime entry point of the frozen transform and its charts.
    fn exercise(tf: &FrozenTransform) {
        let d = tf.dim;
        eprintln!(
            "MIRI_PATHS d={d} affine={} funnel_identity={} shear_identity={} charts={}",
            op_name(&tf.affine), tf.funnel.is_identity(), tf.shear.is_identity(), tf.charts.len()
        );
        let mut ws = TransformWorkspace::new(tf);
        let z: Vec<f64> = (0..d).map(|i| 0.3 * ((i as f64) - 0.4 * d as f64) / d as f64).collect();
        let ld = tf.forward_into(&z, &mut ws);
        assert!(ld.is_finite());
        let theta = ws.theta().to_vec();
        let g_theta: Vec<f64> = (0..d).map(|i| 1.0 / (1.0 + i as f64)).collect();
        let mut g_z = vec![0.0; d];
        tf.vjp_into(&z, &g_theta, &mut g_z, &mut ws);
        assert!(g_z.iter().all(|v| v.is_finite()));
        let (theta2, ld2) = tf.forward(&z);
        assert_eq!(theta, theta2);
        assert_eq!(ld.to_bits(), ld2.to_bits());
        let z_back = tf.inverse(&theta);
        for i in 0..d { assert!((z_back[i] - z[i]).abs() < 1e-6, "roundtrip {i}"); }
        let (_w, u, th3, _) = tf.forward_detailed(&z);
        let _ = tf.vjp_with_jacobian(&z, &u, &th3, &g_theta);
        for ch in &tf.charts {
            let eps = ch.scale.solve_linear(&z.iter().zip(&ch.center).map(|(a, b)| a - b).collect::<Vec<_>>());
            let back = ch.scale.apply_linear(&eps);
            let _ = ch.scale.solve_linear_transpose(&eps);
            assert!(back.iter().all(|v| v.is_finite()));
        }
    }

    #[test]
    fn miri_dense_ar1_d6() {
        let mut e = Ar1 { dim: 6, rho: 0.8 };
        let tf = build_frozen_transform(&mut e, &desc(6), 7, &Phase1Options::default()).unwrap();
        exercise(&tf);
    }

    #[test]
    fn miri_funnel_d5() {
        let mut e = Funnel { dim: 5 };
        let tf = build_frozen_transform(&mut e, &desc(5), 11, &Phase1Options::default()).unwrap();
        exercise(&tf);
    }

    #[test]
    fn miri_dplr_ar1_d140() {
        let mut e = Ar1 { dim: 140, rho: 0.9 };
        let opts = Phase1Options { max_evals: 400, ..Phase1Options::default() };
        let tf = build_frozen_transform(&mut e, &desc(140), 3, &opts).unwrap();
        exercise(&tf);
    }

    #[test]
    fn miri_philox_substream() {
        use numenomics_core::rng::*;
        let key = Philox4x32::derive_phase_key(42, PhaseDomain::Pilot);
        let _ = Philox4x32::block([1, 2, 3, 4], key);
        let mut s = Substream::new(42, PhaseDomain::Pilot, 7, 0);
        let mut buf = vec![0.0; 9];
        s.fill_normal_f64(&mut buf);
        let _ = (s.next_u32(), s.next_u64(), s.uniform_f64(), s.uniform_f64_half_open(), s.normal_f64());
        assert!(buf.iter().all(|v| v.is_finite()));
    }
}
