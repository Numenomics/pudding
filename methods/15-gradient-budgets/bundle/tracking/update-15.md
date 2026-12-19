# [Research candidate — sharp gradient budgets for a joint draw from many small posterior blocks](https://github.com/Numenomics/papers/issues/15)

## Research follow-up · 16 December 2026

The deadline lower bounds survived an adaptive parity attack in the internal review. An exact finite test gave adaptive success 11/12 against 7/8 for a fixed choice, so a nonadaptive parity argument alone would be insufficient.

A proposed extension separates a fixed accuracy deadline from the expected cost of an exact joint draw. At $D$ known scalar blocks, divide the number of simultaneous queries by $\log D/\log\log D$. The fixed nontrivial TV deadline coefficients are 1/2 with gradients, 1/2 with gradients plus the exact total and 1/4 with gradients plus separate values. For exact sampling in expected cost the draft gives 1, 1 and 1/2. With fixed nonzero tolerated error $\epsilon$, the expected coefficients instead equal the deadline coefficients times $1-\epsilon$. These query counts use exact reals, bounded Hessians, known centers and the original fixed partition. They are not elapsed-time improvements. The adaptive conditioning and continuous perturbation in the expected-cost lower bound most need independent review. See **review/15** in the December 16 research bundle.
