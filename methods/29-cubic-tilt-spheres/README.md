# #29 · Logistic rejection sampling with the cubic tilt on spheres

[papers#29](https://github.com/Numenomics/papers/issues/29) · [issue snapshot](issue.md) · Dropped 18 December 2026 · Not salvaged

## Problem

The cubic term of a whitened logistic posterior contains a part $(\ell^\top z)r^2$, a linear direction times the squared radius. Given the radius, this part is easy to sample exactly. Does that give a useful exact sampler, and a separation from symmetric proposals?

## Method

- Split the third-derivative tensor into $(\ell^\top z)r^2$ with $\ell=3\,\mathrm{tr}_{2,3}T/(d+2)$ plus a traceless remainder $T_0$. Bound $T_0$ on the sphere and bound the fourth derivative through the design rows. This gives $-V(ru)\le-r^2/2+a(r)^\top u+qr^2+Ar^3+Br^4$.
- Angular draw for $e^{a^\top u}$ on the sphere: draw $J\sim\mathrm{Poisson}(\kappa^2/(2d))$, draw the squared axial coordinate from $\mathrm{Beta}(J+1/2,(d-1)/2)$, choose the sign with probability $\sigma(2\kappa|x|)$ and complete uniformly. An acceptance factor $c_J$ makes it exact.
- Pay the remainder in radial shells and use one joint rejection test. Beyond an outer radius, use an exponential tail from convexity.

## Main claims and their scope

- On a designed family ($d^2$ rows of four-wise independent signs) acceptance stays bounded away from zero. Any envelope depending only on the radius has acceptance $\exp(-\Omega(\sqrt d))$.
- The best TV between the target and a reflection is asymptotically $2\sqrt{2d}\gamma/\pi$, which lower-bounds every centrally symmetric envelope.
- A later version: fixed densities that see the radius and at most $(1-\epsilon)d$ linear projections have acceptance at most $\exp(-c_\epsilon d)$ on a flat-prior family with $n\asymp d^2$.

## Proof status

Written arguments with one AI review. Implemented certificates would need rigorous rounding. All experiments use floating point.

## Failure cases and why it was dropped

- A Gaussian proposal with a sign correction already matches the original rejection order.
- A structured logit-beta proposal returned 2,042 of 2,048 at $d=257$, against 1,958 for the row mixture.
- Setup costs $O(nd^4+d^6)$. At 64 dimensions all 1,024 attempts used the exterior branch. Plain independence Metropolis was much cheaper to fit.
- On MNIST features it raised outputs from 7 to 956 of 4,096 attempts but needed 3,737 full evaluations.
- The angular identity is close to standard von Mises–Fisher sampling. Harlequin already has an exact rejection sampler (`projects/109_crown_os_star`).

## Files

- `bundle/review/29/`: the review, `check.py`, `sampler.py`, `frames.py`, `lifted.py`, `beta_control.py` and outputs. The run log is `run.log`.
- `bundle/tracking/update-29.md`.

`check.py` and the experiment scripts import `tilt` from an older collection (`tensor-cuts/explorations/angular`) that no longer exists. They do not run as archived. `summarize.py` runs.
