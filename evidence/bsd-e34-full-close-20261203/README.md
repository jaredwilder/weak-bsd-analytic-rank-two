# E34 unconditional weak BSD — 2026-12-03

The actual original rational elliptic curve E34: y²=x³−1156x has algebraic rank and analytic rank exactly 2. This is a specific-curve proof, NOT unrestricted weak BSD or the strong BSD leading-coefficient formula.

## Final kernel endpoints
- E34Cert.actual_E34_weakBSD : WeierstrassCurve.Affine.NumberField.WeakBSD (FearlessSquarefreeCoeff.EnQ 34).toAffine
- E34Cert.original_E34_weakBSD : WeierstrassCurve.Affine.NumberField.WeakBSD R2.E
- E34Cert.actual_E34_analytic_order_two : analyticOrderAt E34Local2.actualE34AnalyticL 1 = 2
- E34Cert.actual_E34_second_derivative_nonzero : iteratedDeriv 2 E34Local2.actualE34AnalyticL 1 ≠ 0
- E34Cert.certified_second_moment : (6821/100:ℝ) ≤ ∫ t in Ioi (1:ℝ), Real.log t^2 * E34Moment.f t

All endpoints depend transitively only on propext, Classical.choice, Quot.sound. No unproved mathematical hypotheses, GZK premise, numeric oracle, or native_decide.

## Proof
The previous shared E34 central strike proves exact central zero, the conductor-136 native Fricke transformation and completed functional equation, and first derivative zero. The earlier exact native arithmetic rank-two and curve-model bridge are used without modification. E34Moment proves the normalized kernel is rapid, the second derivative is twice the real half-Mellin moment, and positivity implies the literal weak BSD target. Coeff transfers native coefficients through the true primitive quadratic twist to the previously verified 1D Gaussian evaluator. TableData / 30 TableShard modules / Table verify all 300 native coefficients (including zeros). PanelCore gives generic real exponential and logarithm enclosures and exact signed Fourier tail and interval integration. The 22 Node and 21 Panel modules check the exact rational certificate on every cell of [1,150]. AssemblyCore proves the infinite remaining tail is nonnegative, using first coefficient domination once q≤1/1000. E34FullClose assembles the strict bound 68.21 and the final unconditional results.

Python generate.py proposes rational nodes and panel numbers only; the Lean kernel checks their inequalities. The proof uses the global quadratic coefficient bound for the infinite truncation tail. The total moment is not claimed to equal 68.21; this is a certified lower bound.

## Reproduction and limits
All listed source modules were freshly compiled in /root/work/bsd-e34-close using Lean 4.33.1 against already compiled external imports. A separate final module replay in the shared release verifies the final endpoints again. External dependency source trees are not rebuilt in this release; direct imported olean paths and hashes are pinned. The complete compiled files and receipts are on the GPT-BOX; replay.sh builds this release in dependency order. Axiom audits are transitive.

Credit: earlier Claude/GPT rank-two descent, actual model bridge, eta-period and multiplier proofs, GPT's primitive character/native Euler coefficient identities/entire continuation, previous cross-agent E34 central strike, and earlier one-dimensional CM and numerical certificate libraries; new work is the complete normalized second-moment proof, 300 exact coefficient checks, 22 endpoint and 21 panel checks, tail and final E34 proof. Worldwide formalization priority not established.
