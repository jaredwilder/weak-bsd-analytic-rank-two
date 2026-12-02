import FormalConjectures.Millennium.BSD

/-! /solve step 6 (/thinkbigger) shot: wire our decided point counts to the STATEMENT's own L-coefficients.
Can the kernel evaluate E32.LFunction 5 (built from localEulerFactor over adic completions)? -/

noncomputable def E32 : WeierstrassCurve ℚ := ⟨0, 0, 0, -1, 0⟩

example : E32.LFunction 5 = -2 := by
  unfold WeierstrassCurve.LFunction
  simp [ArithmeticFunction.eulerProduct]
