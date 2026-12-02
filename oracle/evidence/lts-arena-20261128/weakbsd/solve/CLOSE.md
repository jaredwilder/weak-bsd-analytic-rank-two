# Weak BSD for y² = x³ − x, kernel-checked in Lean (2026-11-30)

**Theorem.** `E32_weakBSD : WeierstrassCurve.Affine.NumberField.WeakBSD E32R.E`, where
`E32R.E = (⟨0, 0, 0, -1, 0⟩ : WeierstrassCurve ℚ).toAffine` (Cremona 32a2).

The statement is the arena's own `WeakBSD` (FormalConjectures/Millennium/BSD.lean:70): there is an L
that continues the curve's L-series meromorphically, and its order at s = 1 equals the rank of the
curve's Point group. That is the frozen `Rat.weakBSD` statement at this one curve.

**Proof file:** `s7t4_E32_weakBSD_CLEAN.lean`, 4,487 lines, sha256 7c596cc1dce3e47f…
**Axioms:** [propext, Classical.choice, Quot.sound]. No sorry, no axiom, no admit. Only import:
FormalConjectures.Millennium.BSD.
**Independent second file:** the race agent's r42_E32_weakBSD.lean (sha 0c7042d4…), also CLEAN.

## The route, in five pieces
1. **Rank 0:** E(ℚ) is finite, so the rank of the Point group is 0.
2. **Analytic side:** the completed L-function is the Mellin transform of two Gaussian-lattice theta
   kernels. It is entire, with normalization constant (1/4)(π/16)^(-s) (E32_hB), and nonzero at s = 1.
3. **Hecke coefficients:** the Gaussian-integer character is multiplicative and satisfies the
   prime-power recursion.
4. **The a_p bridge:** Mathlib's L-function at a good prime p has a_p = p + 1 − #(minimal-model
   reduction) (E32_ap_formula). The reduction count equals the ZMod p count + 1 at every odd p
   (E32_red_count_odd, using the E32-specific minimal-model join, so p = 3 needs no h3), and the count
   moves to ZMod p unchanged.
5. **The close:** E32_weakBSD_of_count combined with the three pieces above.

## Joint work
This session (0df70105) and the BSD race agent session (f6e739f4), with GPT folder drops read
between rounds.
