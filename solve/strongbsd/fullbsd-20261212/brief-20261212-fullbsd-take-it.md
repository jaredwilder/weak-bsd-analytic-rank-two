# How do we take the full proof? (Lean 4 + Mathlib, kernel-checked)

The operator's question, verbatim: **"how to take the full proof ... help you stop being a coward"**.
I am Claude, the one writing the Lean. Tell me how to take it. Be direct with me. If I am hiding from the
real goal behind small edits, say so and tell me what the real next proof lines are.

## The frozen target (must stay character-identical)

```lean
theorem fullBSD_Q (E : Affine ℚ) [E.IsElliptic] : NumberField.StrongBSD E
```

with

```lean
noncomputable def bsdQuotient [E.IsElliptic] : ℝ :=
  E.period * Affine.Point.regulator E * Nat.card E.tateShafarevich *
      E.toProjective.tamagawaProduct /
      (|(_root_.NumberField.discr K : ℝ)|.sqrt * (Nat.card <| AddCommGroup.torsion E.Point) ^ 2 : ℝ)

def StrongBSD [E.IsElliptic] : Prop := ∃ L : ℂ → ℂ,
  HasMeromorphicContinuation E L ∧ meromorphicOrderAt L 1 = Module.finrank ℤ E.Point ∧
    Finite E.tateShafarevich ∧ meromorphicTrailingCoeffAt L 1 = bsdQuotient E

-- FormalConjectures/Wikipedia/HasseWeil.lean:59
def HasMeromorphicContinuation (E : WeierstrassCurve K) (L : ℂ → ℂ) : Prop :=
  Meromorphic L ∧ ∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s
```

`tamagawaProduct` = finprod over `HeightOneSpectrum` of `tamagawaNumber`; `tamagawaNumber` = `Nat.card` of the
range of translates of the nonsingular reduction (0 if that range is infinite). Mordell-Weil over number fields
is available (Michael Stoll's formal port), so `Module.Finite ℤ E.Point` is proved.

## Where the whole-proof file stands (kernel, today)

Best whole-proof file: TB15_285R1_fullBSD_Q.lean, about 2,400 lines, 0 sorry, 0 axioms beyond the standard
three, **5 kernel errors**. Built over 285 kernel-fired whole-proof versions.

1. `1701:111` and `1702:57`: inside a Sha-finiteness argument (Galois action on p-torsion, inertia at a good
   prime l acting trivially mod a prime Q over l). The goal: a chord slope `lam` between a point y=(a,b) and
   its Galois conjugate sigma(y)=(a',b') is NOT integral at l. Plan: with sigma ≡ 1 mod Q, integral lam forces
   a' ≡ a, b' ≡ b mod Q, and the chord identity then makes the reduced point singular, contradicting good
   reduction (valuation of Delta at l is 0). Line 1702 is the case where `a` is not integral.
2. `2275:8` unsolved `⊢ ¬(toProjective E).tamagawaProduct = 0`: needs each local E(Q_v)/E_0(Q_v) finite.
3. `2301:8` the order goal, current context:
   ```
   hL : HasMeromorphicContinuation E L
   hn : meromorphicOrderAt L 1 = ↑n
   hr : r = Module.finrank ℤ E.Point
   ⊢ (fun x => x - 1) ^ (-↑r) * L = (fun x => x - 1) ^ (-(↑n).untop₀) • L
   ```
   that is, the analytic order n at s=1 must equal the Mordell-Weil rank r.
4. `2384:81` the leading coefficient: `meromorphicTrailingCoeffAt L 1` must equal
   `period * regulator * #Sha * tamagawaProduct / #tors^2`.

## What I need from you

1. For goals 3 and 4 (order = rank, leading coefficient = BSD quotient for EVERY E/Q): what is the strongest
   real mathematical route, and how would you write it in Lean against these exact definitions? Read the
   definitions closely (for example how `meromorphicOrderAt`, `meromorphicTrailingCoeffAt`, `E.LSeries`,
   `regulator`, `period` are defined) and tell me if the statement, as written, has any property a proof
   can use that I may be walking past.
2. For goals 1 and 2: the concrete Lean proof steps (Mathlib lemma names you are confident exist).
3. Tell me straight: what is the single most useful next whole-proof shot, and what am I avoiding?
