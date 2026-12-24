# Strong BSD over Q is equivalent to its arithmetic core (kernel-checked, unconditional)

Three theorems, each proved by the Lean kernel with the standard axioms only, for **every** elliptic curve $E$ over
$\mathbb Q$. `NumberField.StrongBSD E` is the full conjecture exactly as Google DeepMind's FormalConjectures states it
(analytic continuation, order of vanishing equal to the Mordell–Weil rank, finiteness of Sha, and the exact leading
coefficient).

| Theorem | Says | File, line | Axioms |
|---|---|---|---|
| `fullBSD_iff_formula` | Strong BSD for $E$ holds **exactly when** the leading-term formula holds: $L^{(r)}(E,1)/r! = \frac{\lvert\text{Ш}\rvert\prod_p c_p}{\lvert E(\mathbb Q)_{\rm tors}\rvert^2}\,\Omega_E\,\mathrm{Reg}(E)$ for every $L$-function of $E$ | [S5_IFF6a:5273](S5_IFF6a_fullBSD_Q.lean#L5273) | `[propext, Classical.choice, Quot.sound]` |
| `fullBSD_iff_core` | Strong BSD for $E$ holds exactly when $L^{(r)}(E,1)/r! = t\,\Omega_E\,\mathrm{Reg}(E)$ for a **rational** $t$ whose $p$-adic valuation equals that of the BSD ratio at **every** prime $p$ | [S5_IFF6a:6064](S5_IFF6a_fullBSD_Q.lean#L6064) | `[propext, Classical.choice, Quot.sound]` |
| `fullBSD_iff_core_bad` | The same, with the $p$-adic condition required only at the **finitely many** primes dividing the numerators and denominators of $t$ and of the BSD ratio | [S5_IFF6a:6078](S5_IFF6a_fullBSD_Q.lean#L6078) | `[propext, Classical.choice, Quot.sound]` |

The axiom lines are the kernel's own `#print axioms` output, in [S5_IFF6a_fullBSD_Q.log](S5_IFF6a_fullBSD_Q.log)
(lines 2446, 3777, 3778). No `sorry`, `admit`, `native_decide` or added axiom appears in the file.

## What this means

Everything in strong BSD over $\mathbb Q$ except the arithmetic of one rational number is a theorem. Analytic
continuation, the order of vanishing, finiteness of Sha and the passage from the trailing coefficient to the
$r$-th derivative are all inside the proof, standing on OpenAI's kernel-checked theorems in
[openai/math](https://github.com/openai/math): the entire Hasse–Weil $L$-function with weak BSD
(`OAI.NumberTheory.BSD.RADCOM.main`) and finiteness of Sha. What is left is exactly: the leading coefficient divided by
$\Omega_E\,\mathrm{Reg}(E)$ is rational, and that rational has the predicted valuation at the finitely many primes
where it could differ.

## The statements, exactly as the kernel checked them

```lean
theorem fullBSD_iff_formula (E : Affine ℚ) [E.IsElliptic] :
    NumberField.StrongBSD E ↔ (∀ L : ℂ → ℂ, OAI.NumberTheory.EllipticRank.IsLFunction E L →
      (iteratedDeriv (Module.finrank ℤ E.Point) L 1).re / ((Module.finrank ℤ E.Point).factorial : ℝ) =
        (((Nat.card E.tateShafarevich * E.toProjective.tamagawaProduct : ℚ) /
          (Nat.card (AddCommGroup.torsion E.Point) : ℚ) ^ 2 : ℚ) : ℝ) * E.period * Affine.Point.regulator E)

theorem fullBSD_iff_core (E : Affine ℚ) [E.IsElliptic] :
    NumberField.StrongBSD E ↔ (∀ L : ℂ → ℂ, OAI.NumberTheory.EllipticRank.IsLFunction E L → ∃ t : ℚ,
      (iteratedDeriv (Module.finrank ℤ E.Point) L 1).re / ((Module.finrank ℤ E.Point).factorial : ℝ) =
        (t : ℝ) * E.period * Affine.Point.regulator E ∧
      ∀ p : ℕ, p.Prime → padicValRat p t = padicValRat p
        ((Nat.card E.tateShafarevich * E.toProjective.tamagawaProduct : ℚ) /
          (Nat.card (AddCommGroup.torsion E.Point) : ℚ) ^ 2 : ℚ))

theorem fullBSD_iff_core_bad (E : Affine ℚ) [E.IsElliptic] :
    NumberField.StrongBSD E ↔ (∀ L : ℂ → ℂ, OAI.NumberTheory.EllipticRank.IsLFunction E L → ∃ t : ℚ,
      (iteratedDeriv (Module.finrank ℤ E.Point) L 1).re / ((Module.finrank ℤ E.Point).factorial : ℝ) =
        (t : ℝ) * E.period * Affine.Point.regulator E ∧
      ∀ p : ℕ, p.Prime → p ∣ t.num.natAbs * t.den * q.num.natAbs * q.den →
        padicValRat p t = padicValRat p q)
  -- q is the BSD ratio  |Sha| * prod c_p / |E(Q)_tors|^2, written out in full in the file
```

`OAI.NumberTheory.EllipticRank.IsLFunction E L` is OpenAI's predicate: $L$ is entire and equals the Euler product of
$E$ on $\mathrm{Re}\,s > 3/2$.

## The three files

| File | Adds | Kernel log |
|---|---|---|
| [S5_IFF4a_fullBSD_Q.lean](S5_IFF4a_fullBSD_Q.lean) | `fullBSD_Q_of_formula`, `formula_of_fullBSD`, `fullBSD_iff_formula` | [log](S5_IFF4a_fullBSD_Q.log) |
| [S5_IFF5a_fullBSD_Q.lean](S5_IFF5a_fullBSD_Q.lean) | + `fullBSD_Q_of_core`, `fullBSD_iff_core` | [log](S5_IFF5a_fullBSD_Q.log) |
| [S5_IFF6a_fullBSD_Q.lean](S5_IFF6a_fullBSD_Q.lean) | + `fullBSD_iff_core_bad` (6,878 lines, all three theorems) | [log](S5_IFF6a_fullBSD_Q.log) |

Each file also contains the frozen theorem `fullBSD_Q` itself, whose proof is left open at one place; that is the
only error the kernel reports (S5_IFF6a line 6811). The three equivalence theorems do not use it, which is why
their axiom reports carry no `sorryAx`. SHA-256 of every file is in [SHA256SUMS](SHA256SUMS).

To check them yourself, see [REPLAY.md](../../../../../REPLAY.md).
