# Selected mathematical theorems

**Jared Wilder · Formal arithmetic geometry**

[Research front page](../README.md) · [Full direct receipt index](receipt-index/DIRECT_RELEASES.md) · [Research atlas](RESEARCH_ATLAS.md)

These sixteen selected declarations illustrate the mathematical breadth of the repository. Their theorem headers are transcribed from the actual Lean sources, with only the proof bodies omitted. Ambient variables, instances and definitions remain in the linked modules. Every declaration has a directly inspected archived standard-foundation axiom print. The complete mathematical hypotheses are preserved.

## Native quadratic base change

Exact identity of native Hasse–Weil arithmetic functions for the E2605 quadratic base-change development.

```lean
theorem native_global_LFunction :
    EK.LFunction=E.LFunction*Et.LFunction
```

[BSDExcept.native_global_LFunction — original source](../evidence/bsd-cm31-global-product-20261204/GlobalProduct.lean#L68-L69) · [Compiler receipt](../evidence/bsd-cm31-global-product-20261204/GlobalProduct.log)

## Native analytic product and rank gate

An actual nonvanishing auxiliary L-value, continuation of the base-change product, and exact first-derivative equivalence.

```lean
theorem true_native_product_gate :
    ∃ Laux : ℂ → ℂ,
      HasseWeil.HasAnalyticContinuation Et Laux ∧ Laux 1 ≠ 0 ∧
      HasseWeil.HasAnalyticContinuation EK (GPT6ActualAuxProduct.analyticTwistProduct Laux) ∧
      (deriv (GPT6ActualAuxProduct.analyticTwistProduct Laux) 1 = 0 ↔
        FearlessExplicitClose.H 1 = 0)
```

[BSDExcept.true_native_product_gate — original source](../evidence/bsd-cm31-global-product-20261204/TrueContinuation.lean#L5-L10) · [Compiler receipt](../evidence/bsd-cm31-global-product-20261204/TrueContinuation.log)

## Absolute arithmetic Frobenius

Existence in the Galois-extension context of the source; the ambient field assumptions are stated in the module.

```lean
theorem absolute_arithmetic_frobenius (P : Ideal (𝓞 L)) [P.IsPrime]
    (hp : P.under ℤ ≠ ⊥) :
    ∃ g : L ≃ₐ[ℚ] L, IsArithFrobAt ℤ g P
```

[BSDAbsolute.absolute_arithmetic_frobenius — original source](../evidence/bsd-absolute-frobenius-local-20261204/AbsoluteCompact.lean#L57-L59) · [Compiler receipt](../evidence/bsd-absolute-frobenius-local-20261204/AbsoluteCompact.log)

## Auxiliary prime theorem for arbitrary independent Kummer pairs

Arbitrarily large auxiliary primes, actual arithmetic Frobenius, prescribed torsion action, and full-vector separation of the two independent cohomology classes.

```lean
theorem E2605_any_independent_pair_aux_prime (P R:RP71) (Q W:AQ71)
    (hQ:3 • Q=actualRationalPoint P)
    (hW:3 • W=actualRationalPoint R)
    (hclasses:(H1π (Rep.ofDistribMulAction (ZMod 3) H71 VQ71)).hom
        (trueCanonical P Q hQ) ∉ Submodule.span (ZMod 3)
          ({(H1π (Rep.ofDistribMulAction (ZMod 3) H71 VQ71)).hom
            (trueCanonical R W hW)}:Set _))
    (hnonzero:(H1π (Rep.ofDistribMulAction (ZMod 3) H71 VQ71)).hom
        (trueCanonical R W hW) ≠ 0) :
    let c:=trueCanonical P Q hQ
    let d:=trueCanonical R W hW
    ∀ B:ℕ, ∃ (p:ℕ) (I:Ideal (𝓞 L71)) (k:GQ71),
      p.Prime ∧ B < p ∧ 2605 < p ∧ p%12=11 ∧ ¬ IsSquare (-71:ZMod p) ∧
      I.IsPrime ∧ I.under ℤ=Ideal.span {(p:ℤ)} ∧
      IsArithFrobAt ℤ k I ∧ k ∈ MulAction.stabilizer GQ71 I ∧ k∉H71 ∧
      (∀ t:VQ71,k • t=complexConj71 • t) ∧
      ∃ (hk2:k^2∈H71),
        (⟨k^2,hk2⟩:H71)∈actionKernel H71 VQ71 ∧
        evalFun c ⟨k^2,hk2⟩ ≠ 0 ∧ evalFun d ⟨k^2,hk2⟩ = 0
```

[BSDCyclo.E2605_any_independent_pair_aux_prime — original source](../evidence/bsd-auxiliary-prime-full-vector-20261204/ArbitraryPair.lean#L165-L183) · [Compiler receipt](../evidence/bsd-auxiliary-prime-full-vector-20261204/ArbitraryPair.log)

## All good unramified local Euler fibres

The actual split/inert fibre alternatives with exact ideal norms and polynomial products outside the stated exceptional set.

```lean
theorem all_good_native (p:ℕ) (hp:p.Prime)
    (h2:p≠2) (h3:p≠3) (h5:p≠5) (h31:p≠31) (h521:p≠521) :
    (∃ V:HeightOneSpectrum OK,
       (∀ v:HeightOneSpectrum OK,(p:OK)∈v.asIdeal ↔ v=V) ∧
       Ideal.absNorm V.asIdeal=p*p ∧ (kPoly V).comp (X^2)=ratProduct p hp) ∨
    (∃ V1 V2:HeightOneSpectrum OK,V1≠V2 ∧
       (∀ v:HeightOneSpectrum OK,(p:OK)∈v.asIdeal ↔ v=V1 ∨ v=V2) ∧
       Ideal.absNorm V1.asIdeal=p ∧ Ideal.absNorm V2.asIdeal=p ∧
       kPoly V1*kPoly V2=ratProduct p hp)
```

[BSDLift.all_good_native — original source](../evidence/bsd-cm31-all-good-primes-20261204/AllGood.lean#L21-L29) · [Compiler receipt](../evidence/bsd-cm31-all-good-primes-20261204/AllGood.log)

## Exact CM minimal polynomial

The minimal polynomial of each of the three actual CM j-invariants. The release identifies Pq as the cubic X³ + 39491307 X² − 58682638134 X + 1566028350940383.

```lean
theorem actual_minpoly (i:Fin 3) : minpoly ℚ (j (actual i))=Pq
```

[BSDClass.actual_minpoly — original source](../evidence/bsd-cm31-exact-class-field-20261205/ExactField.lean#L10-L10) · [Compiler receipt](../evidence/bsd-cm31-exact-class-field-20261205/ExactField.log)

## Normalized nonconstant modular point map

Exact modular invariance, nonconstancy, and a group-valued Hecke identity.

```lean
theorem normalized_nonconstant_map :
    ∃ m:ℂ, m≠0 ∧
      (∀ a b c d:ℤ, a*d-b*c=1 → (217152800:ℤ)∣c → ∀ z:ℂ,0<z.im →
        phi 2605 (by decide) m ((a*z+b)/(c*z+d))=phi 2605 (by decide) m z) ∧
      (∃ z w:ℂ,0<z.im ∧ 0<w.im ∧ phi 2605 (by decide) m z≠phi 2605 (by decide) m w) ∧
      (∀ z:ℂ,0<z.im →
        (∑ b:ZMod 7, phi 2605 (by decide) m ((z+(b.val:ℝ):ℂ)/7)) +
        phi 2605 (by decide) m (7*z)=0)
```

[BSDTwist.normalized_nonconstant_map — original source](../evidence/bsd-e2605-modular-param-20261204/Nonconstant.lean#L55-L62) · [Compiler receipt](../evidence/bsd-e2605-modular-param-20261204/Nonconstant.log)

## Real normalized trace and all-cusp maps

A real scale, unique real trace lift and analytic/meromorphic coordinate charts at every rational cusp.

```lean
theorem normalized_real_cusp_map :
    ∃ m:ℂ,m≠0 ∧ cj m=m ∧ periodOK m ∧
      (∃ z w:ℂ,0<z.im ∧ 0<w.im ∧ phi 2605 (by decide) m z≠phi 2605 (by decide) m w) ∧
      (∃! Q:ER,embReal Q=cmSum m) ∧
      (∀ g:SL(2,ℤ), ∃ h:ℝ,0<h ∧ ∃ K:ℂ→ℂ, AnalyticOnNhd ℂ K (ball 0 1) ∧
        MeromorphicAt (fun q=>X 2605 (by decide) (K q)) 0 ∧
        MeromorphicAt (fun q=>Y 2605 (by decide) (K q)) 0 ∧
        ∀ z:UpperHalfPlane, phi 2605 (by decide) m (mob g z)=
          point 2605 (by decide) (K (Function.Periodic.qParam h z)))
```

[BSDReal.normalized_real_cusp_map — original source](../evidence/bsd-e2605-real-cusp-descent-20261204/CuspMap.lean#L33-L41) · [Compiler receipt](../evidence/bsd-e2605-real-cusp-descent-20261204/CuspMap.log)

## Algebraic CM primitives

An actual algebraic elliptic point above each of the three specified CM primitive values.

```lean
theorem actual_CM_primitive (i:Fin 3) :
    ∃ Q:(E1.toAffine.baseChange A).Point,
      embA Q=point 1 (by decide) (a*BSDTwist.G (4*FearlessGeometry.tau i))
```

[BSDArith.actual_CM_primitive — original source](../evidence/bsd-e2605-eta-arithmetic-map-20261205/AlgebraicPrimitive.lean#L76-L78) · [Compiler receipt](../evidence/bsd-e2605-eta-arithmetic-map-20261205/AlgebraicPrimitive.log)

## Entire continuation from finite-generator slash checks

A general analytic continuation criterion for the native L-function of every rational elliptic curve, given the stated modular transformation checks.

```lean
theorem entire_of_generator_checks (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic]
    (N : ℕ+) (S : Set SL(2, ℤ)) (hS : Subgroup.closure S = CongruenceSubgroup.Gamma0 (N : ℕ))
    (h : ∀ g ∈ S, F E ∣[(2 : ℤ)] g = F E) :
    ∃ L, HasseWeil.HasAnalyticContinuation E L
```

[BSDNative.entire_of_generator_checks — original source](../evidence/bsd-native-cusp-strike-20261204/NativeGenerators.lean#L44-L47) · [Compiler receipt](../evidence/bsd-native-cusp-strike-20261204/generators.replay.log)

## Torsion-valued continuous cohomology representatives

Lifts an n-torsion cohomology class to an actual crossed homomorphism taking values in n-torsion, under the displayed divisibility and continuity conditions.

```lean
theorem torsion_class_lift (n : ℕ) (hdiv : ∀ m : A, ∃ m' : A, n • m' = m)
    (hcont : ∀ m : A, Continuous fun g : G => A.ρ g m)
    (c : continuousCohomology 1 A) (hc : n • c = 0) :
    ∃ f : crossedHoms A, classOfCrossed A f = c ∧ ∀ g : G, n • f.1 g = 0
```

[FullBSDSha.torsion_class_lift — original source](../solve/strongbsd/sha/ShaJoin.lean#L143-L146) · [Compiler receipt](../solve/strongbsd/sha/ShaJoin.log)

## Global elliptic L-function coefficient bound

Uniform quadratic growth for the coefficients of the native L-function.

```lean
theorem abs_LFunction_le_sq (W : WeierstrassCurve ℚ) (n : ℕ) :
    |(W.LFunction n : ℝ)| ≤ (n : ℝ) ^ 2
```

[FullBSDTower.abs_LFunction_le_sq — original source](../solve/strongbsd/tower/Tower.lean#L491-L492) · [Compiler receipt](../solve/strongbsd/tower/Tower.log)

## Finite meromorphic order

Every such meromorphic continuation has finite order at the central point.

```lean
theorem order_ne_top (W : WeierstrassCurve ℚ) (L : ℂ → ℂ) (hL : HasMeromorphicContinuation W L) :
    meromorphicOrderAt L 1 ≠ ⊤
```

[FullBSDTower.order_ne_top — original source](../solve/strongbsd/tower/Tower.lean#L531-L532) · [Compiler receipt](../solve/strongbsd/tower/Tower.log)

## Nonzero regulator

The regulator of the rational elliptic curve in the ambient source context is nonzero, proved using lattice rounding and Northcott finiteness.

```lean
theorem regulator_ne_zero : Affine.Point.regulator E ≠ 0
```

[FullBSDTower.regulator_ne_zero — original source](../solve/strongbsd/tower/Tower.lean#L794-L794) · [Compiler receipt](../solve/strongbsd/tower/Tower.log)

## Nonzero real period

The native period of every rational elliptic curve is nonzero.

```lean
theorem period_ne_zero (E : Affine ℚ) [E.IsElliptic] : (E : WeierstrassCurve ℚ).period ≠ 0
```

[FullBSDTower.period_ne_zero — original source](../solve/strongbsd/tower/Tower.lean#L1245-L1245) · [Compiler receipt](../solve/strongbsd/tower/Tower.log)

## Unconditional rank-two weak BSD for E34

The final curve-specific weak-BSD theorem for y²=x³−1156x.

```lean
theorem actual_E34_weakBSD :
    WeierstrassCurve.Affine.NumberField.WeakBSD (FearlessSquarefreeCoeff.EnQ 34).toAffine
```

[E34Cert.actual_E34_weakBSD — original source](../evidence/bsd-e34-full-close-20261203/E34FullClose.lean#L178-L179) · [Compiler receipt](../evidence/bsd-e34-full-close-20261203/receipts/final_shared_replay.log)
