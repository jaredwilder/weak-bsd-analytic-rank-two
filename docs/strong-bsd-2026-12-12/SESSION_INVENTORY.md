# BSD session inventory — 2026-12-12

Source: `BSD-session-f196e04a-latest.zip`, session `f196e04a-a27b-42b5-86c8-cf6b4b2c2b4b`. Offline inventory of archived evidence, not an independent Lean replay. All listed paths refer to archive members unless otherwise marked.

## 1. Counts and scope

- Archive members: 6,829. Main transcript: 48,716 records; 256,105,927 bytes; 6,423 recorded tool invocations.
- Lean paths scanned: 1,826; 738 byte-distinct snapshots (1,036,120 cumulative lines, including repeated code across revisions).
- Log/output paths scanned: 2,735; 1,316 byte-distinct contents. Raw transcript prose and content-addressed blobs were not used as additional axiom receipts. 
- 96 distinct declaration names have a standard-foundation axiom print in a log without detected errors, timeouts, sorry warnings or nonzero EXIT markers. This is a conservative receipt filter, not an independently replayed proof count. 42 also have nonstandard-axiom reports in other revisions.
- Internal state/GOLD-INDEX.jsonl contains only `GO BROTHER.`; ore/ORE-LEDGER.md reports 4,339 rows, 56 gold candidates, and 0 automatically verified claims. VERIFY.json records archive integrity OK but semantic registry replay failed.

## 2. Axiom-receipt ledger

Primary receipts are final available subsystem logs where possible. Statements are transcribed from the saved source when a direct declaration match is found; historical receipt/source identity is not assumed to be cryptographically bound. Standard foundations = propext, Classical.choice, Quot.sound. Definitions are included but not counted as theorem proofs.

### Tower

- `FullBSDTower.LFunction_isMultiplicative` — receipt `lean-files/local-evidence/tower22.log`; foundations: Classical.choice, Quot.sound, propext.
  - Source `lean-files/local-evidence/Tower.lean:73`: `theorem LFunction_isMultiplicative (W : WeierstrassCurve ℚ) : W.LFunction.IsMultiplicative`
- `FullBSDTower.LFunction_one` — receipt `lean-files/local-evidence/tower22.log`; foundations: Classical.choice, Quot.sound, propext.
  - Source `lean-files/local-evidence/Tower.lean:77`: `theorem LFunction_one (W : WeierstrassCurve ℚ) : W.LFunction 1 = 1`
- `FullBSDTower.LFunction_prime_pow` — receipt `lean-files/local-evidence/tower22.log`; foundations: Classical.choice, Quot.sound, propext. Earlier/other nonstandard report exists.
  - Source `lean-files/local-evidence/Tower.lean:354`: `theorem LFunction_prime_pow (W : WeierstrassCurve ℚ) (p : Nat.Primes) (k : ℕ) : W.LFunction ((p : ℕ) ^ k) = PowerSeries.coeff k ((W.baseChange (((Rat.HeightOneSpectrum.primesEquiv (R`
- `FullBSDTower.LSeriesSummable_of_three_lt` — receipt `lean-files/local-evidence/tower22.log`; foundations: Classical.choice, Quot.sound, propext.
  - Source `lean-files/local-evidence/Tower.lean:505`: `theorem LSeriesSummable_of_three_lt (W : WeierstrassCurve ℚ) {s : ℂ} (hs : 3 < s.re) : LSeriesSummable ((↑) ∘ W.LFunction) s`
- `FullBSDTower.LSeries_not_eventually_zero` — receipt `lean-files/local-evidence/tower22.log`; foundations: Classical.choice, Quot.sound, propext.
  - Source `lean-files/local-evidence/Tower.lean:519`: `theorem LSeries_not_eventually_zero (W : WeierstrassCurve ℚ) : ¬ (fun x : ℝ => LSeries ((↑) ∘ W.LFunction) x) =ᶠ[Filter.atTop] 0`
- `FullBSDTower.NumberField.StrongBSD` — receipt `lean-files/local-evidence/tower22.log`; foundations: Classical.choice, Quot.sound, propext.
  - Source `lean-files/local-evidence/Tower.lean:33`: `def StrongBSD [E.IsElliptic] : Prop`
- `FullBSDTower.NumberField.bsdQuotient` — receipt `lean-files/local-evidence/tower22.log`; foundations: Classical.choice, Quot.sound, propext.
  - Source `lean-files/local-evidence/Tower.lean:28`: `noncomputable def bsdQuotient [E.IsElliptic] : ℝ`
- `FullBSDTower.abs_LFunction_le_sq` — receipt `lean-files/local-evidence/tower22.log`; foundations: Classical.choice, Quot.sound, propext.
  - Source `lean-files/local-evidence/Tower.lean:491`: `theorem abs_LFunction_le_sq (W : WeierstrassCurve ℚ) (n : ℕ) : |(W.LFunction n : ℝ)| ≤ (n : ℝ) ^ 2`
- `FullBSDTower.abs_LFunction_prime_pow_le` — receipt `lean-files/local-evidence/tower22.log`; foundations: Classical.choice, Quot.sound, propext.
  - Source `lean-files/local-evidence/Tower.lean:468`: `theorem abs_LFunction_prime_pow_le (W : WeierstrassCurve ℚ) (p : Nat.Primes) (k : ℕ) : |(W.LFunction ((p : ℕ) ^ k) : ℝ)| ≤ (2 : ℝ) ^ k * (p : ℝ) ^ k`
- `FullBSDTower.abs_local_ap_le` — receipt `lean-files/local-evidence/tower22.log`; foundations: Classical.choice, Quot.sound, propext.
  - Source `lean-files/local-evidence/Tower.lean:112`: `theorem abs_local_ap_le (W : WeierstrassCurve ℚ) (P : IsDedekindDomain.HeightOneSpectrum (_root_.NumberField.RingOfIntegers ℚ)) : |((PowerSeries.coeff 1 ((W.baseChange (P.adicCompletion ℚ)).localPowerSeries (P.adicCompletionIntegers ℚ)) : ℤ) : ℝ)| ≤ (Nat.card (IsLocalRing.ResidueField (P.adicCompletionIntegers ℚ)) : ℝ)`
- `FullBSDTower.abs_rpow_neg_half_le` — receipt `lean-files/local-evidence/tower22.log`; foundations: Classical.choice, Quot.sound, propext. Earlier/other nonstandard report exists.
  - Source `lean-files/local-evidence/Tower.lean:944`: `theorem abs_rpow_neg_half_le (x a : ℝ) : |x - a| ^ (-(1 / 2) : ℝ) ≤ (x - a) ^ (-(1 / 2) : ℝ) + (a - x) ^ (-(1 / 2) : ℝ)`
- `FullBSDTower.abscissa_le_three` — receipt `lean-files/local-evidence/tower22.log`; foundations: Classical.choice, Quot.sound, propext.
  - Source `lean-files/local-evidence/Tower.lean:512`: `theorem abscissa_le_three (W : WeierstrassCurve ℚ) : LSeries.abscissaOfAbsConv ((↑) ∘ W.LFunction) ≤ (3 : ℝ)`
- `FullBSDTower.canonicalHeight_neg` — receipt `lean-files/local-evidence/tower22.log`; foundations: Classical.choice, Quot.sound, propext. Earlier/other nonstandard report exists.
  - Source `lean-files/local-evidence/Tower.lean:666`: `theorem canonicalHeight_neg (P : E.Point) : (-P).canonicalHeight = P.canonicalHeight`
- `FullBSDTower.canonicalHeight_nonneg` — receipt `lean-files/local-evidence/tower22.log`; foundations: Classical.choice, Quot.sound, propext. Earlier/other nonstandard report exists.
  - Source `lean-files/local-evidence/Tower.lean:631`: `theorem canonicalHeight_nonneg (P : E.Point) : 0 ≤ P.canonicalHeight`
- `FullBSDTower.canonicalHeight_nsmul` — receipt `lean-files/local-evidence/tower22.log`; foundations: Classical.choice, Quot.sound, propext. Earlier/other nonstandard report exists.
  - Source `lean-files/local-evidence/Tower.lean:672`: `theorem canonicalHeight_nsmul (P : E.Point) (n : ℕ) : (n • P).canonicalHeight = (n : ℝ) ^ 2 * P.canonicalHeight`
- `FullBSDTower.canonicalHeight_zero` — receipt `lean-files/local-evidence/tower22.log`; foundations: Classical.choice, Quot.sound, propext. Earlier/other nonstandard report exists.
  - Source `lean-files/local-evidence/Tower.lean:661`: `theorem canonicalHeight_zero : (0 : E.Point).canonicalHeight = 0`
- `FullBSDTower.canonical_lincomb` — receipt `lean-files/local-evidence/tower22.log`; foundations: Classical.choice, Quot.sound, propext. Earlier/other nonstandard report exists.
  - Source `lean-files/local-evidence/Tower.lean:757`: `theorem canonical_lincomb {ι : Type*} [Fintype ι] (P : ι → E.Point) (v : ι → ℤ) : (∑ i, v i • P i).canonicalHeight = (fun i => (v i : ℝ)) ⬝ᵥ (Affine.Point.neronTateMatrix P *ᵥ fun i => (v i : ℝ))`
- `FullBSDTower.canonical_parallelogram` — receipt `lean-files/local-evidence/tower22.log`; foundations: Classical.choice, Quot.sound, propext. Earlier/other nonstandard report exists.
  - Source `lean-files/local-evidence/Tower.lean:636`: `theorem canonical_parallelogram (P Q : E.Point) : (P + Q).canonicalHeight + (P - Q).canonicalHeight = 2 * P.canonicalHeight + 2 * Q.canonicalHeight`
- `FullBSDTower.canonical_spec` — receipt `lean-files/local-evidence/tower22.log`; foundations: Classical.choice, Quot.sound, propext. Earlier/other nonstandard report exists.
  - Source `lean-files/local-evidence/Tower.lean:611`: `theorem canonical_spec : ∃ C, ∀ P : E.Point, Tendsto (fun n : ℕ => (2 ^ n • P).naiveHeight / 4 ^ n) atTop (𝓝 P.canonicalHeight) ∧ |P.canonicalHeight - P.naiveHeight| ≤ C / 3`
- `FullBSDTower.canonical_three` — receipt `lean-files/local-evidence/tower22.log`; foundations: Classical.choice, Quot.sound, propext. Earlier/other nonstandard report exists.
  - Source `lean-files/local-evidence/Tower.lean:712`: `theorem canonical_three (x y z : E.Point) : (x + y + z).canonicalHeight + x.canonicalHeight + y.canonicalHeight + z.canonicalHeight = (x + y).canonicalHeight + (x + z).canonicalHeight + (y + z).canonicalHeight`
- `FullBSDTower.coeff_one_inv` — receipt `lean-files/local-evidence/tower22.log`; foundations: Classical.choice, Quot.sound, propext.
  - Source `lean-files/local-evidence/Tower.lean:107`: `theorem coeff_one_inv (φ : PowerSeries ℤ) : PowerSeries.coeff 1 (PowerSeries.invOfUnit φ 1) = - PowerSeries.coeff 1 φ`
- `FullBSDTower.conv_prime_pow` — receipt `lean-files/local-evidence/tower22.log`; foundations: Classical.choice, Quot.sound, propext.
  - Source `lean-files/local-evidence/Tower.lean:301`: `theorem conv_prime_pow (F G : ArithmeticFunction ℤ) {p : ℕ} (hp : p.Prime) (hG1 : G 1 = 1) (hG : ∀ n, p ∣ n → G n = 0) (k : ℕ) : (F * G) (p ^ k) = F (p ^ k)`
- `FullBSDTower.disc_factor_pos` — receipt `lean-files/local-evidence/tower22.log`; foundations: Classical.choice, Quot.sound, propext. Earlier/other nonstandard report exists.
  - Source `lean-files/local-evidence/Tower.lean:899`: `theorem disc_factor_pos (W : WeierstrassCurve ℚ) [W.IsElliptic] : 0 < (|(Algebra.norm ℚ W.Δ : ℝ)| / W.minimalDiscriminant.absNorm) ^ (1 / 12 : ℝ)`
- `FullBSDTower.dup_bound` — receipt `lean-files/local-evidence/tower22.log`; foundations: Classical.choice, Quot.sound, propext.
  - Source `lean-files/local-evidence/Tower.lean:586`: `theorem dup_bound : ∃ C, 0 ≤ C ∧ ∀ P : E.Point, |(2 • P).naiveHeight - 4 * P.naiveHeight| ≤ C`
- `FullBSDTower.intervalIntegrable_rsub_rpow` — receipt `lean-files/local-evidence/tower22.log`; foundations: Classical.choice, Quot.sound, propext. Earlier/other nonstandard report exists.
  - Source `lean-files/local-evidence/Tower.lean:958`: `theorem intervalIntegrable_rsub_rpow (a u v : ℝ) : IntervalIntegrable (fun x : ℝ => (a - x) ^ (-(1 / 2) : ℝ)) MeasureTheory.volume u v`
- `FullBSDTower.intervalIntegrable_sub_rpow` — receipt `lean-files/local-evidence/tower22.log`; foundations: Classical.choice, Quot.sound, propext. Earlier/other nonstandard report exists.
  - Source `lean-files/local-evidence/Tower.lean:952`: `theorem intervalIntegrable_sub_rpow (a u v : ℝ) : IntervalIntegrable (fun x : ℝ => (x - a) ^ (-(1 / 2) : ℝ)) MeasureTheory.volume u v`
- `FullBSDTower.invOfUnit_recurrence` — receipt `lean-files/local-evidence/tower22.log`; foundations: Classical.choice, Quot.sound, propext.
  - Source `lean-files/local-evidence/Tower.lean:403`: `theorem invOfUnit_recurrence (φ : PowerSeries ℤ) (h0 : PowerSeries.constantCoeff φ = 1) (h3 : ∀ n, 3 ≤ n → PowerSeries.coeff n φ = 0) (k : ℕ) : PowerSeries.coeff (k + 2) (PowerSeries.invOfUnit φ 1) = - PowerSeries.coeff 1 φ * PowerSeries.coeff (k + 1) (PowerSeries.invOfUnit φ 1) - PowerSeries.coeff 2 φ * PowerSeries.coeff k (PowerSeries.invOfUnit φ 1)`
- `FullBSDTower.localEulerFactor_isMultiplicative` — receipt `lean-files/local-evidence/tower22.log`; foundations: Classical.choice, Quot.sound, propext.
  - Source `lean-files/local-evidence/Tower.lean:62`: `theorem localEulerFactor_isMultiplicative (W : WeierstrassCurve ℚ) (P : IsDedekindDomain.HeightOneSpectrum (_root_.NumberField.RingOfIntegers ℚ)) : (W.baseChange (P.adicCompletion ℚ)).localEulerFactor (P.adicCompletionIntegers ℚ) |>.IsMultiplicative`
- `FullBSDTower.local_recurrence` — receipt `lean-files/local-evidence/tower22.log`; foundations: Classical.choice, Quot.sound, propext. Earlier/other nonstandard report exists.
  - Source `lean-files/local-evidence/Tower.lean:421`: `theorem local_recurrence (W : WeierstrassCurve ℚ) (P : IsDedekindDomain.HeightOneSpectrum (_root_.NumberField.RingOfIntegers ℚ)) (k : ℕ) : ∃ ε : ℤ, (ε = 0 ∨ ε = 1) ∧ PowerSeries.coeff (k + 2) ((W.baseChange (P.adicCompletion ℚ)).localPowerSeries (P.adicCompletionIntegers ℚ)) = PowerSeries.coeff 1 ((W.baseChange (P.adicCompletion ℚ)).localPowerSeries (P.adicCompletionIntegers ℚ)) * PowerSeries.coeff (k + 1) ((W.baseChange (P.adicCompletion ℚ)).localPowerSeries (P.adicCompletionIntegers ℚ)) -`
- `FullBSDTower.minimalDiscriminant_ne_bot` — receipt `lean-files/local-evidence/tower22.log`; foundations: Classical.choice, Quot.sound, propext.
  - Source `lean-files/local-evidence/Tower.lean:888`: `theorem minimalDiscriminant_ne_bot (W : WeierstrassCurve ℚ) : W.minimalDiscriminant ≠ ⊥`
- `FullBSDTower.naiveHeight_eq_mw` — receipt `lean-files/local-evidence/tower22.log`; foundations: Classical.choice, Quot.sound, propext.
  - Source `lean-files/local-evidence/Tower.lean:569`: `theorem naiveHeight_eq_mw (P : E.Point) : P.naiveHeight = P.mwNaiveHeight`
- `FullBSDTower.neronTate_add_left` — receipt `lean-files/local-evidence/tower22.log`; foundations: Classical.choice, Quot.sound, propext. Earlier/other nonstandard report exists.
  - Source `lean-files/local-evidence/Tower.lean:726`: `theorem neronTate_add_left (x x' y : E.Point) : (x + x').neronTatePairing y = x.neronTatePairing y + x'.neronTatePairing y`
- `FullBSDTower.neronTate_add_right` — receipt `lean-files/local-evidence/tower22.log`; foundations: Classical.choice, Quot.sound, propext. Earlier/other nonstandard report exists.
  - Source `lean-files/local-evidence/Tower.lean:736`: `theorem neronTate_add_right (x y y' : E.Point) : x.neronTatePairing (y + y') = x.neronTatePairing y + x.neronTatePairing y'`
- `FullBSDTower.neronTate_comm` — receipt `lean-files/local-evidence/tower22.log`; foundations: Classical.choice, Quot.sound, propext.
  - Source `lean-files/local-evidence/Tower.lean:732`: `theorem neronTate_comm (x y : E.Point) : x.neronTatePairing y = y.neronTatePairing x`
- `FullBSDTower.neronTate_self` — receipt `lean-files/local-evidence/tower22.log`; foundations: Classical.choice, Quot.sound, propext. Earlier/other nonstandard report exists.
  - Source `lean-files/local-evidence/Tower.lean:740`: `theorem neronTate_self (x : E.Point) : x.neronTatePairing x = x.canonicalHeight`
- `FullBSDTower.neronTate_sum_left` — receipt `lean-files/local-evidence/tower22.log`; foundations: Classical.choice, Quot.sound, propext. Earlier/other nonstandard report exists.
  - Source `lean-files/local-evidence/Tower.lean:749`: `theorem neronTate_sum_left {ι : Type*} [Fintype ι] (y : E.Point) (x : ι → E.Point) (v : ι → ℤ) : (∑ i, v i • x i).neronTatePairing y = ∑ i, (v i : ℝ) * (x i).neronTatePairing y`
- `FullBSDTower.ofPowerSeries_vanish` — receipt `lean-files/local-evidence/tower22.log`; foundations: Classical.choice, Quot.sound, propext.
  - Source `lean-files/local-evidence/Tower.lean:342`: `theorem ofPowerSeries_vanish {q p : ℕ} (hq : q.Prime) (hp : p.Prime) (hne : q ≠ p) (f : PowerSeries ℤ) (n : ℕ) (hn : p ∣ n) : ArithmeticFunction.ofPowerSeries q f n = 0`
- `FullBSDTower.order_ne_top` — receipt `lean-files/local-evidence/tower22.log`; foundations: Classical.choice, Quot.sound, propext. Earlier/other nonstandard report exists.
  - Source `lean-files/local-evidence/Tower.lean:531`: `theorem order_ne_top (W : WeierstrassCurve ℚ) (L : ℂ → ℂ) (hL : HasMeromorphicContinuation W L) : meromorphicOrderAt L 1 ≠ ⊤`
- `FullBSDTower.order_top_everywhere` — receipt `lean-files/local-evidence/tower22.log`; foundations: Classical.choice, Quot.sound, propext.
  - Source `lean-files/local-evidence/Tower.lean:271`: `theorem order_top_everywhere (L : ℂ → ℂ) (hon : MeromorphicOn L Set.univ) (a b : ℂ) (ha : meromorphicOrderAt L a = ⊤) : meromorphicOrderAt L b = ⊤`
- `FullBSDTower.period_ne_zero` — receipt `lean-files/local-evidence/tower22.log`; foundations: Classical.choice, Quot.sound, propext.
  - Source `lean-files/local-evidence/Tower.lean:1245`: `theorem period_ne_zero (E : Affine ℚ) [E.IsElliptic] : (E : WeierstrassCurve ℚ).period ≠ 0`
- `FullBSDTower.period_ne_zero_of_integrable` — receipt `lean-files/local-evidence/tower22.log`; foundations: Classical.choice, Quot.sound, propext. Earlier/other nonstandard report exists.
  - Source `lean-files/local-evidence/Tower.lean:1232`: `theorem period_ne_zero_of_integrable (E : Affine ℚ) [E.IsElliptic] (hint : ∀ φ : ℚ →+* ℝ, MeasureTheory.Integrable ((E : WeierstrassCurve ℚ).map φ).realPeriodIntegrand) : (E : WeierstrassCurve ℚ).period ≠ 0`
- `FullBSDTower.prime_power_growth` — receipt `lean-files/local-evidence/tower22.log`; foundations: Classical.choice, Quot.sound, propext. Earlier/other nonstandard report exists.
  - Source `lean-files/local-evidence/Tower.lean:216`: `theorem prime_power_growth (a : ℤ) (p : ℕ) (hp : 2 ≤ p) (ha : |(a : ℝ)| ≤ p) (c : ℕ → ℤ) (h0 : c 0 = 1) (h1 : c 1 = a) (hrec : ∀ j, ∃ ε : ℤ, (ε = 0 ∨ ε = 1) ∧ c (j + 2) = a * c (j + 1) - ε * p * c j) : ∀ j, |(c j : ℝ)| ≤ (2 : ℝ) ^ j * (p : ℝ) ^ j`
- `FullBSDTower.prod_vanish` — receipt `lean-files/local-evidence/tower22.log`; foundations: Classical.choice, Quot.sound, propext.
  - Source `lean-files/local-evidence/Tower.lean:318`: `theorem prod_vanish {ι : Type*} [DecidableEq ι] (t : Finset ι) (f : ι → ArithmeticFunction ℤ) {p : ℕ} (hp : p.Prime) (h1 : ∀ i ∈ t, f i 1 = 1) (h0 : ∀ i ∈ t, ∀ n, p ∣ n → f i n = 0) : (∏ i ∈ t, f i) 1 = 1 ∧ ∀ n, p ∣ n → (∏ i ∈ t, f i) n = 0`
- `FullBSDTower.psi2Sq_pos_eventually` — receipt `lean-files/local-evidence/tower22.log`; foundations: Classical.choice, Quot.sound, propext.
  - Source `lean-files/local-evidence/Tower.lean:908`: `theorem psi2Sq_pos_eventually (W : WeierstrassCurve ℝ) : ∃ R, ∀ x, R < x → 0 < W.Ψ₂Sq.eval x`
- `FullBSDTower.psi2Sq_tails` — receipt `lean-files/local-evidence/tower22.log`; foundations: Classical.choice, Quot.sound, propext. Earlier/other nonstandard report exists.
  - Source `lean-files/local-evidence/Tower.lean:1034`: `theorem psi2Sq_tails (W : WeierstrassCurve ℝ) : ∃ R, 1 < R ∧ (∀ t, R < t → t ^ 3 ≤ W.Ψ₂Sq.eval t) ∧ (∀ t, t < -R → W.Ψ₂Sq.eval t < 0)`
- `FullBSDTower.psi2Sq_three_roots` — receipt `lean-files/local-evidence/tower22.log`; foundations: Classical.choice, Quot.sound, propext. Earlier/other nonstandard report exists.
  - Source `lean-files/local-evidence/Tower.lean:1004`: `theorem psi2Sq_three_roots (W : WeierstrassCurve ℝ) (hΔ : W.Δ ≠ 0) : ∃ x y z : ℂ, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ ∀ t : ℝ, ((W.Ψ₂Sq.eval t : ℝ) : ℂ) = 4 * ((t : ℂ) - x) * ((t : ℂ) - y) * ((t : ℂ) - z)`
- `FullBSDTower.quad_bound` — receipt `lean-files/local-evidence/tower22.log`; foundations: Classical.choice, Quot.sound, propext. Earlier/other nonstandard report exists.
  - Source `lean-files/local-evidence/Tower.lean:778`: `theorem quad_bound {n : Type*} [Fintype n] (G : Matrix n n ℝ) (e : n → ℝ) (he : ∀ i, |e i| ≤ 1) : |e ⬝ᵥ (G *ᵥ e)| ≤ ∑ i, ∑ j, |G i j|`
- `FullBSDTower.quad_shift` — receipt `lean-files/local-evidence/tower22.log`; foundations: Classical.choice, Quot.sound, propext.
  - Source `lean-files/local-evidence/Tower.lean:769`: `theorem quad_shift {n : Type*} [Fintype n] (G : Matrix n n ℝ) (hG : Gᵀ = G) (w : n → ℝ) (hw : G *ᵥ w = 0) (e : n → ℝ) (t : ℝ) : (e + t • w) ⬝ᵥ (G *ᵥ (e + t • w)) = e ⬝ᵥ (G *ᵥ e)`
- `FullBSDTower.realPeriodIntegrand_integrable` — receipt `lean-files/local-evidence/tower22.log`; foundations: Classical.choice, Quot.sound, propext. Earlier/other nonstandard report exists.
  - Source `lean-files/local-evidence/Tower.lean:1077`: `theorem realPeriodIntegrand_integrable (W : WeierstrassCurve ℝ) (hΔ : W.Δ ≠ 0) : MeasureTheory.Integrable W.realPeriodIntegrand`
- `FullBSDTower.realPeriod_pos` — receipt `lean-files/local-evidence/tower22.log`; foundations: Classical.choice, Quot.sound, propext.
  - Source `lean-files/local-evidence/Tower.lean:923`: `theorem realPeriod_pos (W : WeierstrassCurve ℝ) (hint : MeasureTheory.Integrable W.realPeriodIntegrand) : 0 < W.realPeriod`
- `FullBSDTower.regulator_ne_zero` — receipt `lean-files/local-evidence/tower22.log`; foundations: Classical.choice, Quot.sound, propext. Earlier/other nonstandard report exists.
  - Source `lean-files/local-evidence/Tower.lean:794`: `theorem regulator_ne_zero : Affine.Point.regulator E ≠ 0`
- `FullBSDTower.residueField_card_eq` — receipt `lean-files/local-evidence/tower22.log`; foundations: Classical.choice, Quot.sound, propext.
- `FullBSDTower.residueField_card_isPrimePow` — receipt `lean-files/local-evidence/tower22.log`; foundations: Classical.choice, Quot.sound, propext.
- `FullBSDTower.residueField_card_symm` — receipt `lean-files/local-evidence/tower22.log`; foundations: Classical.choice, Quot.sound, propext.
  - Source `lean-files/local-evidence/Tower.lean:294`: `theorem residueField_card_symm (p : Nat.Primes) : Nat.card (IsLocalRing.ResidueField (((Rat.HeightOneSpectrum.primesEquiv (R`
- `FullBSDTower.residueField_finite` — receipt `lean-files/local-evidence/tower22.log`; foundations: Classical.choice, Quot.sound, propext.
  - Source `lean-files/local-evidence/Tower.lean:41`: `theorem residueField_finite (P : IsDedekindDomain.HeightOneSpectrum (_root_.NumberField.RingOfIntegers ℚ)) : Finite (IsLocalRing.ResidueField (P.adicCompletionIntegers ℚ))`
- `FullBSDTower.rpow_neg_half_of_neg` — receipt `lean-files/local-evidence/tower22.log`; foundations: Classical.choice, Quot.sound, propext.
  - Source `lean-files/local-evidence/Tower.lean:939`: `theorem rpow_neg_half_of_neg {y : ℝ} (hy : y < 0) : y ^ (-(1 / 2) : ℝ) = 0`
- `FullBSDTower.tate_step` — receipt `lean-files/local-evidence/tower22.log`; foundations: Classical.choice, Quot.sound, propext. Earlier/other nonstandard report exists.
  - Source `lean-files/local-evidence/Tower.lean:595`: `theorem tate_step (C : ℝ) (hC : ∀ P : E.Point, |(2 • P).naiveHeight - 4 * P.naiveHeight| ≤ C) (P : E.Point) (n : ℕ) : dist ((2 ^ n • P).naiveHeight / 4 ^ n) ((2 ^ (n + 1) • P).naiveHeight / 4 ^ (n + 1)) ≤ C / 4 * (1 / 4) ^ n`
- `FullBSDTower.three_prod_bound` — receipt `lean-files/local-evidence/tower22.log`; foundations: Classical.choice, Quot.sound, propext.
  - Source `lean-files/local-evidence/Tower.lean:964`: `theorem three_prod_bound (d1 d2 d3 δ : ℝ) (h1 : 0 ≤ d1) (h2 : 0 ≤ d2) (h3 : 0 ≤ d3) (hδ : 0 < δ) (h12 : δ ≤ d1 + d2) (h13 : δ ≤ d1 + d3) (h23 : δ ≤ d2 + d3) : (δ / 2) ^ 2 * min (δ / 2) (min (min d1 d2) d3) ≤ d1 * d2 * d3`
- `FullBSDTower.torsion_finite` — receipt `lean-files/local-evidence/tower22.log`; foundations: Classical.choice, Quot.sound, propext.
  - Source `lean-files/local-evidence/Tower.lean:258`: `theorem torsion_finite (E : Affine ℚ) [E.IsElliptic] : Finite (AddCommGroup.torsion E.Point)`
- `FullBSDTower.torsion_of_canonicalHeight_eq_zero` — receipt `lean-files/local-evidence/tower22.log`; foundations: Classical.choice, Quot.sound, propext. Earlier/other nonstandard report exists.
  - Source `lean-files/local-evidence/Tower.lean:687`: `theorem torsion_of_canonicalHeight_eq_zero (P : E.Point) (h0 : P.canonicalHeight = 0) : IsOfFinAddOrder P`
- `FullBSDTower.twisted_isMultiplicative` — receipt `lean-files/local-evidence/tower22.log`; foundations: Classical.choice, Quot.sound, propext.
  - Source `lean-files/local-evidence/Tower.lean:82`: `theorem twisted_isMultiplicative (W : WeierstrassCurve ℚ) (z : ℂ) : ArithmeticFunction.IsMultiplicative (⟨fun n => LSeries.term ((↑) ∘ W.LFunction) z n, by simp⟩ : ArithmeticFunction ℂ)`
- `FullBSDTower.two_pow_mul_le_sq` — receipt `lean-files/local-evidence/tower22.log`; foundations: Classical.choice, Quot.sound, propext.
  - Source `lean-files/local-evidence/Tower.lean:250`: `theorem two_pow_mul_le_sq (p k : ℕ) (hp : 2 ≤ p) : (2 : ℝ) ^ k * (p : ℝ) ^ k ≤ ((p : ℝ) ^ k) ^ 2`

### Sha / Galois cohomology

- `FullBSDSha.D1_f'_apply` — receipt `lean-files/local-evidence/shac4.log`; foundations: Classical.choice, Quot.sound, propext. Earlier/other nonstandard report exists.
  - Source `lean-files/local-evidence/ShaH1Class.lean:77`: `theorem D1_f'_apply (F : (S1 A).X₁) : ((D1 A).f' F).1 = (S1 A).f F`
- `FullBSDSha.classK_eq_zero_iff` — receipt `lean-files/local-evidence/shaj3.log`; foundations: Classical.choice, Quot.sound, propext.
  - Source `lean-files/local-evidence/ShaJoin.lean:71`: `theorem classK_eq_zero_iff (x : (E1 A).K) : classK A x = 0 ↔ ∃ F, (E1 A).f' F = x`
- `FullBSDSha.classK_surjective` — receipt `lean-files/local-evidence/shaj3.log`; foundations: Classical.choice, Quot.sound, propext.
  - Source `lean-files/local-evidence/ShaJoin.lean:45`: `theorem classK_surjective : Function.Surjective (classK A)`
- `FullBSDSha.classOfCrossed_eq_zero_iff` — receipt `lean-files/local-evidence/shaj3.log`; foundations: Classical.choice, Quot.sound, propext. Earlier/other nonstandard report exists.
  - Source `lean-files/local-evidence/ShaJoin.lean:118`: `theorem classOfCrossed_eq_zero_iff (f : crossedHoms A) : classOfCrossed A f = 0 ↔ ∃ m : A, ∀ g : G, f.1 g = A.ρ g m - m`
- `FullBSDSha.classOfCrossed_nsmul` — receipt `lean-files/local-evidence/shaj3.log`; foundations: Classical.choice, Quot.sound, propext.
  - Source `lean-files/local-evidence/ShaJoin.lean:106`: `theorem classOfCrossed_nsmul (n : ℕ) (f : crossedHoms A) : classOfCrossed A (n • f) = n • classOfCrossed A f`
- `FullBSDSha.classOfCrossed_sub` — receipt `lean-files/local-evidence/shaj3.log`; foundations: Classical.choice, Quot.sound, propext.
  - Source `lean-files/local-evidence/ShaJoin.lean:100`: `theorem classOfCrossed_sub (f f' : crossedHoms A) : classOfCrossed A (f - f') = classOfCrossed A f - classOfCrossed A f'`
- `FullBSDSha.classOfCrossed_surjective` — receipt `lean-files/local-evidence/shaj3.log`; foundations: Classical.choice, Quot.sound, propext. Earlier/other nonstandard report exists.
  - Source `lean-files/local-evidence/ShaJoin.lean:95`: `theorem classOfCrossed_surjective : Function.Surjective (classOfCrossed A)`
- `FullBSDSha.classOf_add` — receipt `lean-files/local-evidence/shac4.log`; foundations: Classical.choice, Quot.sound, propext. Earlier/other nonstandard report exists.
  - Source `lean-files/local-evidence/ShaH1Class.lean:51`: `theorem classOf_add (x y : (D1 A).K) : classOf A (x + y) = classOf A x + classOf A y`
- `FullBSDSha.classOf_eq_zero_iff` — receipt `lean-files/local-evidence/shac4.log`; foundations: Classical.choice, Quot.sound, propext. Earlier/other nonstandard report exists.
  - Source `lean-files/local-evidence/ShaH1Class.lean:65`: `theorem classOf_eq_zero_iff (x : (D1 A).K) : classOf A x = 0 ↔ ∃ F, (D1 A).f' F = x`
- `FullBSDSha.classOf_nsmul` — receipt `lean-files/local-evidence/shac4.log`; foundations: Classical.choice, Quot.sound, propext. Earlier/other nonstandard report exists.
  - Source `lean-files/local-evidence/ShaH1Class.lean:56`: `theorem classOf_nsmul (n : ℕ) (x : (D1 A).K) : classOf A (n • x) = n • classOf A x`
- `FullBSDSha.classOf_surjective` — receipt `lean-files/local-evidence/shac4.log`; foundations: Classical.choice, Quot.sound, propext. Earlier/other nonstandard report exists.
  - Source `lean-files/local-evidence/ShaH1Class.lean:40`: `theorem classOf_surjective : Function.Surjective (classOf A)`
- `FullBSDSha.cochain1_invariant` — receipt `lean-files/local-evidence/sha4.log`; foundations: Classical.choice, Quot.sound, propext.
  - Source `lean-files/local-evidence/ShaH1.lean:53`: `theorem cochain1_invariant (σ : (homogeneousCochains X).X 1) (g x y : G) : X.ρ g (σ.1 x y) = σ.1 (g * x) (g * y)`
- `FullBSDSha.cochainOf_invariant` — receipt `lean-files/local-evidence/sha4.log`; foundations: Classical.choice, Quot.sound, propext.
  - Source `lean-files/local-evidence/ShaH1.lean:80`: `theorem cochainOf_invariant {f : C(G, X)} (hf : f ∈ crossedHoms X) : cochainOf X f ∈ ((resolution' X).X 1).ρ.invariants`
- `FullBSDSha.crossedHom_one` — receipt `lean-files/local-evidence/sha4.log`; foundations: Classical.choice, Quot.sound, propext.
  - Source `lean-files/local-evidence/ShaH1.lean:67`: `theorem crossedHom_one {f : C(G, X)} (hf : f ∈ crossedHoms X) : f 1 = 0`
- `FullBSDSha.d1_apply` — receipt `lean-files/local-evidence/sha4.log`; foundations: Classical.choice, Quot.sound, propext.
  - Source `lean-files/local-evidence/ShaH1.lean:31`: `theorem d1_apply (σ : (homogeneousCochains X).X 1) (x y z : G) : (((homogeneousCochains X).d 1 2).hom σ).1 x y z = σ.1 y z - σ.1 x z + σ.1 x y`
- `FullBSDSha.exists_two_smul_eq` — receipt `lean-files/local-evidence/shak4.log`; foundations: Classical.choice, Quot.sound, propext. Earlier/other nonstandard report exists.
  - Source `lean-files/local-evidence/ShaKummer2.lean:20`: `theorem exists_two_smul_eq {F : Type*} [Field F] [IsAlgClosed F] [DecidableEq F] (W : Affine F) [W.IsElliptic] (P : W.Point) : ∃ Q : W.Point, 2 • Q = P`
- `FullBSDSha.kerD1Equiv` — receipt `lean-files/local-evidence/sha4.log`; foundations: Classical.choice, Quot.sound, propext. Earlier/other nonstandard report exists.
  - Source `lean-files/local-evidence/ShaH1.lean:95`: `noncomputable def kerD1Equiv : ((homogeneousCochains X).d 1 2).hom.ker ≃ₗ[k] crossedHoms X where`
- `FullBSDSha.kummer_add` — receipt `lean-files/local-evidence/shak4.log`; foundations: propext.
  - Source `lean-files/local-evidence/ShaKummer2.lean:79`: `theorem kummer_add (Q Q' : M) (σ : G) : kummer (Q + Q') σ = kummer Q σ + kummer Q' σ`
- `FullBSDSha.kummer_crossed` — receipt `lean-files/local-evidence/shak4.log`; foundations: propext.
  - Source `lean-files/local-evidence/ShaKummer2.lean:75`: `theorem kummer_crossed (Q : M) (σ τ : G) : kummer Q (σ * τ) = kummer Q σ + σ • kummer Q τ`
- `FullBSDSha.kummer_principal_iff` — receipt `lean-files/local-evidence/shak4.log`; foundations: propext.
  - Source `lean-files/local-evidence/ShaKummer2.lean:88`: `theorem kummer_principal_iff (n : ℕ) {P Q : M} (hQ : n • Q = P) : (∃ T : M, n • T = 0 ∧ ∀ σ : G, kummer Q σ = σ • T - T) ↔ ∃ R : M, (∀ σ : G, σ • R = R) ∧ n • R = P`
- `FullBSDSha.kummer_torsion` — receipt `lean-files/local-evidence/shak4.log`; foundations: propext.
  - Source `lean-files/local-evidence/ShaKummer2.lean:82`: `theorem kummer_torsion (n : ℕ) {P Q : M} (hP : ∀ σ : G, σ • P = P) (hQ : n • Q = P) (σ : G) : n • kummer Q σ = 0`
- `FullBSDSha.lift_torsion` — receipt `lean-files/local-evidence/shak4.log`; foundations: propext.
  - Source `lean-files/local-evidence/ShaKummer2.lean:106`: `theorem lift_torsion (n : ℕ) (f : G → M) {m m' : M} (hm : n • m' = m) (hn : ∀ g : G, n • f g = g • m - m) (g : G) : n • (f g - (g • m' - m')) = 0`
- `FullBSDSha.lift_torsion_crossed` — receipt `lean-files/local-evidence/shak4.log`; foundations: propext.
  - Source `lean-files/local-evidence/ShaKummer2.lean:111`: `theorem lift_torsion_crossed {f : G → M} (hf : ∀ σ τ : G, f (σ * τ) = f σ + σ • f τ) (m' : M) (σ τ : G) : (fun g => f g - (g • m' - m')) (σ * τ) = (fun g => f g - (g • m' - m')) σ + σ • (fun g => f g - (g • m' - m')) τ`
- `FullBSDSha.mem_ker_d1_iff` — receipt `lean-files/local-evidence/sha4.log`; foundations: Classical.choice, Quot.sound, propext. Earlier/other nonstandard report exists.
  - Source `lean-files/local-evidence/ShaH1.lean:37`: `theorem mem_ker_d1_iff (σ : (homogeneousCochains X).X 1) : σ ∈ ((homogeneousCochains X).d 1 2).hom.ker ↔ ∀ x y z : G, σ.1 y z - σ.1 x z + σ.1 x y = 0`
- `FullBSDSha.mem_range_d0_iff` — receipt `lean-files/local-evidence/sha4.log`; foundations: Classical.choice, Quot.sound, propext. Earlier/other nonstandard report exists.
  - Source `lean-files/local-evidence/ShaH1.lean:134`: `theorem mem_range_d0_iff (σ : (homogeneousCochains X).X 1) : (∃ F, ((homogeneousCochains X).d 0 1).hom F = σ) ↔ σ ∈ ((homogeneousCochains X).d 1 2).hom.ker ∧ ∃ m : X, ∀ g : G, σ.1 1 g = X.ρ g m - m`
- `FullBSDSha.orbit_continuous` — receipt `lean-files/local-evidence/shao6.log`; foundations: Classical.choice, Quot.sound, propext. Earlier/other nonstandard report exists.
  - Source `lean-files/local-evidence/ShaOrbit.lean:50`: `theorem orbit_continuous (P : W.galoisRepresentation) : Continuous fun σ : Field.absoluteGaloisGroup K => W.galoisRepresentation.ρ σ P`
- `FullBSDSha.stabilizer_open` — receipt `lean-files/local-evidence/shao6.log`; foundations: Classical.choice, Quot.sound, propext.
  - Source `lean-files/local-evidence/ShaOrbit.lean:30`: `theorem stabilizer_open (P : W.galoisRepresentation) : ∃ H : Set (Field.absoluteGaloisGroup K), IsOpen H ∧ (1 : Field.absoluteGaloisGroup K) ∈ H ∧ ∀ τ ∈ H, W.galoisRepresentation.ρ τ P = P`
- `FullBSDSha.torsion_class_lift` — receipt `lean-files/local-evidence/shaj3.log`; foundations: Classical.choice, Quot.sound, propext. Earlier/other nonstandard report exists.
  - Source `lean-files/local-evidence/ShaJoin.lean:143`: `theorem torsion_class_lift (n : ℕ) (hdiv : ∀ m : A, ∃ m' : A, n • m' = m) (hcont : ∀ m : A, Continuous fun g : G => A.ρ g m) (c : continuousCohomology 1 A) (hc : n • c = 0) : ∃ f : crossedHoms A, classOfCrossed A f = c ∧ ∀ g : G, n • f.1 g = 0`
- `FullBSDSha.two_torsion_class_lift` — receipt `lean-files/local-evidence/shao6.log`; foundations: Classical.choice, Quot.sound, propext. Earlier/other nonstandard report exists.
  - Source `lean-files/local-evidence/ShaOrbit.lean:67`: `theorem two_torsion_class_lift [IsAlgClosed (AlgebraicClosure K)] [(W⁄(AlgebraicClosure K)).IsElliptic] (c : continuousCohomology 1 W.galoisRepresentation) (hc : 2 • c = 0) : ∃ f : crossedHoms W.galoisRepresentation, classOfCrossed _ f = c ∧ ∀ σ, 2 • f.1 σ = 0`

### Scalar multiplication (ported/retargeted)

- `PR41197.WeierstrassCurve.Universal.Affine.zsmul_point_eq_smulX_smulY` — receipt `lean-files/local-evidence/zsmul.log`; foundations: Classical.choice, Quot.sound, propext.
  - Source `lean-files/local-evidence/ZS2.lean:274`: `theorem zsmul_point_eq_smulX_smulY : n ≠ 0 → ∃ h : _root_.WeierstrassCurve.Affine.Nonsingular pointedCurve (smulX n) (smulY n), n • Affine.point = .some _ _ h`
- `PR41197.WeierstrassCurve.zsmul_eq_smulEval` — receipt `lean-files/local-evidence/zsmul.log`; foundations: Classical.choice, Quot.sound, propext.
  - Source `lean-files/local-evidence/ZSMUL.lean:228`: `theorem zsmul_eq_smulEval {x y : F} (h : W.toAffine.Nonsingular x y) (n : ℤ) : (n • Point.fromAffine (_root_.WeierstrassCurve.Affine.Point.some _ _ h)).point = ⟦smulEval W x y n⟧`

### Statement definitions and other declarations

- `FullBSDQ.NumberField.StrongBSD` — receipt `lean-files/local-evidence/fz2.log`; foundations: Classical.choice, Quot.sound, propext.
  - Source `lean-files/local-evidence/FROZEN2_fullBSD_Q.lean:33`: `def StrongBSD [E.IsElliptic] : Prop`
- `FullBSDQ.NumberField.bsdQuotient` — receipt `lean-files/local-evidence/fz2.log`; foundations: Classical.choice, Quot.sound, propext.
  - Source `lean-files/local-evidence/FROZEN2_fullBSD_Q.lean:28`: `noncomputable def bsdQuotient [E.IsElliptic] : ℝ`
- `WeierstrassCurve.Affine.NumberField.WeakBSD` — receipt `workspace/tasks/b3ebgeegr.output`; foundations: Classical.choice, Quot.sound, propext.

## 3. Additional compiler-clean port modules

These are **source declaration counts**, not individually axiom-audited theorem counts. Source headers and transcript credit upstream PR 13782 / PR 41197; distinguish integration/retargeting from original theorem authorship.

| Module | Lines | theorem/lemma declarations | Run receipt |
|---|---:|---:|---|
| `EDSPR.lean` | 1347 | 154 | `lean-files/local-evidence/edspr2.out` |
| `ZS1.lean` | 322 | 32 | `lean-files/local-evidence/zs1.out` |
| `ZS2.lean` | 337 | 43 | `lean-files/local-evidence/zs2.out` |
| `ZSP.lean` | 15 | 0 | `lean-files/local-evidence/zsp.out` |
| `ZSMUL.lean` | 274 | 28 | `lean-files/local-evidence/zsmul.out` |

## 4. Late-stage main proof and extraction targets

Latest examined local candidate `TB15_283P3_fullBSD_Q.lean` (2,340 lines), and four later `TB15_284Q[1–4]_fullBSD_Q.lean` shots under `receipts/oracle/evidence/solve-fullbsd-20261210/`. The parent contains about 397 named `have`/`haveI` matches, a lexical count, not a proof count. Its first six top-level helper theorems have no diagnostics attributed to their source lines in the parent fire log; extract and independently print axioms before promotion.

- `trace_idem_local_aux` — `lean-files/local-evidence/TB15_283P3_fullBSD_Q.lean:44` — `theorem trace_idem_local_aux {R M : Type*} [CommRing R] [IsLocalRing R] [AddCommGroup M] [Module R M] [Module.Free R M] [Module.Finite R M] (f : M →ₗ[R] M) (hf : IsIdempotentElem f) : LinearMap.trace R M f = (Module.finrank R (LinearMap.range f) : R)`
- `zmod_rank_ne_zero_aux` — `lean-files/local-evidence/TB15_283P3_fullBSD_Q.lean:64` — `theorem zmod_rank_ne_zero_aux (N r : ℕ) (h0 : 0 < r) (h1 : r < N) : (r : ZMod N) ≠ 0`
- `idem_rank_zero_aux` — `lean-files/local-evidence/TB15_283P3_fullBSD_Q.lean:71` — `theorem idem_rank_zero_aux {R M : Type*} [CommRing R] [IsLocalRing R] [AddCommGroup M] [Module R M] [Module.Free R M] [Module.Finite R M] (f : M →ₗ[R] M) (hf : IsIdempotentElem f) (h0 : Module.finrank R (LinearMap.range f) = 0) (x : M) : f x = 0`
- `trace_idem_mod_aux` — `lean-files/local-evidence/TB15_283P3_fullBSD_Q.lean:86` — `theorem trace_idem_mod_aux {O : Type*} [CommRing O] [Module.Free ℤ O] [Module.Finite ℤ O] (ℓ N : ℕ) [hℓ : Fact ℓ.Prime] (hN : Module.finrank ℤ O < ℓ ^ N) (q y : O) (hy : q * q - q = ((ℓ : ℤ) ^ N) • y) (hq : ∀ z : O, q ≠ ((ℓ : ℤ) ^ N) • z) : ¬ ((ℓ : ℤ) ^ N ∣ Algebra.trace ℤ O q)`
- `coprime_elem_aux` — `lean-files/local-evidence/TB15_283P3_fullBSD_Q.lean:146` — `theorem coprime_elem_aux {O : Type*} [CommRing O] [Module.Free ℤ O] [Module.Finite ℤ O] (ℓ N : ℕ) [Fact ℓ.Prime] (hN : Module.finrank ℤ O < ℓ ^ N) (hN0 : 0 < N) (P Q : Ideal O) [hP : P.IsPrime] (c : ℕ) (hℓP : algebraMap ℤ O (ℓ : ℤ) ∈ P) (hIQ : Ideal.map (algebraMap ℤ O) (Ideal.span {((ℓ : ℤ) ^ N)}) = P ^ c * Q) (hPQ : P ⊔ Q = ⊤) : ∃ q ∈ Q, ¬ ((ℓ : ℤ) ^ N ∣ Algebra.trace ℤ O q)`
- `discr_factorization_le_serre` — `lean-files/local-evidence/TB15_283P3_fullBSD_Q.lean:177` — `theorem discr_factorization_le_serre (L : Type*) [Field L] [_root_.NumberField L] (ℓ : ℕ) : (NumberField.discr L).natAbs.factorization ℓ ≤ Module.finrank ℚ L * (1 + Module.finrank ℚ L)`

Local proof assets to extract: algebraic-closure p-divisibility (hdiv); finite p-torsion using division polynomials; Kummer lift; canonical cocycle kernel field and degree bound; local restriction naturality; discriminant support and Hermite finiteness; finite-level torsion induction. These are embedded in an incomplete full proof, so their complete dependency closure is not independently certified.

## 5. Remaining obligations and audit warnings

- `?sha_uniform_exponent` at parent line 269 remains in source. Finite p-torsion at every prime does not imply a uniform exponent.
- Good-prime inertia / local decomposition argument: parent log reports errors at 1701–1702; source also retains `?local_decomposition_root`.
- Rank identity: parent log line 2263 (`omega` cannot prove analytic order = Mordell–Weil rank); subsequent variants explore order arguments, not a verified rank theorem.
- Leading coefficient: parent log line 2338; the uniqueness-of-limit move needs a genuinely established limit to the BSD quotient, not just the limit to the trailing coefficient.
- Analytic continuation is invoked from `HasseWeil.exists_hasMeromorphicContinuation`; archived transcript identifies upstream continuation as `sorry`-backed. Recheck exact dependency in current build.
- `S26.kernel.out` prints `fullBSD_Q does not depend on any axioms` alongside unsolved goals and a deterministic timeout. This is excluded. `fz2.log` prints clean axiom reports for the target definitions, but `FullBSDQ.fullBSD_Q` itself contains `sorryAx`.
- `MW_stoll.lean` is an earlier sketch with explicit `sorry`; do not confuse it with the Stoll library built later or `MW_port.lean`.

## 6. Reproduction

Axiom receipts were extracted from line-anchored `#print axioms` results (including wrapped lists). Identical content was counted once for source/log totals. No Lean binary or complete pinned environment was replayed in this inventory. No novelty claims relative to published literature were made.