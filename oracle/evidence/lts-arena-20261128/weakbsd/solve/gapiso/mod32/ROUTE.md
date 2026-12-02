# mod32 ROUTE: f32 = eta(4z)^2 eta(8z)^2 is weight 2 on Gamma0(32)

INVENTORY (pinned Mathlib, grep on the box):
- Has: ModularForm.eta (DedekindEta.lean), eta S-law `eta_comp_eq_csqrt_I_inv`, eta nonvanishing,
  differentiability; `discriminant` = eta^24 with S and T invariance and the full level-one
  CuspForm; `SlashInvariantForm.slash_action_generators_SL2Z` (S, T generate SL2(Z));
  CongruenceSubgroup.Gamma0, slash actions, mul_slash, E2 transformation; jacobiTheta S/T^2 laws.
- Lacks: the eta multiplier for general SL2(Z) (Dedekind sums), theta series of quadratic forms
  with harmonic polynomials, any eta-quotient construction, any Gamma0(N) generator list.
- Estate (weakbsd/race): js15 eta T-shift + eta-product periodicity; tb16/tb18/k19r1b eta S-law
  per level, general Fricke law, self-dual reindex, W_N even closed form, kernel FE.

CHOICE: route (c') "12th power via Delta + root-of-unity character", with (a) for the last step.
- (b) theta route: Mathlib has no weighted theta series; building it costs more than the rest.
- (c) full eta multiplier: not in Mathlib; Dedekind sums are a large project.
- (c'): f32^12 = Delta(4z) Delta(8z), and Mathlib's Delta is invariant under ALL of SL2(Z).
  Conjugating gamma in Gamma0(8) by diag(4,1) / diag(8,1) lands in SL2(Z), so f32^12 is weight 24 on
  Gamma0(8) with no multiplier work at all. Then zeta(gamma) = f32(gz)/((cz+d)^2 f32 z) satisfies
  zeta^12 = 1, is continuous on connected H (f32 never 0), hence constant: a character
  Gamma0(32) -> mu_12. The only remaining work is zeta = 1 on generators, and T and
  [[1,0],[32,1]] are done directly from the T-law and the Fricke law.

STATUS (box-printed, F32Shot2.lean, all [propext, Classical.choice, Quot.sound]):
  eta24_SL, eta24_mat, f32_T, f32_pow12_Gamma0_8, eta_neg_inv_sq, f32_fricke, f32_gen32, f32_ne_zero.
  f32_Gamma0_32 : stated, sorry.

REMAINING (named steps):
  R1  zeta constant: continuity of z -> f32(gz)/((cz+d)^2 f32 z) on H + discrete mu_12 +
      IsPreconnected.constant_of_mapsTo.
  R2  zeta multiplicative (cocycle of (cz+d)^2), zeta(-1) = 1.
  R3  zeta = 1 on the other 7 free generators of Gamma0(32)/{+-1} (free rank 2g+c-1 = 2+8-1 = 9;
      index 48, 8 cusps, genus 1, no elliptic points). Cheapest bet: write each as a word in T,
      W32-conjugates of T and Gamma0(8)-elements whose zeta is forced by the 12th-power law plus a
      sign/ordering argument; or evaluate zeta at a fixed point (cusp limit) per generator.
  R4  cusp decay: f32 | gamma -> 0 at i-infinity for every gamma in SL2(Z) (f32^12 = Delta(4z)Delta(8z)
      already decays; take 12th root of the bound).
