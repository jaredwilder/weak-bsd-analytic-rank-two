"""Build obligations.json + obligation-graph.html for strong BSD over Q (fullBSD_Q).

Every node carries: who closed it, the Lean declaration, and the receipt path.
A node is CLOSED only when a Lean declaration with no sorry and a standard-axiom receipt exists.
"""
import json, sys, html, os

OUT = sys.argv[1]

VAULT = "github:jaredwilder/weak-bsd-analytic-rank-two/"
OAI = "github:openai/math/"
EV10 = "oracle/evidence/solve-fullbsd-20261210/"
EV21 = "oracle/evidence/solve-strongbsd-20261221/"

CLOSERS = {
    "openai":   {"label": "OpenAI (Lean, 2026-12-19)", "fill": "#e3f4ee", "stroke": "#14866d"},
    "tauceti":  {"label": "TauCeti", "fill": "#ece8fb", "stroke": "#6a52c9"},
    "mathlib":  {"label": "Mathlib", "fill": "#e6eefb", "stroke": "#3a6fc9"},
    "fc":       {"label": "FormalConjectures (definitions)", "fill": "#eef0f3", "stroke": "#7b8594"},
    "jared":    {"label": "Jared Wilder / our estate", "fill": "#fbf0dc", "stroke": "#b8761a"},
    "open":     {"label": "OPEN", "fill": "#fde8e6", "stroke": "#c8372d"},
    "unknown":  {"label": "Inline or unverified (not a standalone receipt)", "fill": "#f4f4f4", "stroke": "#9a9a9a"},
}

# status: closed | defined | open | inline | superseded-open
N = []
def node(id, x, y, title, sub, closer, status, decl="", receipt="", date="", note="", frontier=False, faded=False, big=False):
    N.append(dict(id=id, x=x, y=y, title=title, sub=sub, closer=closer, status=status, declaration=decl,
                  receipt=receipt, date=date, note=note, frontier=frontier, superseded=faded, big=big))

E = []
def edge(a, b, kind="needs"):
    E.append(dict(source=a, target=b, kind=kind))

# ---------------- root ----------------
node("root", 1390, 22, "fullBSD_Q : StrongBSD E", "every elliptic curve E over ℚ", "open", "open",
     decl="FullBSDQ.fullBSD_Q (E : Affine ℚ) [E.IsElliptic] : NumberField.StrongBSD E",
     receipt=EV21 + "Frozen_fullBSD_Q.lean (sha256 cd4e70a4…, body = sorry)",
     date="frozen 2026-12-21 (text identical to the 12-11 freeze)",
     note="Open because conjunct 4 is open. Conjuncts 1-3 are closed.", frontier=True, big=True)

# ---------------- column P: what the statement itself needs ----------------
PX = 150
node("P0", PX, 170, "A sorry-free target", "StrongBSD + bsdQuotient have 0 sorry", "jared", "closed",
     decl="FullBSDTower.NumberField.StrongBSD, FullBSDTower.NumberField.bsdQuotient",
     receipt=VAULT + "solve/strongbsd/tower/Tower.log ; " + EV10 + "tower22.log: [propext, Classical.choice, Quot.sound]",
     date="2026-12-11",
     note="The FormalConjectures text leaned on the unproved mordell_weil instance, so the definition itself "
          "depended on sorryAx (QUESTION-LOCK.json, 12-11). Jared re-froze it on a proved Mordell–Weil instance; "
          "the kernel prints standard axioms only for both definitions.")
node("P1", PX, 290, "Mordell–Weil", "Module.Finite ℤ E.Point", "tauceti", "closed",
     decl="WeierstrassCurve.Affine.fg_point_of_numberField",
     receipt="github:TauCetiProject/TauCeti@3bed7e37 TauCeti/AlgebraicGeometry/EllipticCurve/MordellWeil/FinitelyGenerated.lean:121 (pinned by openai/math lake-manifest) ; consumed without error inside the frozen theorem in the real environment: logs/S13r_fullBSD_Q.log, logs/S15a_fullBSD_Q.log (2026-12-21)",
     date="in openai/math pin",
     note="Used as the instance mordellWeilProved in the frozen file. Upstream author of the formal descent: Michael Stoll.")
node("P1b", PX, 410, "Stoll Mordell–Weil port", "into the FormalConjectures stack", "jared", "closed",
     decl="Affine.fg_point_of_numberField (port)", receipt=EV10 + "box_sources/FullBSD/MW_stoll.lean, MW_port.lean",
     date="2026-12-11", note="Our port that made the 12-11 freeze sorry-free; in today's stack TauCeti supplies it.")
node("P2", PX, 530, "BSD-quotient definitions", "period · minDisc · regulator · tamagawa", "fc", "defined",
     decl="WeierstrassCurve.period, minimalDiscriminant, Affine.Point.regulator, Projective.tamagawaProduct, NumberField.bsdQuotient",
     receipt="FormalConjectures commit 3858303e, ported verbatim into " + EV21 + "Frozen_fullBSD_Q.lean",
     date="definitions, not theorems")
node("P3", PX, 650, "Tate–Shafarevich group", "Affine.tateShafarevich (H¹ classes)", "fc", "defined",
     decl="WeierstrassCurve.Affine.tateShafarevich",
     receipt=OAI + "lean/ComparatorChallenges/ShaFiniteness.lean (FC text; Xie, Angdinata)",
     date="definition")
node("P4", PX, 770, "Meromorphic continuation", "HasseWeil.HasMeromorphicContinuation", "fc", "defined",
     decl="HasseWeil.HasMeromorphicContinuation", receipt=OAI + "lean/ComparatorChallenges/BSD.lean", date="definition")
edge("root", "P0"); edge("P0", "P1"); edge("P1b", "P1", "earlier"); edge("P0", "P2"); edge("P0", "P3"); edge("P0", "P4")

# ---------------- C1: continuation ----------------
X1 = 450
node("C1", X1, 170, "① L continues", "∃ L meromorphic, = L-series on Re s > 3/2", "openai", "closed",
     decl="WeierstrassCurve.Affine.Rat.weakBSD (first component; L is entire)",
     receipt=OAI + "lean/OAI/NumberTheory/BSD/WeakBSD.lean ; comparator lean/ComparatorChallenges/BSD.json (permitted axioms: propext, Classical.choice, Quot.sound) ; consumed without error inside the frozen theorem in the real environment: logs/S13r_fullBSD_Q.log, logs/S15a_fullBSD_Q.log (2026-12-21)",
     date="2026-12-19")
node("C1a", X1, 290, "Modularity over ℚ", "RankCircuits.LT.modularity", "openai", "closed",
     decl="OAI.NumberTheory.RankCircuits.LT.modularity", receipt=OAI + "lean/OAI/NumberTheory/RankCircuits/LT/Coda.lean:10",
     date="2026-12-19")
node("C1b", X1, 410, "FC continuation lemma", "exists_hasMeromorphicContinuation = sorry", "open", "superseded-open",
     decl="HasseWeil.exists_hasMeromorphicContinuation",
     receipt=VAULT + "solve/strongbsd/fullbsd-20261212/STATE.md (hidden open input, line 260)",
     date="open on 12-12", note="Our 12-12 whole proof took L from this FormalConjectures lemma, whose proof is sorry. Superseded: OpenAI's weakBSD supplies L.", faded=True)
node("C1c", X1, 530, "FC modularity spec is false", "fc_modularity_false + 3 more", "jared", "closed",
     decl="fc_modularity_false, fc_eigen_false, fc_level_one_false, fc_route_collapses",
     receipt=VAULT + "solve/gapiso/whole/FullProofS105.log (standard axioms each)",
     date="2026-12-03",
     note="Jared proved the pinned FormalConjectures modularityConjecture statement is false for EVERY elliptic curve over ℚ, so any route through it is vacuous; the corrected period-one form feeds Rat_weakBSD_of_modularity1_rank.")
node("C1d", X1, 650, "L-series bounds (Tower)", "|aₙ| ≤ n², abscissa ≤ 3, Euler product", "jared", "closed",
     decl="FullBSDTower.abs_LFunction_le_sq, LSeriesSummable_of_three_lt, abscissa_le_three, LFunction_isMultiplicative, abs_local_ap_le",
     receipt=VAULT + "solve/strongbsd/tower/Tower.log", date="2026-12-11")
edge("root", "C1"); edge("C1", "C1a"); edge("C1b", "C1", "superseded"); edge("C1c", "C1a", "supports"); edge("C1d", "C1", "supports")

# ---------------- C2: order = rank ----------------
X2 = 760
node("C2", X2, 170, "② order at 1 = rank", "meromorphicOrderAt L 1 = finrank ℤ E(ℚ)", "openai", "closed",
     decl="WeierstrassCurve.Affine.Rat.weakBSD", receipt=OAI + "lean/OAI/NumberTheory/BSD/WeakBSD.lean ; lean/ComparatorChallenges/BSD.json ; consumed without error inside the frozen theorem in the real environment: logs/S13r_fullBSD_Q.log, logs/S15a_fullBSD_Q.log (2026-12-21)",
     date="2026-12-19")
node("C2a", X2, 290, "Rank circuit", "RADCOM.main (analytic = algebraic rank)", "openai", "closed",
     decl="OAI.NumberTheory.BSD.RADCOM.main", receipt=OAI + "lean/OAI/NumberTheory/BSD/RADCOM.lean:11", date="2026-12-19")
node("C2b", X2, 410, "21 curves, weak BSD", "6 at analytic rank two (34, 41, 137, 257, 313, 353)", "jared", "closed",
     decl="E41_weakBSD_final, E137_weakBSD_final, E34Cert.actual_E34_weakBSD, E257/E313/E353_weakBSD_final, + 15 at rank 0/1",
     receipt=VAULT + "docs/CURVE_RECEIPTS.md (every final print: propext, Classical.choice, Quot.sound)",
     date="2026-12-02 (E41, E137) .. 2026-12-03 (E34)",
     note="First kernel-checked weak BSD at analytic rank two, dated disclosure 2026-12-02, seventeen days before OpenAI's general proof.", big=True)
node("C2c", X2, 530, "Rank engines", "descent at any rank · rank-two bridge", "jared", "closed",
     decl="weakBSD_rank_of_descent, weakBSD_rank_two_of_bridge_descent",
     receipt=VAULT + "DISCLOSURE-2026-12-02.md (standard axioms only)", date="2026-12-02")
node("C2d", X2, 650, "Universal reduction", "weak BSD ⇐ period-one modularity + rank", "jared", "closed",
     decl="Rat_weakBSD_of_modularity1_rank", receipt=VAULT + "solve/gapiso/whole/FullProofS105.log", date="2026-12-03")
node("C2e", X2, 770, "Order is finite", "order_ne_top (L not locally 0)", "jared", "closed",
     decl="FullBSDTower.order_ne_top", receipt=VAULT + "solve/strongbsd/tower/Tower.log", date="2026-12-11")
node("C2f", X2, 890, "Our order = rank step", "n ≤ r (Euler system) · r ≤ n", "open", "superseded-open",
     decl="(named holes in TB15_285R1 :2301)", receipt=VAULT + "solve/strongbsd/fullbsd-20261212/STATE.md (error 2301:8)",
     date="open on 12-12", note="Superseded by OpenAI's weakBSD.", faded=True)
edge("root", "C2"); edge("C2", "C2a"); edge("C2a", "C1a"); edge("C2b", "C2", "instances"); edge("C2c", "C2b"); edge("C2d", "C2", "supports")
edge("C1c", "C2d", "supports"); edge("C2e", "C2f"); edge("C2f", "C2", "superseded")

# ---------------- C3: Sha finite ----------------
X3 = 1070
node("C3", X3, 170, "③ Sha is finite", "Finite E.tateShafarevich", "openai", "closed",
     decl="WeierstrassCurve.Affine.Rat.finite_tateShafarevich",
     receipt=OAI + "lean/OAI/NumberTheory/ShaFiniteness/Comparator.lean:113 ; lean/ComparatorChallenges/ShaFiniteness.json ; consumed without error inside the frozen theorem in the real environment: logs/S13r_fullBSD_Q.log, logs/S15a_fullBSD_Q.log (2026-12-21)",
     date="2026-12-19")
node("C3a", X3, 290, "H¹ by cocycles", "ShaH1 · ShaH1Class · ShaJoin · ShaOrbit", "jared", "closed",
     decl="FullBSDSha.kerD1Equiv, classOf_surjective, classOfCrossed_eq_zero_iff, torsion_class_lift, two_torsion_class_lift",
     receipt=VAULT + "solve/strongbsd/sha/*.log (0 errors, standard axioms)", date="2026-12-12",
     note="Mathlib had no cocycle description of continuous H¹; Jared's modules give it and lift Sha[N] into E[N]-valued crossed homomorphisms.")
node("C3b", X3, 410, "Kummer + halving", "every point of E(ℚ̄) is 2·Q; Kummer cocycle", "jared", "closed",
     decl="FullBSDSha.exists_two_smul_eq, kummer_crossed, kummer_principal_iff",
     receipt=VAULT + "solve/strongbsd/sha/ShaKummer2.log", date="2026-12-12")
node("C3c", X3, 530, "Division by p in E(ℚ̄)", "zsmul formula ports (PR 41197, 13782)", "jared", "closed",
     decl="PR41197.WeierstrassCurve.zsmul_eq_smulEval, Universal.Affine.zsmul_point_eq_smulX_smulY",
     receipt=EV10 + "zsmul.log (0 errors, standard axioms); edspr.log (0 errors)", date="2026-12-11",
     note="Ports of open Mathlib PRs 13782 (Angdinata, elliptic divisibility sequences) and 41197 into our stack.")
node("C3d", X3, 650, "Sha[p] finite via Hermite", "kernel field unramified outside 2pΔ", "unknown", "inline",
     decl="(steps inside TB15_285R1, lines ~1650-2200)", receipt=VAULT + "solve/strongbsd/fullbsd-20261212/TB15_285R1_fullBSD_Q.fire.log",
     date="12-11 .. 12-12",
     note="Kernel-accepted inside the open whole proof except the ¬IsIntegral step (errors 1701:111, 1702:57). Not a standalone declaration.", faded=True)
node("C3e", X3, 770, "Two hidden holes", "?sha_uniform_exponent · ?local_decomposition_root", "open", "superseded-open",
     decl="named holes, TB15_285R1 lines 269 and 1899", receipt=VAULT + "solve/strongbsd/fullbsd-20261212/STATE.md (added 2026-12-21)",
     date="open on 12-12", note="One N killing every class of Sha was the real wall of our route. Superseded by OpenAI's finiteness.", faded=True)
edge("root", "C3"); edge("C3a", "C3d"); edge("C3b", "C3d"); edge("C3c", "C3d"); edge("C3d", "C3e"); edge("C3e", "C3", "superseded")

# ---------------- C4: the leading coefficient (frontier) ----------------
node("C4", 2040, 170, "④ Leading coefficient", "trailing coeff of L at 1 = bsdQuotient E", "open", "open",
     decl="meromorphicTrailingCoeffAt L 1 = bsdQuotient E",
     receipt=VAULT + "solve/strongbsd/fullbsd-20261212/STATE.md (error 2384:81) ; " + EV21 + "S1/S2/S3",
     date="OPEN 2026-12-21",
     note="The remaining frontier. Not in openai/math for ℚ (386.md: full formula only over global function fields). "
          "STATE 2026-12-21 16:50 (logs/Y3a_fullBSD_Q.log, real environment): the frozen theorem elaborates as ONE whole proof "
          "with exactly 5 errors, all named holes: M8a rationality r=0 (Manin-Drinfeld, classical), M8b rationality r>=1 "
          "(frontier at r>=2), Q2a analytic p-part (frontier), Q4a x2 Tamagawa topology (classical). Every other step, "
          "including Jared's Tower ports and the Q3 positivity chain, is kernel-accepted inside it.",
     frontier=True, big=True)
edge("root", "C4")

node("L1", 1420, 290, "Coefficient as a limit", "L(s)/(s−1)^r → trailing coeff", "mathlib", "closed",
     decl="MeromorphicAt.tendsto_nhds_meromorphicTrailingCoeffAt",
     receipt="Mathlib (d13f23b in today's stack); elaborates without error in " + EV10 + "TB15_285R1 and today's S1-S3",
     date="library")
edge("C4", "L1")

# factors
node("F0", 1780, 290, "Every factor is defined", "and the quotient is a real number > 0", "open", "open",
     decl="(needed by S2; by S1 r = 0 to divide)", receipt="", date="partly closed",
     note="Nonzero: period, regulator, torsion closed by Jared; Tamagawa open. Positive: not yet banked for period or regulator.")
edge("C4", "F0")
FX1, FX2 = 1660, 1900
node("F1", FX1, 410, "Period Ω ≠ 0", "real period > 0, 1/√ integrable", "jared", "closed",
     decl="FullBSDTower.period_ne_zero, realPeriod_pos, realPeriodIntegrand_integrable, disc_factor_pos, minimalDiscriminant_ne_bot",
     receipt=VAULT + "solve/strongbsd/tower/Tower.log", date="2026-12-11")
node("F2", FX1, 530, "Regulator ≠ 0", "Néron–Tate Gram determinant", "jared", "closed",
     decl="FullBSDTower.regulator_ne_zero", receipt=VAULT + "solve/strongbsd/tower/Tower.log", date="2026-12-11")
node("F3", FX1, 650, "Canonical height theory", "Tate limit, parallelogram, ĥ = 0 ⇔ torsion", "jared", "closed",
     decl="FullBSDTower.canonical_spec, canonical_parallelogram, torsion_of_canonicalHeight_eq_zero, neronTate_comm, neronTate_add_left, quad_bound",
     receipt=VAULT + "solve/strongbsd/tower/Tower.log", date="2026-12-11")
node("F4", FX1, 770, "Ω > 0 and Reg > 0", "S2 calls period_pos, regulator_pos", "open", "open",
     decl="WeierstrassCurve.period_pos, Affine.Point.regulator_pos (assumed by S2)", receipt="no declaration found",
     date="open", note="Short from the ≠ 0 lemmas plus nonnegativity. 12-21: Reg nonnegativity is now kernel-accepted inside T46a (gram_det_nonneg via PSD, in FullBSDTower.gram_index_sq_any_rank, which has no holes, logs/T46a_fullBSD_Q.log); still OPEN until a standalone #print axioms receipt + regulator_pos / period_pos declarations.")
node("F5", FX2, 410, "Torsion is finite", "|E(ℚ)_tors| ≥ 1", "jared", "closed",
     decl="FullBSDTower.torsion_finite", receipt=VAULT + "solve/strongbsd/tower/Tower.log", date="2026-12-11",
     note="Also proved inline in S1-S3 from Mordell–Weil.")
node("F6", FX2, 530, "|Sha| ≥ 1", "Nat.card_pos from ③ (OpenAI)", "openai", "inline",
     decl="Nat.card_pos + Rat.finite_tateShafarevich", receipt="inline in " + EV21 + "S1-S3 (hShaPos)", date="2026-12-21")
node("F7", FX2, 650, "Tamagawa product ≠ 0", "each c_p finite and ≥ 1", "open", "open",
     decl="Projective.tamagawaProduct_ne_zero (assumed by S2)",
     receipt=VAULT + "solve/strongbsd/fullbsd-20261212/STATE.md (error 2275:8)", date="open",
     note="Nat.card of an infinite set is 0, so each local c_p needs E(ℚ_p)/E₀(ℚ_p) finite. Reduced on the kernel (X3, Y3a) to one "
          "statement: E(K_v) is a compact topological group with E₀ open (finite_translates_of_addSubgroup accepted). Classical, open. 12-21 22:3x: every bad-prime piece is kernel-checked in graph/topo_lane.lean (EXIT 0, std axioms: isOpen_E0_intTop, intTop_eq_projTop, compactSpace_intTop, t2Space_intTop, continuous_shiftPts); good primes closed in the parent (RS32a+). OPEN until wired into fullBSD_Q with a receipt.", frontier=True)
node("F8", FX2, 770, "√|disc ℚ| = 1", "NumberField.discr_rat", "mathlib", "closed",
     decl="NumberField.discr_rat", receipt="Mathlib", date="library")
for f in ["F1", "F2", "F5", "F6", "F7", "F8"]:
    edge("F0", f)
edge("F3", "F2"); edge("F1", "F4"); edge("F2", "F4"); edge("F4", "F0")

# routes
RX = [2160, 2405, 2650]
node("R1", RX[0], 290, "Route S1 · rank split", "r = 0 central value; r ≥ 1 derivative", "open", "open",
     decl="S1_fullBSD_Q.lean", receipt=EV21 + "S1_fullBSD_Q.lean, S1m_fullBSD_Q.lean (12-21 shots)", date="2026-12-21",
     note="Kernel result for today's shots is not on disk here.")
node("R1a", RX[0], 410, "r = 0: L(1) = Ω·|Sha|·∏c_p / |tors|²", "the shot closes it by simp", "open", "open",
     decl="(S1 branch hr)", receipt="", date="open",
     note="This is BSD at rank zero. simp cannot prove it.", frontier=True)
node("R1b", RX[0], 530, "Coeff = L⁽ʳ⁾(1)/r!", "trailing_eq_iteratedDeriv + bsd_limit_iff_derivative", "jared", "closed",
     decl="Q4aProof.trailing_eq_iteratedDeriv, Q4aProof.bsd_limit_iff_derivative (RS57a/b; banked alone as LimitLane.*)",
     receipt=EV21 + "logs/limit_lane.log: [propext, Classical.choice, Quot.sound] (0 errors, 30 s, Mathlib d13f23b7)",
     date="2026-12-22",
     note="For an entire L with a zero of exact order r at 1, the trailing coefficient is L⁽ʳ⁾(1)/r!, and the frozen "
          "limit (s-1)^(-r)·L(s) → c is equivalent to L⁽ʳ⁾(1)/r! = c. Fired standalone from graph/limit_lane.lean.")
node("R1c", RX[0], 650, "L⁽ʳ⁾(1)/r! = Ω·Reg·|Sha|·∏c_p/|tors|²", "S1 ends with hlim.trans rfl", "open", "open",
     decl="(S1 final line)", receipt="", date="open", note="The rank ≥ 1 leading-term identity itself.", frontier=True)
edge("C4", "R1"); edge("R1", "R1a"); edge("R1", "R1b"); edge("R1b", "R1c")
node("R1a0", RX[0], 770, "Reg = 1 at rank 0", "finrank quotient 0, empty Gram det", "unknown", "inline",
     decl="(S7m have hreg, S5/S7 R1a0 block)", receipt=EV21 + "logs/S7m_fullBSD_Q.log (no error on these lines; only named holes stand)",
     date="2026-12-21", note="Kernel-accepted inside the S7m probe whole proof. Not a standalone declaration yet; bank it as a lemma to make it CLOSED.")
node("R1a5", RX[0], 890, "Positive rational, all v_p = 0 ⇒ 1", "num/den valuation argument", "unknown", "inline",
     decl="(S7m have key)", receipt=EV21 + "logs/S7m_fullBSD_Q.log (no error on these lines)",
     date="2026-12-21", note="Kernel-accepted inside the S7m probe. Bank as a standalone lemma.")
edge("R1a", "R1a0"); edge("R1a", "R1a5")

node("R2", RX[1], 290, "Route S2 · p-parts", "needs every factor > 0; ratio in ℚ; all p-adic valuations 0", "open", "open",
     decl="S2_fullBSD_Q.lean", receipt=EV21 + "S2_fullBSD_Q.lean", date="2026-12-21")
node("R2a", RX[1], 410, "Coefficient is real", "L(s̄) = conj L(s)", "jared", "closed",
     decl="Q4aProof.iteratedDeriv_real_of_LSeries (+ conj_symm_of_LSeries, iteratedDeriv_real; RS57a/b; banked alone as LimitLane.*)",
     receipt=EV21 + "logs/limit_lane.log: [propext, Classical.choice, Quot.sound] (0 errors, 30 s, Mathlib d13f23b7)",
     date="2026-12-22",
     note="An entire L that agrees with an integer-coefficient L-series on Re s > 3/2 has every iterated derivative "
          "real at s = 1, so L⁽ʳ⁾(1)/r! is a real number. Fired standalone from graph/limit_lane.lean.")
node("R2b", RX[1], 530, "c / (Ω·Reg) ∈ ℚ", "leadingCoeff_div_bsdQuotient_rat", "open", "open",
     decl="WeierstrassCurve.Affine.Rat.leadingCoeff_div_bsdQuotient_rat (assumed)", receipt="name not in openai/math (code search)",
     date="open", note="Known classically only at rank ≤ 1 (Manin–Drinfeld; Gross–Zagier). STATE 2026-12-21 17:59 (logs/K11, real environment, whole proof 11 errors all named): every rank's leading coefficient is kernel-written as a cofactor value g(1) (L = (z-1)^r g near 1); rank 2 additionally reduced through graph/R2_twist_decoupling.lean (0 errors) so the ONLY rank-2 input left is M8b2c_twisted_higher_GZ: L''(E_K,1) = c·Ω·Reg·L(E^D,1), c ∈ ℚ. Still open (no standard-axiom receipt).", frontier=True)
node("R2c", RX[1], 650, "p-part of BSD, every p", "pPart_BSD", "open", "open",
     decl="WeierstrassCurve.Affine.Rat.pPart_BSD (assumed)", receipt="name not in openai/math (code search)",
     date="open", note="Research frontier: Iwasawa main conjectures give many p at rank ≤ 1, not all p in general.", frontier=True)
node("R2d", RX[1], 770, "p-primary Selmer corank = rank", "every prime p (OpenAI, 386.md)", "openai", "closed",
     decl="(declaration name not located; scope stated in lean/docs/386.md)", receipt=OAI + "lean/docs/386.md",
     date="2026-12-19", note="A donor for S2: coranks, not the p-adic size of the leading term.")
edge("C4", "R2"); edge("R2", "R2a"); edge("R2", "R2b"); edge("R2", "R2c"); edge("R2d", "R2c", "supports")

node("R3", RX[2], 290, "Route S3 · Mellin", "L from the newform f_E, moments of log t", "open", "open",
     decl="S3_fullBSD_Q.lean", receipt=EV21 + "S3_fullBSD_Q.lean", date="2026-12-21")
node("R3a", RX[2], 410, "L(s) = Mellin of f_E", "f_E from ① modularity; lSeries_eq_mellin", "open", "open",
     decl="lSeries_eq_mellin (assumed)", receipt="name not in openai/math (code search)", date="open",
     note="Standard; modularity (closed) supplies f_E.")
node("R3b", RX[2], 530, "L⁽ⁿ⁾(1) = ∫ f·(log t)ⁿ", "iteratedDeriv_mellin_at_one", "open", "open",
     decl="iteratedDeriv_mellin_at_one (assumed)", receipt="name not in openai/math (code search)", date="open")
node("R3c", RX[2], 650, "Ω·Reg·|Sha|·∏c_p/|tors|² = moment / r!", "period_eq_mellin", "open", "open",
     decl="WeierstrassCurve.Affine.Rat.period_eq_mellin (assumed)", receipt="", date="open",
     note="This restates the BSD formula itself; the route does not reduce it.", frontier=True)
node("R3d", RX[2], 770, "Rank-two moments, certified", "E34: ∫(log t)² f ≥ 6821/100; E41..E353", "jared", "closed",
     decl="E34Cert.certified_second_moment, actual_E34_second_derivative_nonzero, logsq_pos_of_cert (E41, E137, E257, E313, E353)",
     receipt=VAULT + "evidence/bsd-e34-full-close-20261203/receipts/final_shared_replay.log ; docs/CURVE_RECEIPTS.md",
     date="2026-12-02 .. 2026-12-03",
     note="Exact kernel lower bounds on exactly the r = 2 moment this route needs, for six curves. They prove L''(1) ≠ 0; they do not pin its value.", big=True)
edge("C4", "R3"); edge("R3", "R3a"); edge("R3a", "R3b"); edge("R3b", "R3c"); edge("R3d", "R3b", "instances"); pass

node("D1", 1420, 410, "Full BSD over function fields", "donor only: a different base field", "openai", "closed",
     decl="OAI.ArithmeticGeometry.FunctionField.Comparator.birch_swinnerton_dyer",
     receipt=OAI + "lean/ComparatorChallenges/FunctionFieldBSD.json", date="2026-12-19",
     note="Different base field. A donor of machinery (Néron–Tate heights, regulators), not a proof over ℚ.")
pass

nodes_by_id = {n["id"]: n for n in N}
for e in E:
    assert e["source"] in nodes_by_id and e["target"] in nodes_by_id, e

campaign = {
    "2026-12-10..12": {
        "folder": EV10, "lean_files": 608, "fire_logs": 494,
        "trajectory": "S1-S78 (12-10/11): 0-10 errors with sorryAx from the FormalConjectures definition; FROZEN2/FROZEN3 (12-11, sorry-free target): 15 errors; "
                      "families KA..GG (12-11, 30 steps on the Sha-first spine); TB series (12-11..12, 352 kernel logs): best TB15_285R1 = 5 errors, no sorry, 2,386 lines",
        "false_zeros": "TB15_147 (log = 'Connection closed', no kernel run) and S36 (EXIT 124 timeout) show 0 errors but are not results",
        "best": "TB15_285R1_fullBSD_Q.lean sha256 f332bd1d…",
        "standing_errors": ["1701:111 assumption (¬IsIntegral)", "1702:57 assumption", "2275:8 tamagawaProduct ≠ 0",
                            "2301:8 order = rank", "2384:81 limit not identified with trailing coefficient"],
        "hidden_holes": ["?sha_uniform_exponent (line 269)", "?local_decomposition_root (line 1899)",
                         "HasseWeil.exists_hasMeromorphicContinuation (FC sorry, line 260)"],
    },
    "2026-12-21": {"folder": EV21, "shots": ["S1 rank split", "S1m (S1 variant)", "S2 p-parts", "S3 Mellin"],
                   "kernel_result": "not on disk in this folder (fire.sh writes logs on the Lean box, which this session did not touch)"},
}

meta = {
    "theorem": "FullBSDQ.fullBSD_Q (E : Affine ℚ) [E.IsElliptic] : NumberField.StrongBSD E",
    "environment": "openai/math lean/ (Lean v4.34.1, Mathlib d13f23b7, TauCeti 3bed7e37), FC definitions 3858303e",
    "built": "2026-12-21",
    "rule": "CLOSED only with a Lean declaration that has no sorry and a standard-axiom receipt (propext, Classical.choice, Quot.sound).",
    "env_caveat": "Jared's Tower, Sha and curve receipts were kernel-checked on the FormalConjectures stack (Lean v4.33.1, FC 9097e2f). "
                  "Today's freeze runs on openai/math (Lean v4.34.1). The statements match, but those modules have not yet been re-fired in the new stack.",
    "closers": {k: v["label"] for k, v in CLOSERS.items()},
}

with open(os.path.join(OUT, "obligations.json"), "w", encoding="utf-8") as fh:
    json.dump({"meta": meta, "nodes": [{k: v for k, v in n.items() if k not in ("x", "y", "big")} | {"layout": [n["x"], n["y"]]} for n in N],
               "edges": E, "campaigns": campaign}, fh, ensure_ascii=False, indent=1)

# ---------------- SVG ----------------
W, H = 2780, 1010
BW, BH = 222, 80

def esc(s):
    return html.escape(s, quote=True)

def wrap(s, n):
    out, line = [], ""
    for w in s.split(" "):
        if len(line) + len(w) + 1 > n and line:
            out.append(line); line = w
        else:
            line = (line + " " + w).strip()
    if line: out.append(line)
    return out

svg = [f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {W} {H}" width="{W}" height="{H}" font-family="Segoe UI, Inter, Helvetica, Arial, sans-serif">']
svg.append('<defs><marker id="ar" viewBox="0 0 10 10" refX="9" refY="5" markerWidth="7" markerHeight="7" orient="auto-start-reverse"><path d="M0,0 L10,5 L0,10 z" fill="#9aa3ad"/></marker>'
           '<filter id="glow" x="-20%" y="-20%" width="140%" height="140%"><feGaussianBlur stdDeviation="5" result="b"/><feMerge><feMergeNode in="b"/><feMergeNode in="SourceGraphic"/></feMerge></filter></defs>')
# column bands
bands = [(40, 260, "What the statement needs"), (350, 560, "① continuation"), (660, 870, "② order = rank"),
         (970, 1180, "③ Sha finite"), (1290, 2765, "④ leading coefficient — the open frontier")]
for x0, x1, lab in bands:
    fill = "#fff6f5" if "frontier" in lab else "#fafbfc"
    svg.append(f'<rect x="{x0}" y="118" width="{x1-x0}" height="{H-140}" rx="14" fill="{fill}" stroke="#eceff2"/>')
    svg.append(f'<text x="{x0+14}" y="140" font-size="13" fill="#6b7480" font-weight="600">{esc(lab)}</text>')
# route sub-labels
svg.append(f'<text x="1560" y="880" font-size="12" fill="#8a929c">factors of bsdQuotient</text>')

def anchor(n, bottom=True):
    h = BH + (14 if n["big"] else 0)
    return (n["x"], n["y"] + (h if bottom else 0))

for e in E:
    a, b = nodes_by_id[e["source"]], nodes_by_id[e["target"]]
    # draw from upper node bottom to lower node top
    if a["y"] <= b["y"]:
        (x1, y1), (x2, y2) = anchor(a, True), anchor(b, False)
    else:
        (x1, y1), (x2, y2) = anchor(a, False), anchor(b, True)
    my = (y1 + y2) / 2
    dash = {"superseded": ' stroke-dasharray="5 5"', "analogy": ' stroke-dasharray="2 5"', "earlier": ' stroke-dasharray="5 5"',
            "supports": ' stroke-dasharray="7 4"', "instances": ' stroke-dasharray="7 4"'}.get(e["kind"], "")
    col = "#d9a04a" if e["kind"] in ("instances",) else ("#c8372d" if (a["frontier"] and b["status"] == "open") else "#aab2bb")
    op = ' opacity="0.55"' if (a["superseded"] or b["superseded"]) else ""
    marker = ' marker-end="url(#ar)"' if e["kind"] != "needs" else ""
    svg.append(f'<path d="M{x1},{y1} C{x1},{my} {x2},{my} {x2},{y2}" fill="none" stroke="{col}" stroke-width="1.4"{dash}{op}{marker}/>')

for n in N:
    c = CLOSERS[n["closer"]]
    h = BH + (14 if n["big"] else 0)
    x, y = n["x"] - BW / 2, n["y"]
    op = ' opacity="0.6"' if n["superseded"] else ""
    tip = f'{n["title"]}\n{n["declaration"]}\nclosed by: {c["label"]}\nreceipt: {n["receipt"]}\n{n["date"]}\n{n["note"]}'
    svg.append(f'<g{op}><title>{esc(tip)}</title>')
    if n["frontier"]:
        svg.append(f'<rect x="{x-4}" y="{y-4}" width="{BW+8}" height="{h+8}" rx="12" fill="none" stroke="#e0574b" stroke-width="2.5" filter="url(#glow)"/>')
    dash = ' stroke-dasharray="4 3"' if n["status"] in ("inline", "superseded-open") else ""
    sw = 2.2 if n["status"] == "open" else 1.4
    svg.append(f'<rect x="{x}" y="{y}" width="{BW}" height="{h}" rx="9" fill="{c["fill"]}" stroke="{c["stroke"]}" stroke-width="{sw}"{dash}/>')
    svg.append(f'<rect x="{x}" y="{y}" width="5" height="{h}" rx="2" fill="{c["stroke"]}"/>')
    ty = y + 18
    for i, ln in enumerate(wrap(n["title"], 30)[:2]):
        svg.append(f'<text x="{x+13}" y="{ty}" font-size="12.5" font-weight="650" fill="#1f2630">{esc(ln)}</text>'); ty += 15
    for ln in wrap(n["sub"], 38)[:2]:
        svg.append(f'<text x="{x+13}" y="{ty}" font-size="10.5" fill="#4b5563">{esc(ln)}</text>'); ty += 13
    who = {"open": "OPEN", "unknown": "inline only"}.get(n["closer"], c["label"].split(" (")[0])
    if n["status"] == "superseded-open": who = "was open · bypassed"
    tag = f'{who}' + (f' · {n["date"][:10]}' if n["date"].startswith("2026") and n["closer"] in ("jared", "openai") else "")
    svg.append(f'<text x="{x+13}" y="{y+h-8}" font-size="10" font-weight="600" fill="{c["stroke"]}">{esc(tag)}</text>')
    svg.append('</g>')
svg.append('</svg>')
SVG = "\n".join(svg)
with open(os.path.join(OUT, "obligation-graph.svg"), "w", encoding="utf-8") as fh:
    fh.write(SVG)

# ---------------- HTML ----------------
legend = "".join(f'<span class="lg"><i style="background:{v["fill"]};border-color:{v["stroke"]}"></i>{esc(v["label"])}</span>' for v in CLOSERS.values())
rows = []
order = {"open": 0, "jared": 1, "openai": 2, "tauceti": 3, "mathlib": 4, "fc": 5, "unknown": 6}
for n in sorted(N, key=lambda n: (order[n["closer"]], n["id"])):
    c = CLOSERS[n["closer"]]
    st = {"closed": "closed", "defined": "definition", "open": "OPEN", "inline": "inline only", "superseded-open": "was open, bypassed"}[n["status"]]
    rows.append(f'<tr><td><span class="dot" style="background:{c["stroke"]}"></span>{esc(n["title"])}</td><td>{esc(st)}</td><td>{esc(c["label"])}</td>'
                f'<td class="mono">{esc(n["declaration"])}</td><td class="mono small">{esc(n["receipt"])}</td><td>{esc(n["date"])}</td><td class="small">{esc(n["note"])}</td></tr>')

n_open = sum(1 for n in N if n["status"] == "open")
n_j = sum(1 for n in N if n["closer"] == "jared")
page = f"""<!doctype html><html lang="en"><head><meta charset="utf-8"><title>Strong BSD over ℚ — obligation graph</title>
<style>
body{{margin:0;background:#ffffff;color:#1f2630;font:15px/1.55 "Segoe UI",Inter,Helvetica,Arial,sans-serif}}
.wrap{{max-width:1500px;margin:0 auto;padding:28px 32px}}
h1{{font-size:24px;font-weight:650;margin:0 0 6px}} p.lede{{max-width:980px;color:#3a434e;margin:6px 0 16px}}
.legend{{display:flex;flex-wrap:wrap;gap:16px;margin:10px 0 14px;font-size:13px;color:#3a434e}}
.lg i{{display:inline-block;width:16px;height:12px;border:2px solid;border-radius:3px;margin-right:6px;vertical-align:-2px}}
.keys{{font-size:12.5px;color:#5a636e;margin-bottom:10px}}
.scroll{{overflow-x:auto;border:1px solid #eceff2;border-radius:14px;background:#fff}}
.cards{{display:grid;grid-template-columns:repeat(auto-fit,minmax(300px,1fr));gap:14px;margin:18px 0}}
.card{{border:1px solid #eceff2;border-radius:12px;padding:12px 16px;background:#fcfcfd}}
.card b{{display:block;margin-bottom:4px}}
table{{border-collapse:collapse;width:100%;font-size:12.5px;margin-top:10px}}
th,td{{text-align:left;vertical-align:top;padding:7px 8px;border-bottom:1px solid #f0f2f4}}
th{{color:#6b7480;font-weight:600}} .mono{{font-family:Consolas,Menlo,monospace;font-size:11.5px}} .small{{font-size:11.5px;color:#4b5563}}
.dot{{display:inline-block;width:9px;height:9px;border-radius:50%;margin-right:7px}}
h2{{font-size:17px;margin:26px 0 6px}}
</style></head><body><div class="wrap">
<h1>Strong Birch and Swinnerton-Dyer over ℚ: every obligation and who closed it</h1>
<p class="lede">Three of the four parts of <span class="mono">fullBSD_Q</span> are now kernel-checked: the L-function continues, its order at 1 equals the rank, and Sha is finite.
The one part still open is the leading coefficient: the identity L*(E,1) = Ω·Reg·|Sha|·∏c<sub>p</sub> / |E<sub>tors</sub>|². Jared's own work closed {n_j} of the boxes below.
It includes the first kernel-checked weak BSD at analytic rank two (dated 2026-12-02), seventeen days before OpenAI's general proof, and certified second-derivative moments for six rank-two curves, which sit on route S3.</p>
<div class="legend">{legend}</div>
<div class="keys">Red glow = the open frontier ({n_open} open boxes). Dashed, faded boxes = our earlier route through that conjunct, bypassed now that OpenAI closed it. Gold dashed arrows = curve-specific instances. Hover any box for its declaration and receipt.</div>
<div class="scroll">{SVG}</div>
<div class="cards">
<div class="card"><b>The frontier, plainly</b>Every route to ④ still needs the BSD identity itself. S1 needs L(1) = Ω·|Sha|·∏c<sub>p</sub>/|tors|² at rank 0 and the derivative version above it. S2 needs a rationality theorem and the p-part of BSD for every prime. S3 needs the Mellin moment to equal the quotient, which restates BSD. Smaller missing pieces: the Tamagawa product is nonzero, Ω &gt; 0, Reg &gt; 0, and the coefficient is real.</div>
<div class="card"><b>Where Jared's work plugs in</b>The 12-11 sorry-free target. The Mordell–Weil port. The 62-lemma Tower: L-series bounds, finite order, canonical heights, regulator ≠ 0, period ≠ 0, finite torsion. The Sha H¹ and Kummer modules. Weak BSD for 21 curves, six at rank two (12-02/03). The E34 to E353 moment certificates on route S3. The proof that the FormalConjectures modularity spec is false (12-03).</div>
<div class="card"><b>Kernel receipts and their stack</b>OpenAI's declarations are checked by openai/math's comparator with standard axioms only. Jared's receipts are kernel prints of <span class="mono">[propext, Classical.choice, Quot.sound]</span> on the FormalConjectures stack (Lean v4.33.1). They have not yet been re-fired on today's openai/math stack (v4.34.1). Today's shots S1–S3 have no kernel log on disk here.</div>
</div>
<h2>12-10 → 12-12 whole-proof campaign</h2>
<p class="small">608 whole-proof files and 494 fire logs. Error count went 15 → 5. The best file, TB15_285R1 (2,386 lines, no sorry), stood at 5 errors: 1701 and 1702 (an assumption step on the Sha spine), 2275 (Tamagawa product ≠ 0), 2301 (order = rank) and 2384 (leading coefficient). Three more holes sat outside the error list: ?sha_uniform_exponent, ?local_decomposition_root, and the FormalConjectures continuation sorry. Two logs read "0 errors" but are not results: TB15_147 is a dropped SSH connection and S36 is a timeout (EXIT 124).</p>
<h2>Every box, with its receipt</h2>
<table><tr><th>Obligation</th><th>Status</th><th>Closed by</th><th>Lean declaration</th><th>Receipt</th><th>Date</th><th>Note</th></tr>
{''.join(rows)}</table>
<p class="small" style="margin-top:18px">Built 2026-12-21 from oracle/evidence/solve-strongbsd-20261221, oracle/evidence/solve-fullbsd-20261210, github jaredwilder/weak-bsd-analytic-rank-two, github openai/math and TauCeti@3bed7e37. Data: obligations.json.</p>
</div></body></html>"""
with open(os.path.join(OUT, "obligation-graph.html"), "w", encoding="utf-8") as fh:
    fh.write(page)
print("nodes", len(N), "edges", len(E), "open", n_open, "jared", n_j)
