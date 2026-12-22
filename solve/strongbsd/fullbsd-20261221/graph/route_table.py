"""route_table.py - the shortest route to the full proof, hole by hole, from the parent's newest REAL fire.

For every named hole in the newest log (or SHOT=<name>): its class (CLASSIC / SHORT / FRONTIER), the ready
file that closes or reduces it, its cost, and the one volley that shortens the route most.  The table is the
order: fire every READY file in ONE fire.sh call beside the spine; never spend a spine fire on a hole whose
row says READY until that module has come back.
Usage:  python graph/route_table.py            selftest: --selftest
"""
import os, re, sys

G = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, G)
import shot_stream as ss  # noqa: E402

ROUTE = [  # (hole regex, class, ready file or None, cost, closer)
    (r"^GZ_on_OAI_points_r1", "CLASSIC", None, "L",
     "rank 1 = Gross-Zagier for the Heegner point vs OpenAI's RADCOM.independent point (classical; Heegner points + GZ formula not in Mathlib)"),
    (r"^Gram_index_sq", "CLASSIC", "Gram_rk_plan.lean", "M",
     "rank-r index^2: det Gram(sublattice basis) = [L : L']^2 * Reg - change of basis det (Matrix.det_mul, det of an integer matrix squared); generalizes the kernel-accepted rank-1 pairing_eq_index_sq_mul_reg"),
    (r"^GZ_on_OAI_points", "FRONTIER", "R2_twist_decoupling.lean", "FRONTIER",
     "Gross-Zagier-type height identity for the twisted L at rank >= 3: no known identity (rank 1 = Gross-Zagier, rank 2 = M8b2c)"),
    (r"^Q4a_reduction_of_sum", "CLASSIC", "gemini_q4a_fire_v2.lean", "M",
     "3 cases: q1~q2 over K (dblXYZ, map_dblXYZ) and reductions non-equivalent (addXYZ, map_addXYZ + add_of_not_equiv) close NOW for ANY ring hom; only q1-bar ~ q2-bar with q1 !~ q2 (addXYZ = 0 mod pi, rescale) is Silverman VII.2.1 = Gemini nonsingular_of_line_on_cubic"),
    (r"^M8b2a_", "CLASSIC", "R2_twist_decoupling.lean", "S",
     "L = (z-1)^2 g  =>  L''(1) = 2 g(1): FullBSDQ.Frontier.deriv2_mul_of_double_zero with f = (z-1)^2 (kernel-accepted; its control example computes f''(1))"),
    (r"^M8b2b_", "CLASSIC", None, "S", "L(1) = L'(1) = 0 from analytic order 2 (closed in H1)"),
    (r"^M8b2c_|twisted_higher_GZ", "FRONTIER", "R2_twist_decoupling.lean", "FRONTIER",
     "THE wall at rank 2: L''(E_K,1) = c * Omega * Reg * L(E^D,1), c in Q (number-field higher Gross-Zagier); first target E34"),
    (r"^M8b3_", "FRONTIER", "R2_twist_decoupling.lean", "FRONTIER",
     "rank >= 3 through the same twist decoupling (N2-N4: meromorphicTrailingCoeffAt_mul): needs L^(r)(E_K,1) = c * Omega * Reg * L(E^D,1); no known identity"),
    (r"^M8b2_rank_ge_three|rank_ge_three", "FRONTIER", None, "FRONTIER",
     "rank >= 3: same twisted route with L^(r)(E_K,1); no known identity"),
    (r"^M8a_L1_is_real", "CLASSIC", None, "S",
     "hoist the conj-symmetry M = L (built inside hreal by the identity theorem) and read it at s = 1"),
    (r"^M8a_L1_re_is_bsd_value|bsd_value|full_formula", "FRONTIER", None, "FRONTIER",
     "rank-0 EXACT formula = rationality (M8a, classical) + exact p-part at every p (Kato/SU most p; all p open): cut it in two"),
    (r"^Q4a_topology|^Q4a_compact|^Q4a_E0_open|^Q4a_sep_continuous_add|^Q4a_add_formula", "CLASSIC", "gemini_q4a_fire_v2.lean", "M",
     "Gemini intTop / compactSpace_intTop / IsOpen nonsingularReduction / chord formulas; continuity of + still ... in Gemini"),
    (r"^Q4a_add_point_formula", "CLASSIC", "gemini_q4a_fire_v2.lean", "S",
     "Q4aProof.line_passes_through_neg_add (chord through P, Q meets -(P+Q)); port 4 Point.* names"),
    (r"^Q4a_add_reduction_nonsingular", "CLASSIC", "gemini_q4a_fire_v2.lean", "S",
     "Q4aProof.nonsingular_of_line_on_cubic (Silverman VII.2.1, char-free)"),
    (r"^Q4a_E0_finite_index|^Q4a_compact", "CLASSIC", "gemini_q4a_fire_v2.lean", "M",
     "compactSpace_intTop (error-free but inherits sorryAx per parent #print axioms 18:2x) + IsOpen nonsingularReduction + continuity of translation (Gemini left ... ; ASK-1c)"),
    (r"^Q4a_add_coords_reduce", "CLASSIC", "gemini_q4a_fire_v2.lean", "S",
     "reduction commutes with addXYZ/dblXYZ coordinates: Q4aProof.add_map_of_reflect (map_addXYZ / map_dblXYZ, any ring hom; T41a)"),
    (r"^Q4a_reduction_of_sum_tangent", "CLASSIC", "gemini_q4a_fire_v2.lean", "M",
     "tangent case of VII.2.1: pi-rescale the addXYZ representative, then Q4aProof.nonsingular_of_line_on_cubic (axioms standard, T41a)"),
    (r"^Q4a_E0_add_closed", "CLASSIC", "gemini_q4a_fire_v2.lean", "S", "the two Q4a_add_* pieces as one generic lemma (T6 pattern)"),
    (r"^M8a_|^Q0_rank0", "CLASSIC", None, "L",
     "T_p modular symbol (SHORT, Gemini ASK-2 lines 2432-2447) + Eichler-Shimura period comparison (LONG): grep OpenAI for X0/parametrization first"),
    (r"^M8b1_", "CLASSIC", "PARALLEL_FIRES.md#R1", "L",
     "3 SHORT nodes (index^2 * Reg from Jared's Tower; Artin factorization; period twist) + LONG Heegner / Gross-Zagier"),
    (r"^M8b2_|^M8b_higher", "FRONTIER", "R2_twist_decoupling.lean", "FRONTIER",
     "M8b2_of_twisted_identity (proved) leaves ONE input: number-field higher Gross-Zagier for L''(E_K,1); target E34"),
    (r"^leading_ratio_rational", "FRONTIER", None, "FRONTIER",
     "Route Q rationality at every rank: classical at r=0 (Manin-Drinfeld) and r=1 (Gross-Zagier); open at r>=2 (rank-2/rank-3 campaigns)"),
    (r"^Q4a_component_group_finite|^Q4a_good_reduction_smooth", "CLASSIC", "topo_lane.lean", "M",
     "E(K_v)/E0(K_v) finite = open subgroup of a compact group: topo_lane.lean (DVR clean, TopCurve 15 errors left, graph/lane_fire.py)"),
    (r"^Q4a_K_equiv_reduces", "CLASSIC", "gemini_q4a_fire_v2.lean", "S",
     "K-equivalence of primitive q1,q2 reduces: primitivity (a unit coordinate) from n1/n2 nonsingular reductions"),
    (r"^Q4a_tangent_reflect", "CLASSIC", "gemini_q4a_fire_v2.lean", "M",
     "FALSE AS FRAMED in the tangent case (verified 12-21 on RS3a): re-frame the witness as pi^-k * addXYZ (primitive), then nonsingular_of_line_on_cubic"),
    (r"^Q2a_", "FRONTIER", None, "FRONTIER",
     "given M8b: p-adic <-> archimedean leading-term comparison (equivariant TNC) + Reg_p != 0; r<=1 Kato/SU/JSW"),
]


def classify(hole):
    for rx, cls, f, cost, closer in ROUTE:
        if re.search(rx, hole):
            return cls, f, cost, closer
    return "UNMAPPED", None, "?", "add a ROUTE row"


def table(shot=None):
    rows, _ = ss.load()
    if not rows:
        return None, []
    tgt = next((r for r in rows if r["shot"] == shot), None) if shot else rows[-1]
    holes = sorted(set(h.rstrip("'") for h in tgt["named"]))
    return tgt, [(h,) + classify(h) for h in holes]


def report(tgt, tab):
    print(f"ROUTE TABLE from {tgt['shot']} ({tgt['t']}): {tgt['errors']} errors, {len(tab)} distinct holes, "
          f"residual {'none' if not tgt['residual'] else tgt['residual']}")
    for h, cls, f, cost, closer in tab:
        print(f"  {cls:9s} {cost:8s} {h:42s} <- {f or '(no file yet)'}: {closer}")
    ready = sorted({f for _, _, f, _, _ in tab if f and f.endswith(".lean")})
    open_ = [h for h, cls, f, _, _ in tab if not f]
    front = [h for h, cls, *_ in tab if cls == "FRONTIER"]
    print(f"\nONE VOLLEY: bash fire.sh <spine>.lean {' '.join('graph/' + f for f in ready)}")
    print(f"no file yet: {', '.join(open_) or 'none'}")
    print(f"frontier holes: {len(front)} ({', '.join(front)}); every other hole has a classical route")


def selftest():
    ok = [classify("Q4a_add_point_formula")[1] == "gemini_q4a_fire_v2.lean",
          classify("M8b2_rank_ge_two_rationality")[0] == "FRONTIER",
          classify("M8b1_rank_one_gross_zagier")[0] == "CLASSIC",
          classify("Q2a_analytic_p_part")[0] == "FRONTIER",
          classify("M8a_period_ratio_rational")[0] == "CLASSIC",
          classify("zzz")[0] == "UNMAPPED"]
    print(f"selftest {sum(ok)}/{len(ok)}")
    return all(ok)


if __name__ == "__main__":
    sys.stdout.reconfigure(encoding="utf-8")
    if "--selftest" in sys.argv:
        sys.exit(0 if selftest() else 1)
    tgt, tab = table(os.environ.get("SHOT"))
    if tgt:
        report(tgt, tab)
