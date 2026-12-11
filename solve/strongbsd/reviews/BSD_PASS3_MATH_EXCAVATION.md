# BSD research archive — Third-pass mathematical excavation
**Scope:** the uploaded `BSD-session-f196e04a.zip`, not a fresh external literature review. Source and receipt inventory only; no new proof is asserted.

## How to interpret statuses
- **Inherited:** existing proof material included in the session, not a result discovered this session. The source comments credit Michael Stoll and Mathlib for much of the Mordell–Weil chain.
- **Elaborated inside draft:** proof term or part of a tactic block appears in a kernel-shot file. This is NOT a separately verified theorem when that file has open goals.
- **Definition axiom audit:** `#print axioms` on the *definition* lists no `sorryAx`; this is not a proof of the proposition.
- **Open:** a named `?hole`, an unsolved kernel goal, or an elaboration error. An absent error is not proof of completion if earlier errors masked downstream goals.

## Mathematical regions actually represented
### A. Inherited arithmetic geometry

| Mathematical object | Exact source | What is present |
|---|---|---|
| Elliptic group law and height | `Pre.lean:31–299` | Addition formulas, symmetric x-coordinate map, approximate parallelogram law, Northcott on naive heights. Inherited. |
| Algebraic numbers, units and class groups | `Pre.lean:310–1750` | Dedekind primes, valuations, S-integers, fractional ideals, class groups, nth-root groups and finite generalized Selmer groups. Inherited. |
| Explicit 2-descent | `Pre.lean:1978–3193` | Cubic f, its discriminant, étale factor algebra, μ₀ and μ maps, kernel of μ, local valuation parity, finite Selmer target. Inherited. |
| Mordell–Weil | `Pre.lean:3205–3294` | Finite index of doubling, height descent, finite generation for arbitrary elliptic curves over number fields. Inherited. |
| Congruent-number E5 mathematics | `Pre.lean:3299–4273` | 2-adic point iteration, infinite-order witness, E5 2-descent and chord identities; unfinished historical declarations coexist with completed lemmas. Inherited. |

### B. Analytic Euler-product development

| Mathematical object | Exact source | What is present |
|---|---|---|
| Meromorphic/analytic continuation | `S78.lean:11–13`, `FROZEN2_fullBSD_Q.lean:41–45` | Two routes: analytic continuation over Q in S78; a meromorphic continuation theorem in frozen track. Underlying imports differ. |
| p-adic residue cardinality, explicit quotient proof | `S78.lean:23–145` | Dense image of Q in local completion, denominator inversion mod p, quotient ker φ = p, residue-field equivalence and prime-power cardinality. |
| p-adic residue cardinality, compactness proof | `FROZEN2_fullBSD_Q.lean:76–96` | The p-adic integers are compact and have finite residue field; cardinality is a prime power. A DISTINCT proof track to the same target. |
| Local Euler coefficient constant term | `S78.lean:146–149`, `FROZEN2_fullBSD_Q.lean:94–96` | The inverse local power series has constant coefficient 1; used for multiplicativity and a_1=1. |
| Global first coefficient and far-right L-limit | `S78.lean:17–19,146–163` | Global a_1 ≠0; LSeries tends to a_1; nonvanishing somewhere conditional on convergence; analytic identity theorem then forces finite central order. |
| Point-count coefficient estimate | `FROZEN2_fullBSD_Q.lean:151–182` | Elementary |a_p| ≤ p+1 via finite-field point counts; its bridge is explicitly open in final fz source. |
| Prime-power recurrence and coefficient growth | `FROZEN2_fullBSD_Q.lean:143–200` | Recurrence for quadratic local factor, bound (k+1)p^k and then |a_n| ≤ n². Recurrence step open. |
| Dirichlet-series absolute convergence | `FROZEN2_fullBSD_Q.lean:97–210`, `S78.lean:520–521` | Absolute summability in sufficiently far right half-plane; summability/abscissa-related obligations remain. |
| Euler product and nonvanishing | `FROZEN2_fullBSD_Q.lean:207–237` | Twisted multiplicativity, product formula, local-factor nonzero and logarithm summability. Named open inputs persist. |
| Finite central meromorphic order | `FROZEN2_fullBSD_Q.lean:47–240` | Meromorphic identity theorem and nonzero L-series to rule out order ⊤. Depends on open analytic inputs. |

### C. Mordell–Weil ranks and heights

| Mathematical object | Exact source | What is present |
|---|---|---|
| Infinite-order points and analytic rank one | `S78.lean:169–194` | Proposed Heegner infinite-order point for analytic order 1; named open `heegner_infinite_order`. |
| Higher rank and Néron–Tate determinant | `S78.lean:195–343` | Nonzero Gram determinant yields independent rational points; relies on open `height_family`. |
| Canonical height from dyadic iterates | `S78.lean:216–306` | Tate telescoping / geometric Cauchy argument for ĥ(P), followed by exact parallelogram law. Bounded naive duplication/parallelogram inputs still open. |
| Polarization and pairing additivity | `S78.lean:307–330` | Parallelogram-law manipulation to obtain bilinearity and finite-sum pairing identity, nested in unfinished height argument. |
| Finite rational 2-torsion | `S78.lean:344–358` | Identify ker(2) as finite torsion submodule of finite ℤ-module. |
| Finite E/2E and 2-power cardinality | `S78.lean:361–406` | Finite quotient killed by 2, cardinal 2^d; E[2] similarly has 2^t elements. |
| Group cardinality/descent inequality | `S78.lean:407–456` | Prior banked lower bound B1 and attempted equality upper bound; `descent_exact_sequence` and structure-theorem step open. |
| Gram positive definiteness and regulator | `S78.lean:413–434` | Matrix symmetry attempted, positive-definiteness branch fails at `apply?`, so regulator nonzero not established. |
| Universal rank equality | `S78.lean:457–459`, `FROZEN2_fullBSD_Q.lean:241–250` | The two rank inequalities reduce to unresolved analytic/arithmetic bridge obligations. |

### D. Tate–Shafarevich and Selmer mathematics

| Mathematical object | Exact source | What is present |
|---|---|---|
| Sha through cohomology | `S78.lean:461–470` | Cocycle representation and finite-order class via corestriction are named open steps. |
| Finite generation and exponent of Sha | `S78.lean:471–485` | Finitely generated torsion group ⇒ uniform exponent through finite generating set; the finite generating set is open. |
| Bad prime support | `S78.lean:486–498` | Finite primes dividing n·numerator(discriminant); uses finite ideal factors. |
| Generalized Selmer target | `S78.lean:497–514` | Imports finite Dedekind S-unit Selmer group, attempts surjection to Sha[n], but uses `sha_n_trivial` unresolved; NOT an established elliptic Selmer–Sha exact sequence. |
| Alternate Sha finite track | `FROZEN2_fullBSD_Q.lean:251–264` | Uniform Sha exponent and finite n-torsion via Selmer group, both explicitly open. |

### E. Strong BSD coefficient and formal target

| Mathematical object | Exact source | What is present |
|---|---|---|
| Mordell–Weil axiom substitution | `FROZEN2_fullBSD_Q.lean:19–34` | Reconstructs bsdQuotient and StrongBSD with a proved Mordell–Weil instance; fz2 axiom audit lists only standard axioms for *definitions*. |
| Torsion subgroup finiteness | `FROZEN2_fullBSD_Q.lean:279–296` | Noetherian submodule plus finitely generated torsion ⇒ finite E(Q)_tors. |
| Trailing coefficient and Taylor coefficient | `S78.lean:515–519`, `FROZEN2_fullBSD_Q.lean:265–310` | S78 has `taylor_leading` named hole; frozen route uses meromorphic trailing coefficient limit and denominator clearing. |
| Regulator, period, Tamagawa terms | `FROZEN2_fullBSD_Q.lean:27–34,299–310` | Regulator nonzero, real period nonzero, leading product identity remain separately named open obligations. |
| Full strong-BSD theorem | `S78.lean:8–525`, `FROZEN2_fullBSD_Q.lean:39–313` | Same universal target (within respective namespaces); neither kernel log certifies final theorem. |

## Compile and axiom evidence
- `fz2.log`: `FullBSDQ.NumberField.StrongBSD` and `bsdQuotient` both print `[propext, Classical.choice, Quot.sound]`, while `FullBSDQ.fullBSD_Q` still prints `sorryAx`.
- `S78.kernel.out`: errors at S78 lines 408, 422, 426 and 435; final `fullBSD_Q` also prints `sorryAx`. This is an open draft, regardless of earlier accepted substeps.
- `fz67.log`: errors at FROZEN2 lines 47, 97, 166, 243, 247, 256 and 265, including named order/rank, Selmer and leading coefficient obligations; final replay is not clean.
- `Pre.lean`: source lines 1–3298 contain no literal sorry token in mathematical bodies. The E5 section afterward contains incomplete historical declarations. Imported source should be replayed and axiom-audited per endpoint.

## Appendix A — named mathematical declarations in selected sources
**Caution:** a declaration being present is not evidence that it is proved without `sorry`; the CSV contains a coarse token-level flag which requires theorem-by-theorem transitive dependency analysis.

### Pre.lean — 377 declaration records

**Height setup (1–300)**
- L16: `abbrev IsMulFG`
- L17: `abbrev IsAddFG`
- L19: `def Ideal.ramIdxU`
- L22: `instance numberFieldUnitsGroupFG`
- L31: `lemma addX_of_X_ne`
- L38: `lemma den_duplication_eq`
- L45: `lemma den_duplication_eq_zero_iff`
- L51: `lemma den_duplication_ne_zero_or_num_duplication_ne_zero`
- L69: `lemma addX_self_of_Y_ne`
- L95: `lemma xRep_add_self_of_Y_ne`
- L102: `lemma xRep_add_of_X_ne`
- L110: `lemma xRep_sub_of_X_ne`
- L126: `lemma finite_preimage_xRep`
- L134: `lemma finite_preimage_xRep0`
- L150: `lemma sym2x_eq`
- L157: `lemma sym2x_self_eq_addSubMap`
- L168: `lemma addSubMap_sym2x_some_some`
- L178: `lemma addSubMap_sym2x_some_self`
- L189: `lemma sym2x_add_self_zero`
- L205: `lemma sym2x_add_sub_eq_addSubMap_sym2x`
- L241: `def Point.mwHeight`
- L244: `lemma Point.mwHeight_eq_logHeight`
- L247: `lemma Point.mwHeight_eq_logHeight₁`
- L255: `lemma abs_logHeight_sym2x_sub_le`
- L270: `theorem approx_parallelogram_law`
- L288: `instance [Northcott`

**Units and Dedekind (300–800)**
- L315: `def MonoidHom.ofMapMulMulEqOne`
- L327: `lemma Subgroup.finite_comap_of_injective`
- L333: `instance Subgroup.instFinitePi`
- L345: `lemma IsUnit.exists_pow_eq_unit_iff`
- L359: `abbrev Units.modPow`
- L363: `def QuotientGroup.congrRangePowMonoidHom`
- L381: `lemma unit_eq_one_iff`
- L385: `lemma unit_mul_unit_mul_unit_eq_one_iff`
- L390: `lemma mk_eq_one_iff`
- L394: `lemma mk_eq_mk_iff`
- L401: `lemma pow_eq_one`
- L407: `def congr`
- L411: `def piEquiv`
- L439: `lemma Valuation.eq_one_of_mul_eq_one`
- L447: `lemma Valuation.map_eval_eq_of_one_lt`
- L465: `lemma Valuation.le_one_of_root_monic`
- L484: `lemma IsDedekindDomain.HeightOneSpectrum.finite_setOf_valuation_ne_one`
- L495: `lemma Set.unit_mono`
- L499: `lemma IsDedekindDomain.HeightOneSpectrum.le_count_iff_le`
- L506: `lemma IsDedekindDomain.HeightOneSpectrum.le_count_iff`
- L514: `lemma IsDedekindDomain.HeightOneSpectrum.valuationOfNeZero_eq_iff`
- L520: `lemma IsDedekindDomain.HeightOneSpectrum.dvd_toAdd_valuationOfNeZero`
- L530: `lemma IsDedekindDomain.HeightOneSpectrum.valuationOfNeZeroMod_mk`
- L537: `lemma IsDedekindDomain.HeightOneSpectrum.valuationOfNeZeroMod_mk_eq_one_iff`
- L547: `def IsDedekindDomain.HeightOneSpectrum.primesAbove`
- L552: `instance IsDedekindDomain.HeightOneSpectrum.instLiesOverUnder`
- L557: `lemma IsDedekindDomain.HeightOneSpectrum.mem_primesAbove_iff`
- L564: `lemma IsDedekindDomain.HeightOneSpectrum.primesAbove_finite`
- L576: `def IsDedekindDomain.selmerGroupAbove`
- L609: `lemma Monic.resultant_congr_right`
- L616: `lemma Monic.resultant_deriv`
- L621: `lemma resultant_X_sub_C_add_mul_derivative`
- L628: `lemma resultant_add_mul_derivative`
- L643: `lemma resultant_derivative_X_sub_C_mul`
- L660: `theorem discr_X_sub_C_mul`
- L676: `lemma exists_eq_C_mul_X_sub_C_of_natDegree_le_one`
- L689: `lemma eq_zero_of_monic_dvd_of_degree_lt`
- L715: `lemma mk_modByMonic`
- L718: `lemma exists_degree_lt_mk_eq`
- L723: `lemma mk_eq_mk_iff_of_degree_lt`
- L750: `abbrev Factors`
- L754: `lemma monic`
- L756: `lemma irreducible`
- L758: `lemma dvd`
- L761: `lemma separable`
- L765: `lemma mem_normalizedFactors_iff`
- L771: `lemma finite`
- L780: `lemma isCoprime`
- L788: `lemma isCoprime_span`
- L792: `lemma associated_prod`

**Ideals, arithmetic Selmer (800–1550)**
- L810: `lemma span_eq_iInf_span`
- L825: `instance instFactIrreducible`
- L827: `instance instFiniteDimensional`
- L830: `instance instNumberField`
- L835: `lemma minpoly_root_factor`
- L841: `lemma isSeparable_of_separable`
- L853: `def equivPiFactors`
- L862: `def projFactor`
- L867: `lemma projFactor_mk`
- L872: `def modPowEquivPiFactors`
- L880: `lemma modPowEquivPiFactors_unit`
- L902: `instance Rat.instIsPrincipalIdealRingRingOfIntegers`
- L906: `theorem isIntegralClosure_int_integralClosure`
- L917: `theorem NumberField.finite_classGroup_integralClosure`
- L926: `theorem NumberField.fg_units_integralClosure`
- L966: `lemma spanSingleton_eq_one_iff`
- L980: `lemma toPrincipalIdeal_eq_one_iff`
- L986: `lemma _root_.ClassGroup.mk_eq_one_iff_exists`
- L1006: `def unitOfPrime`
- L1013: `def toFinsupp`
- L1022: `def ofFinsupp`
- L1025: `lemma coe_ofFinsupp`
- L1031: `lemma count_ofFinsupp`
- L1036: `lemma count_injective`
- L1045: `theorem valuation_eq_exp_neg_count`
- L1069: `theorem toAdd_valuationOfNeZero`
- L1084: `def nDivisible`
- L1094: `lemma mem_nDivisible`
- L1099: `def nthRootFun`
- L1102: `lemma count_nthRootFun`
- L1108: `def nthRootHom`
- L1122: `lemma nthRootHom_pow`
- L1139: `def unitsNDivisible`
- L1143: `lemma mem_unitsNDivisible`
- L1149: `def unitsNDivisibleToNDivisible`
- L1158: `def nthRootClass`
- L1162: `lemma nthRootClass_apply`
- L1168: `lemma nthRootClass_eq_one_iff`
- L1214: `abbrev IsDedekindDomain.SInteger.denomIdeal`
- L1216: `lemma IsDedekindDomain.SInteger.mem_denomIdeal_iff`
- L1229: `theorem Ideal.map_eq_top_of_inv_subset`
- L1249: `lemma toSubring_le_valuationSubring`
- L1257: `instance isIntegrallyClosed`
- L1271: `lemma exists_mem_notMem`
- L1277: `lemma mem_integer_of_mem_inv`
- L1289: `lemma map_asIdeal_eq_top`
- L1294: `lemma denomIdeal_not_le`
- L1302: `lemma denomIdeal_ne_bot`
- L1309: `lemma map_denomIdeal_eq_top`
- L1324: `theorem map_comap_eq`
- L1340: `instance isNoetherianRing`
- L1347: `lemma comap_ne_bot`
- L1353: `instance dimensionLEOne`
- L1371: `instance isDedekindDomain`
- L1374: `lemma map_asIdeal_ne_top`
- L1382: `lemma comap_map_asIdeal`
- L1390: `lemma isMaximal_map_asIdeal`
- L1400: `lemma map_asIdeal_ne_bot`
- L1408: `def primeOfNotMem`
- L1419: `def primeBelow`
- L1428: `lemma primeBelow_notMem`
- L1435: `def heightOneSpectrumEquiv`
- L1443: `lemma comap_map_pow`
- L1461: `lemma intValuationDef_map`
- L1483: `lemma valuation_heightOneSpectrumEquiv`
- L1496: `instance [unnamed]`
- L1501: `lemma extendedHom_surjective`
- L1513: `instance finite_classGroup`
- L1517: `instance subsingleton_classGroup`
- L1537: `theorem Group.fg_of_module_finite_int`
- L1542: `theorem Subgroup.fg_of_commGroup_fg`
- L1548: `theorem Group.fg_of_fg_ker_of_fg_range`

**Elliptic descent (1550–2200)**
- L1572: `def sUnitValuation`
- L1578: `lemma sUnitValuation_apply`
- L1583: `theorem ker_sUnitValuation`
- L1598: `def unitsEquivEmptyUnit`
- L1606: `theorem fg_sUnit`
- L1633: `def sUnitToSelmer`
- L1643: `lemma coe_sUnitToSelmer`
- L1648: `def sUnitModPowToSelmer`
- L1657: `lemma range_sUnitModPowToSelmer`
- L1664: `lemma SInteger.valuationOfNeZero_heightOneSpectrumEquiv`
- L1673: `lemma mem_selmerGroup_iff_unitsNDivisible`
- L1684: `def selmerGroupFromUnits`
- L1692: `lemma selmerGroupFromUnits_surjective`
- L1700: `lemma ker_selmerGroupFromUnits_le`
- L1710: `def toSClassGroup`
- L1717: `lemma toSClassGroup_selmerGroupFromUnits`
- L1727: `lemma coe_unitEquivUnitsInteger_symm`
- L1735: `theorem ker_toSClassGroup`
- L1750: `theorem finite_selmerGroup`
- L1800: `lemma variableChange_negY`
- L1808: `lemma variableChange_negY_ne`
- L1820: `lemma variableChange_addX`
- L1826: `lemma variableChange_negAddY`
- L1834: `lemma variableChange_addY`
- L1841: `lemma variableChange_slope`
- L1870: `lemma variableChange_equation`
- L1885: `def mapVariableChangeFun`
- L1894: `lemma mapVariableChangeFun_some`
- L1900: `lemma some_eq_some`
- L1905: `lemma mapVariableChangeFun_injective`
- L1921: `def equivOfEq`
- L1931: `def mapVariableChange`
- L1949: `def equivVariableChange`
- L1983: `lemma sq_add_add_eq_mul_mul_of_mul_mul_eq_zero`
- L1988: `lemma sq_add_mul_eq_mul_mul_of_mul_eq_zero`
- L2002: `abbrev f`
- L2004: `lemma natDegree_f`
- L2008: `lemma monic_f`
- L2012: `lemma f_ne_zero`
- L2014: `lemma degree_f`
- L2018: `lemma discr_f`
- L2025: `lemma Δ_eq_discr_f`
- L2028: `lemma discr_f_ne_zero`
- L2032: `lemma two_ne_zero`
- L2035: `lemma derivative_f`
- L2040: `lemma aeval_f_mul_add_aeval_derivative_f_mul_eq_discr`
- L2054: `lemma separable_f`
- L2062: `lemma squarefree_f`
- L2065: `lemma eval_f`
- L2067: `lemma map_eval_f`
- L2073: `lemma equation_iff_eval_f_eq_sq`
- L2079: `lemma negY_of_isCharNeTwoNF`
- L2084: `lemma slope_self_of_isCharNeTwoNF`
- L2091: `lemma ne_zero_of_eval_f_ne_zero`
- L2096: `abbrev fCofactor`
- L2099: `lemma natDegree_fCofactor`
- L2103: `lemma monic_fCofactor`
- L2107: `lemma eval_fCofactor_self`
- L2112: `lemma fCofactor_mul_eq`
- L2117: `lemma C_sub_X_mul_eq_C_sub_fCofactor`
- L2122: `lemma f_eq_mul_of_eval_eq_zero`
- L2126: `lemma discr_fCofactor`
- L2135: `lemma discr_f_eq_discr_fCofactor_mul_sq`
- L2142: `lemma f_dvd_of_fCofactor_dvd`
- L2153: `lemma mk_sq_ne_mk_C_sub_X`
- L2164: `lemma fCofactor_eq_of_f_eq`
- L2175: `lemma deriv_f_ne_zero`
- L2183: `abbrev A`
- L2186: `lemma exists_mk_eq`
- L2193: `lemma exists_X_sub_C_mul_eq`

**Cubic/field (2200–2800)**
- L2205: `abbrev A'`
- L2207: `lemma exists_mk_eq'`
- L2215: `def equivProdA'`
- L2228: `lemma equivProdA'_apply`
- L2233: `lemma isUnit_mk_iff`
- L2247: `lemma isUnit_mk_sub_X_of_eval_f_ne_zero`
- L2261: `lemma y_eq_zero_of_eval_f_eq_zero`
- L2267: `lemma isUnit_mk_sub_X_add_fCofactor_of_eval_f_eq_zero`
- L2281: `abbrev M`
- L2283: `lemma M.sq_eq_one`
- L2285: `lemma M.mul_self`
- L2295: `def μX`
- L2309: `def μ₀`
- L2320: `lemma Point.exists_eq_f_sub_sq_of_add_add_eq_zero`
- L2339: `lemma xQ_ne_xP_of_eval_f_eq_zero`
- L2351: `lemma f_eq_prod_of_eval_f_eq_zero`
- L2369: `lemma exists_pol_of_eq_two_smul`
- L2389: `lemma μ₀_mul_eq_one`
- L2399: `lemma μX_mul_mul_eq_one_of_eval_f_eq_zero_of_eval_f_eq_zero`
- L2416: `lemma μX_mul_mul_eq_one_of_eval_f_eq_zero_of_ne_of_ne`
- L2439: `lemma μX_mul_mul_eq_one_of_eval_f_eq_zero`
- L2449: `lemma μX_mul_mul_eq_one`
- L2470: `lemma μ₀_mul_mul_eq_one_of_add_add_eq_zero`
- L2485: `def μ`
- L2491: `lemma μ_apply`
- L2494: `lemma μ₀_two_nsmul`
- L2498: `lemma exists_eq_two_smul_of_identities`
- L2520: `lemma exists_eq_two_smul_iff`
- L2534: `lemma exists_eq_two_smul_iff'`
- L2554: `lemma eq_two_smul_of_μ_eq_one_of_ne`
- L2574: `lemma eq_two_smul_of_μ_eq_one_of_eq`
- L2595: `lemma eq_two_smul_of_μ_eq_one`
- L2604: `lemma ker_μ_eq`
- L2618: `lemma finite_index_range_nsmulAddMonoidHom_two_iff`
- L2635: `lemma Valuation.map_cubic_deriv_le_one`
- L2642: `lemma Valuation.map_cubic_deriv_eq_one`
- L2655: `lemma Valuation.map_cofactor_eq_one`
- L2670: `lemma Valuation.map_sub_eq_one_or_eq_map_sq`
- L2682: `lemma cubic_coeff_le_one`
- L2690: `lemma Valuation.map_cubic_of_one_lt`
- L2699: `lemma Valuation.le_one_of_root_cubic`
- L2707: `lemma Valuation.map_sub_add_cofactor_eq_one`
- L2738: `lemma Valuation.map_sub_eq_map_div_sq`
- L2753: `structure IsIntegralAt`
- L2761: `lemma isIntegralAt_of_isCharNeTwoNF`
- L2776: `def badPrimes`
- L2782: `lemma finite_badPrimes`
- L2795: `lemma valuation_a₂_le_one_of_notMem_badPrimes`
- L2799: `lemma valuation_a₄_le_one_of_notMem_badPrimes`

**Selmer and Mordell–Weil (2800–3299)**
- L2803: `lemma valuation_a₆_le_one_of_notMem_badPrimes`
- L2807: `lemma isIntegralAt_of_notMem_badPrimes`
- L2813: `lemma valuation_Δ_eq_one_of_notMem_badPrimes`
- L2817: `lemma valuation_two_eq_one_of_notMem_badPrimes`
- L2822: `lemma valuation_discr_eq_one_of_notMem_badPrimes`
- L2836: `lemma eq_one_of_le_one_of_exp_neg_one_le_sq`
- L2851: `lemma valuation_deriv_eval_eq_one`
- L2875: `abbrev ringOfIntegersFactor`
- L2879: `instance isDedekindDomain_ringOfIntegersFactor`
- L2885: `instance isFractionRing_ringOfIntegersFactor`
- L2891: `instance instIsTorsionFreeRingOfIntegersFactor`
- L2900: `lemma valuation_algebraMap_eq`
- L2907: `lemma valuation_algebraMap_le_one`
- L2915: `lemma under_notMem_of_notMem_primesAbove`
- L2921: `lemma root_cubic_eq_zero`
- L2928: `lemma deriv_root_mul_eq_discr_f`
- L2941: `lemma mk_fCofactor_eq`
- L2959: `lemma valuation_root_le_one`
- L2967: `lemma valuation_algebraMap_eq_one`
- L2974: `lemma valuation_deriv_root_eq_one`
- L2984: `lemma valuation_projFactor_torsion_eq_one`
- L3017: `lemma even_valuationOfNeZero_sub_root_of_one_lt`
- L3033: `lemma even_valuationOfNeZero_sub_root_of_le_one`
- L3051: `lemma even_valuationOfNeZero_sub_root`
- L3066: `lemma projFactor_mk_C_sub_X`
- L3073: `lemma projFactor_mk_C_sub_X_add_fCofactor`
- L3084: `def selmerGroupFactor`
- L3089: `def selmerGroupPi`
- L3094: `def selmerGroupA`
- L3098: `lemma mem_selmerGroupA_iff`
- L3105: `lemma mem_selmerGroupFactor_unit_iff`
- L3117: `lemma mem_selmerGroupFactor_of_eval_f_ne_zero`
- L3131: `lemma mem_selmerGroupFactor_of_eval_f_eq_zero`
- L3156: `lemma μX_component_mem_selmerGroupFactor`
- L3167: `theorem range_μ_le_selmerGroupA`
- L3186: `theorem finite_selmerGroupFactor`
- L3193: `theorem finite_selmerGroupA`
- L3205: `theorem finite_index_range_nsmulAddMonoidHom_two`
- L3240: `theorem fg_point`
- L3252: `theorem fg_point_of_variableChange`
- L3273: `theorem fg_point_of_numberField`
- L3294: `theorem mordell_weil_Q`

**E5 bank (3299–4274)**
- L3301: `instance [unnamed]`
- L3303: `theorem v2_four'`
- L3307: `theorem dbl_v2'`
- L3336: `def E`
- L3338: `instance [unnamed]`
- L3342: `instance [unnamed]`
- L3344: `theorem eqn`
- L3349: `theorem v2_five`
- L3353: `theorem slope_E`
- L3359: `theorem addX_E`
- L3366: `theorem dbl_step`
- L3385: `theorem P_ns`
- L3391: `def P`
- L3393: `theorem v2_base`
- L3405: `theorem chain`
- L3422: `theorem not_torsion`
- L3443: `theorem rank_pos`
- L3458: `theorem weakBSD_of_order_eq_rank'`
- L3469: `theorem E5_rank_le_one` — contains `sorry`
- L3473: `theorem E5_rank_one'`
- L3477: `theorem E5_analytic_order_one'` — contains `sorry`
- L3483: `theorem E5_weakBSD'`
- L3492: `theorem two_pow_finrank_mul_card_le` — contains `sorry`
- L3498: `theorem E5_two_torsion_card`
- L3532: `theorem E5_descent_bound` — contains `sorry`
- L3536: `theorem E5_rank_le_one_of_parts`
- L3548: `theorem E5_rank_one''`
- L3551: `theorem E5_weakBSD''`
- L3561: `theorem halve_core`
- L3603: `theorem halve`
- L3624: `theorem chord_vieta`
- L3673: `theorem chord_delta`
- L3693: `theorem card_quot_two_le_of_descent`
- L3715: `theorem E5_descent_map` — contains `sorry`
- L3720: `theorem E5_descent_bound'`
- L3732: `theorem double_squares`
- L3775: `theorem E5_descent_core` — contains `sorry`
- L3779: `theorem E5_descent_bound_close`
- L3794: `theorem card_quot_two_eq_card_ker`
- L3808: `theorem two_pow_mul_card_le_of_equiv`
- L3904: `theorem two_pow_finrank_mul_card_le`
- L3947: `theorem E5_rank_le_one_close`
- L3958: `theorem E5_weakBSD_close`
- L3970: `abbrev Q2`
- L3972: `def sq`
- L3975: `def δfun`
- L3981: `theorem δ_chord_classes` — contains `sorry`
- L3987: `theorem δ_add` — contains `sorry`
- L4001: `def δ`
- L4007: `theorem δ_ker` — contains `sorry`
- L4010: `def f`
- L4015: `theorem δ_image` — contains `sorry`
- L4020: `theorem E5_descent_core_built`
- L4029: `theorem sq_mul`
- L4035: `theorem sq_pow_two`
- L4043: `theorem sq_self_add`
- L4047: `theorem sq_chord`
- L4071: `theorem δ_chord_classes'` — contains `sorry`
- L4093: `theorem five_not_square` — contains `sorry`
- L4111: `theorem δ_self`
- L4117: `theorem δ_double`
- L4135: `theorem δ_neg_pair`
- L4152: `theorem δ_add_affine`
- L4184: `theorem δ_origin_classes`
- L4201: `theorem δ_five_classes`
- L4217: `theorem congruent_delta_chord`
- L4237: `theorem E5_weakBSD_final`
- L4256: `theorem weakBSD_rank_one_of_descent`

### MW_port.lean — 26 declaration records

- L90: `lemma den_duplication_eq`
- L96: `lemma den_duplication_eq_zero_iff`
- L103: `lemma den_duplication_ne_zero_or_num_duplication_ne_zero`
- L124: `lemma addX_self_of_Y_ne`
- L141: `lemma addX_of_X_ne`
- L150: `lemma Point.xRep_add_self_of_Y_ne`
- L157: `lemma Point.xRep_add_self_of_Y_eq`
- L162: `lemma Point.xRep_add_of_X_ne`
- L170: `lemma Point.xRep_sub_of_X_ne`
- L182: `lemma finite_preimage_xRep`
- L190: `lemma finite_preimage_xRep0`
- L203: `lemma Point.sym2x_eq`
- L212: `lemma Point.sym2x_P_P_eq_addSubMap`
- L228: `lemma Point.sym2x_P_add_P_zero`
- L255: `lemma Point.sym2x_add_sub_eq_addSubMap_sym2x`
- L298: `def Point.naiveHeight`
- L301: `lemma Point.naiveHeight_eq_logHeight`
- L304: `lemma Point.naiveHeight_eq_logHeight₁`
- L312: `lemma abs_logHeight_sym2x_sub_le`
- L327: `theorem approx_parallelogram_law`
- L354: `instance [Northcott`
- L367: `lemma finite_naiveHeight_le`
- L374: `theorem finite_torsion`
- L395: `theorem fg_point`
- L414: `theorem fg_point_of_variableChange`
- L440: `theorem fg_point_of_numberField`

### S13.lean — 2 declaration records

- L3: `theorem weakBSD_rank_of_descent'`
- L29: `theorem fullBSD_Q`

### S78.lean — 1 declaration records

- L8: `theorem fullBSD_Q`

### FROZEN2_fullBSD_Q.lean — 4 declaration records

- L19: `instance mordellWeilProved`
- L27: `def bsdQuotient`
- L32: `def StrongBSD`
- L39: `theorem fullBSD_Q`

## Appendix B — named obligations across the evolving S-series
An obligation listed in an earlier shot may have been eliminated, renamed, masked by other errors, or replaced; this is a historical record, not a list of simultaneous unresolved goals.

| Placeholder | Occurrences in archived S sources | Earliest | Latest |
|---|---:|---|---|
| `sha` | 77 | S1.lean:12 | S78.lean:460 |
| `coeff` | 77 | S1.lean:12 | S78.lean:460 |
| `summable3` | 53 | S28.lean:22 | S78.lean:521 |
| `abscissa` | 51 | S15.lean:35 | S78.lean:16 |
| `lt_top` | 50 | S31.lean:19 | S78.lean:521 |
| `taylor_leading` | 50 | S32.lean:82 | S78.lean:517 |
| `bsd_formula` | 50 | S32.lean:84 | S78.lean:519 |
| `selmer_vs_order` | 44 | S23.lean:55 | S63.lean:216 |
| `heegner_infinite_order` | 34 | S48.lean:69 | S78.lean:176 |
| `exponent` | 30 | S16.lean:61 | S45.lean:83 |
| `selmer_bound` | 30 | S16.lean:63 | S45.lean:85 |
| `points` | 28 | S20.lean:66 | S47.lean:63 |
| `kummer_lower` | 22 | S23.lean:55 | S44.lean:68 |
| `h1_torsion` | 21 | S46.lean:85 | S63.lean:228 |
| `sha_finitely_generated` | 21 | S46.lean:86 | S63.lean:229 |
| `bad_primes` | 19 | S47.lean:102 | S62.lean:239 |
| `bad_primes_finite` | 19 | S47.lean:103 | S62.lean:240 |
| `coboundary_onto` | 19 | S47.lean:107 | S62.lean:245 |
| `regulator_ne_zero` | 19 | S49.lean:79 | S64.lean:194 |
| `basis_from_regulator` | 18 | S49.lean:80 | S63.lean:195 |
| `sha_n_trivial` | 16 | S63.lean:264 | S78.lean:506 |
| `class_has_cocycle` | 15 | S64.lean:254 | S78.lean:466 |
| `cor_res_index` | 15 | S64.lean:256 | S78.lean:468 |
| `selmer_generating_set` | 15 | S64.lean:264 | S78.lean:473 |
| `desc` | 13 | S8.lean:4286 | S20.lean:75 |
| `pos` | 12 | S8.lean:4286 | S19.lean:62 |
| `T2` | 12 | S8.lean:4286 | S19.lean:62 |
| `card` | 12 | S8.lean:4286 | S19.lean:62 |
| `tors` | 12 | S8.lean:4286 | S19.lean:62 |
| `descent_exact_sequence` | 12 | S67.lean:239 | S78.lean:408 |
| `height_family` | 10 | S69.lean:199 | S78.lean:198 |
| `residue_surjective` | 9 | S44.lean:25 | S52.lean:23 |
| `selmer_corank_le_order` | 8 | S70.lean:289 | S77.lean:345 |
| `selmer_equals_mordell_weil` | 8 | S70.lean:291 | S77.lean:347 |
| `H₁` | 7 | S6.lean:2432 | S12.lean:2432 |
| `H₂` | 7 | S6.lean:2432 | S12.lean:2432 |
| `coeff_growth` | 7 | S24.lean:18 | S30.lean:19 |
| `two_torsion_finite` | 7 | S45.lean:69 | S51.lean:95 |
| `selmer_is_F2_space` | 7 | S67.lean:236 | S73.lean:288 |
| `p_maps_to_zero` | 6 | S45.lean:26 | S50.lean:26 |
| `kummer_into_selmer` | 5 | S64.lean:230 | S68.lean:231 |
| `ord` | 4 | S8.lean:4286 | S11.lean:4285 |
| `rational_p_integral` | 4 | S53.lean:35 | S55.lean:33 |
| `pairing_additive_step` | 4 | S72.lean:231 | S75.lean:228 |
| `rank` | 3 | S1.lean:12 | S7.lean:3306 |
| `close_mod_p` | 3 | S53.lean:41 | S54B.lean:45 |
| `r_le_rank` | 3 | S64.lean:198 | S66.lean:194 |
| `selmer_rank_bound` | 3 | S64.lean:231 | S66.lean:229 |
| `euler_system_bound` | 3 | S67.lean:240 | S69.lean:285 |
| `pairing_linear_right` | 3 | S69.lean:216 | S71.lean:212 |
| `two_torsion_full` | 2 | S20.lean:73 | S21.lean:73 |
| `rank_upper` | 2 | S21.lean:87 | S22.lean:49 |
| `analytic_rank_le_algebraic` | 2 | S67.lean:200 | S68.lean:197 |
| `quot_two_finite` | 2 | S69.lean:259 | S70.lean:258 |
| `parallelogram_law` | 2 | S76.lean:239 | S77.lean:240 |
| `nz` | 1 | S13.lean:35 | S13.lean:35 |
| `locmult` | 1 | S18.lean:40 | S18.lean:40 |
| `mw_structure` | 1 | S21.lean:83 | S21.lean:83 |
| `torsion_two` | 1 | S21.lean:85 | S21.lean:85 |
| `resfield_primepow` | 1 | S37c.lean:27 | S37c.lean:27 |
| `resfield_finite` | 1 | S42.lean:22 | S42.lean:22 |
| `completion_residue_iso` | 1 | S43.lean:24 | S43.lean:24 |
| `residue_kernel` | 1 | S44.lean:26 | S44.lean:26 |
| `selmer_surjects` | 1 | S46.lean:100 | S46.lean:100 |
| `higher_rank_points` | 1 | S48.lean:80 | S48.lean:80 |
| `valuation_lt_one_in_maximal` | 1 | S51.lean:28 | S51.lean:28 |
| `nd_close` | 1 | S55.lean:52 | S55.lean:52 |
| `two_torsion_is_F2_space` | 1 | S67.lean:237 | S67.lean:237 |
| `height_even` | 1 | S76.lean:241 | S76.lean:241 |
| `naive_parallelogram_bounded` | 1 | S78.lean:246 | S78.lean:246 |
| `naive_duplication_bounded` | 1 | S78.lean:255 | S78.lean:255 |
| `order_at_least_rank` | 1 | S78.lean:436 | S78.lean:436 |

## Appendix C — current frozen-track obligations
- L42: `?order_eq_rank` — `refine ⟨L, hL, ?order_eq_rank, ?sha_finite, ?leading_coeff⟩`
- L42: `?sha_finite` — `refine ⟨L, hL, ?order_eq_rank, ?sha_finite, ?leading_coeff⟩`
- L42: `?leading_coeff` — `refine ⟨L, hL, ?order_eq_rank, ?sha_finite, ?leading_coeff⟩`
- L169: `?ap_equals_p_plus_one_minus_point_count` — `?ap_equals_p_plus_one_minus_point_count`
- L182: `?three_term_recurrence_step` — `· exact ?three_term_recurrence_step`
- L215: `?twisted_multiplicative` — `have hg : g.IsMultiplicative := ?twisted_multiplicative`
- L220: `?local_factor_ne_zero` — `have hfac : ∀ p : Nat.Primes, (∑' e : ℕ, g ((p : ℕ) ^ e)) ≠ 0 := ?local_factor_ne_zero`
- L222: `?log_factor_summable` — `?log_factor_summable`
- L245: `?order_le_rank_euler_system` — `have hsel : (n : ℤ) ≤ (Module.finrank ℤ E.Point : ℤ) := ?order_le_rank_euler_system`
- L249: `?rank_le_order_regulator` — `have hreg : (Module.finrank ℤ E.Point : ℤ) ≤ n := ?rank_le_order_regulator`
- L259: `?sha_uniform_exponent` — `∀ c ∈ (E : WeierstrassCurve ℚ).tateShafarevich, N • c = 0 := ?sha_uniform_exponent`
- L262: `?selmer_N_finite` — `?selmer_N_finite`
- L300: `?regulator_nonzero` — `have hreg : Affine.Point.regulator E ≠ 0 := ?regulator_nonzero`
- L301: `?period_nonzero` — `have hper : E.period ≠ 0 := ?period_nonzero`
- L307: `?den_ne` — `refine (eq_div_iff ?den_ne).mpr ?bsd_leading_identity`
- L307: `?bsd_leading_identity` — `refine (eq_div_iff ?den_ne).mpr ?bsd_leading_identity`

## Appendix D — archived fz kernel log evolution
| Log | Error entries | Named cases reported (excerpt) |
|---|---:|---|
| `fz2.log` | 0 |  |
| `fz3.log` | 0 |  |
| `fz4.log` | 0 |  |
| `fz5.log` | 1 | `order_eq_rank` |
| `fz6.log` | 2 | `order_eq_rank` |
| `fz7.log` | 1 | `order_eq_rank` |
| `fz8.log` | 2 | `order_eq_rank`, `sha_finite` |
| `fz9.log` | 3 | `order_eq_rank`, `sha_finite` |
| `fz10.log` | 3 | `order_eq_rank`, `sha_finite` |
| `fz11.log` | 4 | `order_eq_rank`, `sha_finite` |
| `fz12.log` | 4 | `order_eq_rank`, `sha_finite` |
| `fz13.log` | 4 | `order_eq_rank`, `sha_finite` |
| `fz14.log` | 5 | `order_eq_rank`, `sha_finite` |
| `fz15.log` | 5 | `order_eq_rank` |
| `fz16.log` | 5 | `order_eq_rank` |
| `fz17.log` | 5 | `order_eq_rank` |
| `fz18.log` | 4 | `order_eq_rank` |
| `fz19.log` | 6 | `order_eq_rank` |
| `fz20.log` | 12 | `order_eq_rank` |
| `fz21.log` | 8 | `one`, `order_eq_rank` |
| `fz22.log` | 7 | `order_eq_rank` |
| `fz23.log` | 8 | `prime_pow_mul`, `order_eq_rank` |
| `fz24.log` | 7 | `prime_pow_mul`, `order_eq_rank` |
| `fz25.log` | 10 | `prime_pow_mul`, `local_factor_mult3`, `order_eq_rank` |
| `fz26.log` | 10 | `prime_pow_mul`, `local_factor_mult3`, `order_eq_rank` |
| `fz27.log` | 10 | `prime_pow_mul`, `local_factor_mult3`, `order_eq_rank`, `selmer_N_finite` |
| `fz28.log` | 12 | `local_series_const_one`, `residue_card_prime_pow`, `prime_pow_mul`, `local_factor_mult3`, `order_eq_rank`, `selmer_N_finite` |
| `fz29.log` | 10 | `prime_pow_mul`, `local_factor_mult3`, `order_eq_rank`, `selmer_N_finite` |
| `fz30.log` | 9 | `local_factor_mult3`, `id_cpow_mult`, `order_eq_rank`, `selmer_N_finite` |
| `fz31.log` | 9 | `prime_pow_mul`, `twisted_multiplicative`, `order_eq_rank`, `selmer_N_finite` |
| `fz32.log` | 9 | `prime_pow_mul`, `twisted_multiplicative`, `order_eq_rank`, `selmer_N_finite` |
| `fz33.log` | 8 | `twisted_multiplicative`, `order_eq_rank`, `selmer_N_finite` |
| `fz34.log` | 8 | `twisted_multiplicative`, `order_eq_rank`, `selmer_N_finite` |
| `fz35.log` | 8 | `twisted_multiplicative`, `order_eq_rank`, `selmer_N_finite` |
| `fz36.log` | 7 | `e'_4`, `twisted_multiplicative`, `order_eq_rank`, `selmer_N_finite` |
| `fz37.log` | 7 | `e'_4`, `twisted_multiplicative`, `order_eq_rank`, `selmer_N_finite` |
| `fz38.log` | 6 | `e'_4`, `twisted_multiplicative`, `order_eq_rank`, `selmer_N_finite` |
| `fz39.log` | 6 | `e'_4`, `twisted_multiplicative`, `order_eq_rank`, `selmer_N_finite` |
| `fz40.log` | 7 | `hq.refine_1`, `e'_4`, `twisted_multiplicative`, `order_eq_rank`, `selmer_N_finite` |
| `fz41.log` | 8 | `hq.refine_1`, `e'_4`, `twisted_multiplicative`, `order_eq_rank`, `selmer_N_finite` |
| `fz42.log` | 9 | `hq.refine_1`, `e'_4`, `log_factor_summable`, `local_factor_ne_zero`, `twisted_multiplicative`, `order_eq_rank`, `selmer_N_finite` |
| `fz43.log` | 9 | `hq.refine_1`, `e'_4`, `log_factor_summable`, `local_factor_ne_zero`, `twisted_multiplicative`, `order_eq_rank`, `selmer_N_finite`, `bsd_leading_identity`… |
| `fz44.log` | 9 | `hq.refine_1`, `e'_4`, `log_factor_summable`, `local_factor_ne_zero`, `twisted_multiplicative`, `order_eq_rank`, `selmer_N_finite`, `bsd_leading_identity`… |
| `fz45.log` | 8 | `hq.refine_1`, `e'_4`, `log_factor_summable`, `local_factor_ne_zero`, `twisted_multiplicative`, `order_eq_rank`, `selmer_N_finite`, `bsd_leading_identity`… |
| `fz46.log` | 8 | `e'_4`, `log_factor_summable`, `local_factor_ne_zero`, `twisted_multiplicative`, `order_eq_rank`, `selmer_N_finite`, `bsd_leading_identity`, `period_nonzero`… |
| `fz47.log` | 8 | `adic_integers_homeo_padic.refine_2`, `e'_4`, `log_factor_summable`, `local_factor_ne_zero`, `twisted_multiplicative`, `order_eq_rank`, `selmer_N_finite`, `bsd_leading_identity`… |
| `fz48.log` | 8 | `adic_integers_homeo_padic`, `e'_4`, `log_factor_summable`, `local_factor_ne_zero`, `twisted_multiplicative`, `order_eq_rank`, `selmer_N_finite`, `bsd_leading_identity`… |
| `fz49.log` | 8 | `adic_integers_homeo_padic`, `e'_4`, `log_factor_summable`, `local_factor_ne_zero`, `twisted_multiplicative`, `order_eq_rank`, `selmer_N_finite`, `bsd_leading_identity`… |
| `fz50.log` | 8 | `pp_bound`, `e'_4`, `log_factor_summable`, `local_factor_ne_zero`, `twisted_multiplicative`, `order_eq_rank`, `selmer_N_finite`, `bsd_leading_identity`… |
| `fz51.log` | 8 | `pp_bound`, `e'_4`, `log_factor_summable`, `local_factor_ne_zero`, `twisted_multiplicative`, `order_eq_rank`, `selmer_N_finite`, `bsd_leading_identity`… |
| `fz52.log` | 7 | `pp_bound`, `e'_4`, `log_factor_summable`, `local_factor_ne_zero`, `twisted_multiplicative`, `order_eq_rank`, `selmer_N_finite`, `bsd_leading_identity`… |
| `fz53.log` | 11 | `pp_bound`, `e'_4`, `log_factor_summable`, `local_factor_ne_zero`, `twisted_multiplicative`, `order_eq_rank`, `selmer_N_finite`, `bsd_leading_identity`… |
| `fz54.log` | 8 | `pp_bound`, `e'_4`, `log_factor_summable`, `local_factor_ne_zero`, `twisted_multiplicative`, `order_eq_rank`, `selmer_N_finite`, `bsd_leading_identity`… |
| `fz55.log` | 7 | `pp_bound`, `e'_4`, `log_factor_summable`, `local_factor_ne_zero`, `twisted_multiplicative`, `order_eq_rank`, `selmer_N_finite`, `bsd_leading_identity`… |
| `fz56.log` | 8 | `e'_4`, `log_factor_summable`, `local_factor_ne_zero`, `twisted_multiplicative`, `order_eq_rank`, `selmer_N_finite`, `bsd_leading_identity`, `period_nonzero`… |
| `fz57.log` | 10 | `h.zero`, `local_factor_mult2`, `e'_4`, `log_factor_summable`, `local_factor_ne_zero`, `twisted_multiplicative`, `order_eq_rank`, `selmer_N_finite`… |
| `fz58.log` | 10 | `h.zero`, `succ`, `local_factor_mult2`, `e'_4`, `log_factor_summable`, `local_factor_ne_zero`, `twisted_multiplicative`, `order_eq_rank`… |
| `fz59.log` | 10 | `h.zero`, `succ`, `local_factor_mult2`, `e'_4`, `log_factor_summable`, `local_factor_ne_zero`, `twisted_multiplicative`, `order_eq_rank`… |
| `fz60.log` | 9 | `h.zero`, `local_factor_mult2`, `e'_4`, `log_factor_summable`, `local_factor_ne_zero`, `twisted_multiplicative`, `order_eq_rank`, `selmer_N_finite`… |
| `fz61.log` | 8 | `h.zero`, `local_factor_mult2`, `e'_4`, `log_factor_summable`, `local_factor_ne_zero`, `twisted_multiplicative`, `order_eq_rank`, `selmer_N_finite`… |
| `fz62.log` | 7 | `h.zero`, `e'_4`, `log_factor_summable`, `local_factor_ne_zero`, `twisted_multiplicative`, `order_eq_rank`, `selmer_N_finite`, `bsd_leading_identity`… |
| `fz63.log` | 8 | `h.zero`, `e'_4`, `log_factor_summable`, `local_factor_ne_zero`, `twisted_multiplicative`, `order_le_rank_euler_system`, `rank_le_order_regulator`, `selmer_N_finite`… |
| `fz64.log` | 8 | `ap_hasse_trivial`, `e'_4`, `log_factor_summable`, `local_factor_ne_zero`, `twisted_multiplicative`, `order_le_rank_euler_system`, `rank_le_order_regulator`, `selmer_N_finite`… |
| `fz65.log` | 9 | `ap_equals_p_plus_one_minus_point_count`, `e'_4`, `log_factor_summable`, `local_factor_ne_zero`, `twisted_multiplicative`, `order_le_rank_euler_system`, `rank_le_order_regulator`, `selmer_N_finite`… |
| `fz66.log` | 9 | `ap_equals_p_plus_one_minus_point_count`, `h.succ.zero.calc.step`, `e'_4`, `log_factor_summable`, `local_factor_ne_zero`, `twisted_multiplicative`, `order_le_rank_euler_system`, `rank_le_order_regulator`… |
| `fz67.log` | 7 | `ap_equals_p_plus_one_minus_point_count`, `e'_4`, `log_factor_summable`, `local_factor_ne_zero`, `twisted_multiplicative`, `order_le_rank_euler_system`, `rank_le_order_regulator`, `selmer_N_finite`… |

## Appendix E — source fingerprint
- `Pre.lean` SHA-256 `877bb6657de2d1b78580fdd9791cf82ac6a2cdc026d10c1c26334e4c5802febb`
- `S78.lean` SHA-256 `1128ff0e493bfc32116f11c6226dbfeb2b82cf3759be43f84b43115072f2bf70`
- `FROZEN2_fullBSD_Q.lean` SHA-256 `e24c23feed62544238d0fe96f72b8ae630024c17555ad58ed7d72889d60949f0`

## Completeness boundary
This systematically inventories named declarations and placeholders in the archived source snapshots, including current tracks and historical S-series. It does not claim that every term generated during the session survives as an independent file: earlier `fz` versions are represented primarily by compiler logs and portions of the raw transcript. There is no fresh Lean rebuild or semantic equivalence proof of the new frozen definitions in this report.