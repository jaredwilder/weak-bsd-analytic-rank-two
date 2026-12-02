import K5000Grid128
import LinearTailMonotone
import ActualEulerTail
import K5000TailNodes_00
import K5000TailNodes_01
import K5000TailNodes_02
import K5000TailNodes_03
import K5000TailNodes_04
import K5000TailNodes_05
import K5000TailNodes_06
import K5000TailNodes_07
import K5000TailNodes_08
import K5000TailNodes_09
import K5000TailNodes_10
import K5000TailNodes_11
import K5000TailNodes_12
import K5000TailNodes_13
import K5000TailNodes_14
import K5000TailNodes_15
/-!
ACTUAL E2605 true heat Fourier tail with only K5000 terms. All
128 independently kernel-audited exact exponential block power
inequalities, original grid correspondence, and monotonicity of the
INFINITE linear-geometric tail together prove uniform error bounds
on all real t inside all 128 adaptive panels. No coefficient data
assumptions and no rank-one GZK premise in THIS module.
-/
namespace GPT6HardClose
open GPT6WitnessBridge GPT6CloseActualEuler GPT6CloseGrid
open GPT6FastHarness FearlessSeriesBracket MeasureTheory Set Finset
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

theorem k5_tail_radii_all_128 (i:ℕ) (hi:i<128) :
    GPT6FastHarness.linearTail
        (FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node i))
        5001 ≤ k5Epsilon i := by
  interval_cases i
  · have hIdx : k5Index 0 = 0 := by decide
    have hError : k5ErrorInt 0 = 1230828765445514626239809126309175075202489 := by decide
    simpa only [k5Node, k5Epsilon, hIdx, hError, Nat.cast_ofNat, Nat.cast_one, Int.cast_ofNat] using
      certified_tail_node_000
  · have hIdx : k5Index 1 = 5 := by decide
    have hError : k5ErrorInt 1 = 866468773297400195855181753071871029810371 := by decide
    simpa only [k5Node, k5Epsilon, hIdx, hError, Nat.cast_ofNat, Nat.cast_one, Int.cast_ofNat] using
      certified_tail_node_005
  · have hIdx : k5Index 2 = 8 := by decide
    have hError : k5ErrorInt 2 = 695194257920446174675125639116170623789572 := by decide
    simpa only [k5Node, k5Epsilon, hIdx, hError, Nat.cast_ofNat, Nat.cast_one, Int.cast_ofNat] using
      certified_tail_node_008
  · have hIdx : k5Index 3 = 10 := by decide
    have hError : k5ErrorInt 3 = 597360078484011876368814142497179350399942 := by decide
    simpa only [k5Node, k5Epsilon, hIdx, hError, Nat.cast_ofNat, Nat.cast_one, Int.cast_ofNat] using
      certified_tail_node_010
  · have hIdx : k5Index 4 = 12 := by decide
    have hError : k5ErrorInt 4 = 511357709400526820020108763844361476049117 := by decide
    simpa only [k5Node, k5Epsilon, hIdx, hError, Nat.cast_ofNat, Nat.cast_one, Int.cast_ofNat] using
      certified_tail_node_012
  · have hIdx : k5Index 5 = 14 := by decide
    have hError : k5ErrorInt 5 = 436047173929972425636267807471813441671207 := by decide
    simpa only [k5Node, k5Epsilon, hIdx, hError, Nat.cast_ofNat, Nat.cast_one, Int.cast_ofNat] using
      certified_tail_node_014
  · have hIdx : k5Index 6 = 16 := by decide
    have hError : k5ErrorInt 6 = 370360085604925556307956958260677016099774 := by decide
    simpa only [k5Node, k5Epsilon, hIdx, hError, Nat.cast_ofNat, Nat.cast_one, Int.cast_ofNat] using
      certified_tail_node_016
  · have hIdx : k5Index 7 = 18 := by decide
    have hError : k5ErrorInt 7 = 313299366823181579554754609578424240564476 := by decide
    simpa only [k5Node, k5Epsilon, hIdx, hError, Nat.cast_ofNat, Nat.cast_one, Int.cast_ofNat] using
      certified_tail_node_018
  · have hIdx : k5Index 8 = 20 := by decide
    have hError : k5ErrorInt 8 = 263731432184022886384667846485566955521787 := by decide
    simpa only [k5Node, k5Epsilon, hIdx, hError, Nat.cast_ofNat, Nat.cast_one, Int.cast_ofNat] using
      certified_tail_node_020
  · have hIdx : k5Index 9 = 21 := by decide
    have hError : k5ErrorInt 9 = 241561583985722821766729807724244864855472 := by decide
    simpa only [k5Node, k5Epsilon, hIdx, hError, Nat.cast_ofNat, Nat.cast_one, Int.cast_ofNat] using
      certified_tail_node_021
  · have hIdx : k5Index 10 = 22 := by decide
    have hError : k5ErrorInt 10 = 221061589291515191551047579706790335193554 := by decide
    simpa only [k5Node, k5Epsilon, hIdx, hError, Nat.cast_ofNat, Nat.cast_one, Int.cast_ofNat] using
      certified_tail_node_022
  · have hIdx : k5Index 11 = 23 := by decide
    have hError : k5ErrorInt 11 = 201957239807872447518115247170953590675386 := by decide
    simpa only [k5Node, k5Epsilon, hIdx, hError, Nat.cast_ofNat, Nat.cast_one, Int.cast_ofNat] using
      certified_tail_node_023
  · have hIdx : k5Index 12 = 24 := by decide
    have hError : k5ErrorInt 12 = 184337239867098336606073832937824530876416 := by decide
    simpa only [k5Node, k5Epsilon, hIdx, hError, Nat.cast_ofNat, Nat.cast_one, Int.cast_ofNat] using
      certified_tail_node_024
  · have hIdx : k5Index 13 = 25 := by decide
    have hError : k5ErrorInt 13 = 168102596051131346199270049511208106340187 := by decide
    simpa only [k5Node, k5Epsilon, hIdx, hError, Nat.cast_ofNat, Nat.cast_one, Int.cast_ofNat] using
      certified_tail_node_025
  · have hIdx : k5Index 14 = 26 := by decide
    have hError : k5ErrorInt 14 = 153026447128694431993382066292650956590430 := by decide
    simpa only [k5Node, k5Epsilon, hIdx, hError, Nat.cast_ofNat, Nat.cast_one, Int.cast_ofNat] using
      certified_tail_node_026
  · have hIdx : k5Index 15 = 27 := by decide
    have hError : k5ErrorInt 15 = 139049884507131974712019569479501144351183 := by decide
    simpa only [k5Node, k5Epsilon, hIdx, hError, Nat.cast_ofNat, Nat.cast_one, Int.cast_ofNat] using
      certified_tail_node_027
  · have hIdx : k5Index 16 = 28 := by decide
    have hError : k5ErrorInt 16 = 126228729988384103791223643318577930126845 := by decide
    simpa only [k5Node, k5Epsilon, hIdx, hError, Nat.cast_ofNat, Nat.cast_one, Int.cast_ofNat] using
      certified_tail_node_028
  · have hIdx : k5Index 17 = 29 := by decide
    have hError : k5ErrorInt 17 = 114480064455324007504772169406462472966823 := by decide
    simpa only [k5Node, k5Epsilon, hIdx, hError, Nat.cast_ofNat, Nat.cast_one, Int.cast_ofNat] using
      certified_tail_node_029
  · have hIdx : k5Index 18 = 30 := by decide
    have hError : k5ErrorInt 18 = 103629261374673538763370820590873776659230 := by decide
    simpa only [k5Node, k5Epsilon, hIdx, hError, Nat.cast_ofNat, Nat.cast_one, Int.cast_ofNat] using
      certified_tail_node_030
  · have hIdx : k5Index 19 = 31 := by decide
    have hError : k5ErrorInt 19 = 93625915792810746061842401720945631470470 := by decide
    simpa only [k5Node, k5Epsilon, hIdx, hError, Nat.cast_ofNat, Nat.cast_one, Int.cast_ofNat] using
      certified_tail_node_031
  · have hIdx : k5Index 20 = 32 := by decide
    have hError : k5ErrorInt 20 = 84583799827764680735303960559708639755514 := by decide
    simpa only [k5Node, k5Epsilon, hIdx, hError, Nat.cast_ofNat, Nat.cast_one, Int.cast_ofNat] using
      certified_tail_node_032
  · have hIdx : k5Index 21 = 33 := by decide
    have hError : k5ErrorInt 21 = 76190748780786586261469016820159170074243 := by decide
    simpa only [k5Node, k5Epsilon, hIdx, hError, Nat.cast_ofNat, Nat.cast_one, Int.cast_ofNat] using
      certified_tail_node_033
  · have hIdx : k5Index 22 = 34 := by decide
    have hError : k5ErrorInt 22 = 68558988219253723720633193338046803659040 := by decide
    simpa only [k5Node, k5Epsilon, hIdx, hError, Nat.cast_ofNat, Nat.cast_one, Int.cast_ofNat] using
      certified_tail_node_034
  · have hIdx : k5Index 23 = 35 := by decide
    have hError : k5ErrorInt 23 = 61627575835714919313861849200621063920625 := by decide
    simpa only [k5Node, k5Epsilon, hIdx, hError, Nat.cast_ofNat, Nat.cast_one, Int.cast_ofNat] using
      certified_tail_node_035
  · have hIdx : k5Index 24 = 36 := by decide
    have hError : k5ErrorInt 24 = 55282548026470233716145079853273735680717 := by decide
    simpa only [k5Node, k5Epsilon, hIdx, hError, Nat.cast_ofNat, Nat.cast_one, Int.cast_ofNat] using
      certified_tail_node_036
  · have hIdx : k5Index 25 = 37 := by decide
    have hError : k5ErrorInt 25 = 49485962931947453932312200078649798582783 := by decide
    simpa only [k5Node, k5Epsilon, hIdx, hError, Nat.cast_ofNat, Nat.cast_one, Int.cast_ofNat] using
      certified_tail_node_037
  · have hIdx : k5Index 26 = 38 := by decide
    have hError : k5ErrorInt 26 = 44248544787507826244109585408210156885160 := by decide
    simpa only [k5Node, k5Epsilon, hIdx, hError, Nat.cast_ofNat, Nat.cast_one, Int.cast_ofNat] using
      certified_tail_node_038
  · have hIdx : k5Index 27 = 39 := by decide
    have hError : k5ErrorInt 27 = 39479269143328507281474307379670920420167 := by decide
    simpa only [k5Node, k5Epsilon, hIdx, hError, Nat.cast_ofNat, Nat.cast_one, Int.cast_ofNat] using
      certified_tail_node_039
  · have hIdx : k5Index 28 = 40 := by decide
    have hError : k5ErrorInt 28 = 35184408668568327980401539142126592964214 := by decide
    simpa only [k5Node, k5Epsilon, hIdx, hError, Nat.cast_ofNat, Nat.cast_one, Int.cast_ofNat] using
      certified_tail_node_040
  · have hIdx : k5Index 29 = 41 := by decide
    have hError : k5ErrorInt 29 = 31286446821443149235619897609695946774709 := by decide
    simpa only [k5Node, k5Epsilon, hIdx, hError, Nat.cast_ofNat, Nat.cast_one, Int.cast_ofNat] using
      certified_tail_node_041
  · have hIdx : k5Index 30 = 42 := by decide
    have hError : k5ErrorInt 30 = 27788261863200579193513406400786494898871 := by decide
    simpa only [k5Node, k5Epsilon, hIdx, hError, Nat.cast_ofNat, Nat.cast_one, Int.cast_ofNat] using
      certified_tail_node_042
  · have hIdx : k5Index 31 = 43 := by decide
    have hError : k5ErrorInt 31 = 24624227573189653827830102401672210457046 := by decide
    simpa only [k5Node, k5Epsilon, hIdx, hError, Nat.cast_ofNat, Nat.cast_one, Int.cast_ofNat] using
      certified_tail_node_043
  · have hIdx : k5Index 32 = 44 := by decide
    have hError : k5ErrorInt 32 = 21768903187910334262326398912390053914507 := by decide
    simpa only [k5Node, k5Epsilon, hIdx, hError, Nat.cast_ofNat, Nat.cast_one, Int.cast_ofNat] using
      certified_tail_node_044
  · have hIdx : k5Index 33 = 45 := by decide
    have hError : k5ErrorInt 33 = 19221314085687551778971883601119636941293 := by decide
    simpa only [k5Node, k5Epsilon, hIdx, hError, Nat.cast_ofNat, Nat.cast_one, Int.cast_ofNat] using
      certified_tail_node_045
  · have hIdx : k5Index 34 = 46 := by decide
    have hError : k5ErrorInt 34 = 16930600604851231207382179539994021460267 := by decide
    simpa only [k5Node, k5Epsilon, hIdx, hError, Nat.cast_ofNat, Nat.cast_one, Int.cast_ofNat] using
      certified_tail_node_046
  · have hIdx : k5Index 35 = 47 := by decide
    have hError : k5ErrorInt 35 = 14894377971808386932091386484333922159183 := by decide
    simpa only [k5Node, k5Epsilon, hIdx, hError, Nat.cast_ofNat, Nat.cast_one, Int.cast_ofNat] using
      certified_tail_node_047
  · have hIdx : k5Index 36 = 49 := by decide
    have hError : k5ErrorInt 36 = 11440227593312776330700636949934702799738 := by decide
    simpa only [k5Node, k5Epsilon, hIdx, hError, Nat.cast_ofNat, Nat.cast_one, Int.cast_ofNat] using
      certified_tail_node_049
  · have hIdx : k5Index 37 = 51 := by decide
    have hError : k5ErrorInt 37 = 8707134938945825018255555285806885907998 := by decide
    simpa only [k5Node, k5Epsilon, hIdx, hError, Nat.cast_ofNat, Nat.cast_one, Int.cast_ofNat] using
      certified_tail_node_051
  · have hIdx : k5Index 38 = 53 := by decide
    have hError : k5ErrorInt 38 = 6573517694026105225988733147666293275508 := by decide
    simpa only [k5Node, k5Epsilon, hIdx, hError, Nat.cast_ofNat, Nat.cast_one, Int.cast_ofNat] using
      certified_tail_node_053
  · have hIdx : k5Index 39 = 55 := by decide
    have hError : k5ErrorInt 39 = 4914607682128662338254734854656801518384 := by decide
    simpa only [k5Node, k5Epsilon, hIdx, hError, Nat.cast_ofNat, Nat.cast_one, Int.cast_ofNat] using
      certified_tail_node_055
  · have hIdx : k5Index 40 = 57 := by decide
    have hError : k5ErrorInt 40 = 3642831867885167929950443772157444407369 := by decide
    simpa only [k5Node, k5Epsilon, hIdx, hError, Nat.cast_ofNat, Nat.cast_one, Int.cast_ofNat] using
      certified_tail_node_057
  · have hIdx : k5Index 41 = 59 := by decide
    have hError : k5ErrorInt 41 = 2668190141418419733573837737074272010721 := by decide
    simpa only [k5Node, k5Epsilon, hIdx, hError, Nat.cast_ofNat, Nat.cast_one, Int.cast_ofNat] using
      certified_tail_node_059
  · have hIdx : k5Index 42 = 61 := by decide
    have hError : k5ErrorInt 42 = 1936310878813352996198016710549848449796 := by decide
    simpa only [k5Node, k5Epsilon, hIdx, hError, Nat.cast_ofNat, Nat.cast_one, Int.cast_ofNat] using
      certified_tail_node_061
  · have hIdx : k5Index 43 = 63 := by decide
    have hError : k5ErrorInt 43 = 1389628296033288757155270797460443563312 := by decide
    simpa only [k5Node, k5Epsilon, hIdx, hError, Nat.cast_ofNat, Nat.cast_one, Int.cast_ofNat] using
      certified_tail_node_063
  · have hIdx : k5Index 44 = 65 := by decide
    have hError : k5ErrorInt 44 = 984164464500857252283234413688253334616 := by decide
    simpa only [k5Node, k5Epsilon, hIdx, hError, Nat.cast_ofNat, Nat.cast_one, Int.cast_ofNat] using
      certified_tail_node_065
  · have hIdx : k5Index 45 = 68 := by decide
    have hError : k5ErrorInt 45 = 575065107801821712843134452718007384190 := by decide
    simpa only [k5Node, k5Epsilon, hIdx, hError, Nat.cast_ofNat, Nat.cast_one, Int.cast_ofNat] using
      certified_tail_node_068
  · have hIdx : k5Index 46 = 71 := by decide
    have hError : k5ErrorInt 46 = 326492302014699084336449875141323499590 := by decide
    simpa only [k5Node, k5Epsilon, hIdx, hError, Nat.cast_ofNat, Nat.cast_one, Int.cast_ofNat] using
      certified_tail_node_071
  · have hIdx : k5Index 47 = 74 := by decide
    have hError : k5ErrorInt 47 = 179825506746083159942277694251199697831 := by decide
    simpa only [k5Node, k5Epsilon, hIdx, hError, Nat.cast_ofNat, Nat.cast_one, Int.cast_ofNat] using
      certified_tail_node_074
  · have hIdx : k5Index 48 = 78 := by decide
    have hError : k5ErrorInt 48 = 77037005990763735734987032349800323807 := by decide
    simpa only [k5Node, k5Epsilon, hIdx, hError, Nat.cast_ofNat, Nat.cast_one, Int.cast_ofNat] using
      certified_tail_node_078
  · have hIdx : k5Index 49 = 83 := by decide
    have hError : k5ErrorInt 49 = 24509441226853617205248937626265046137 := by decide
    simpa only [k5Node, k5Epsilon, hIdx, hError, Nat.cast_ofNat, Nat.cast_one, Int.cast_ofNat] using
      certified_tail_node_083
  · have hIdx : k5Index 50 = 90 := by decide
    have hError : k5ErrorInt 50 = 4113544076145317940800689080041069438 := by decide
    simpa only [k5Node, k5Epsilon, hIdx, hError, Nat.cast_ofNat, Nat.cast_one, Int.cast_ofNat] using
      certified_tail_node_090
  · have hIdx : k5Index 51 = 98 := by decide
    have hError : k5ErrorInt 51 = 395991473423845627340261819016047281 := by decide
    simpa only [k5Node, k5Epsilon, hIdx, hError, Nat.cast_ofNat, Nat.cast_one, Int.cast_ofNat] using
      certified_tail_node_098
  · have hIdx : k5Index 52 = 107 := by decide
    have hError : k5ErrorInt 52 = 18208677802075634414155433297030655 := by decide
    simpa only [k5Node, k5Epsilon, hIdx, hError, Nat.cast_ofNat, Nat.cast_one, Int.cast_ofNat] using
      certified_tail_node_107
  · have hIdx : k5Index 53 = 115 := by decide
    have hError : k5ErrorInt 53 = 738607384440925586403950195521174 := by decide
    simpa only [k5Node, k5Epsilon, hIdx, hError, Nat.cast_ofNat, Nat.cast_one, Int.cast_ofNat] using
      certified_tail_node_115
  · have hIdx : k5Index 54 = 123 := by decide
    have hError : k5ErrorInt 54 = 17712685739422009410069152690451 := by decide
    simpa only [k5Node, k5Epsilon, hIdx, hError, Nat.cast_ofNat, Nat.cast_one, Int.cast_ofNat] using
      certified_tail_node_123
  · have hIdx : k5Index 55 = 130 := by decide
    have hError : k5ErrorInt 55 = 414330824697307772323854709769 := by decide
    simpa only [k5Node, k5Epsilon, hIdx, hError, Nat.cast_ofNat, Nat.cast_one, Int.cast_ofNat] using
      certified_tail_node_130
  · have hIdx : k5Index 56 = 137 := by decide
    have hError : k5ErrorInt 56 = 5654733178349700448488738930 := by decide
    simpa only [k5Node, k5Epsilon, hIdx, hError, Nat.cast_ofNat, Nat.cast_one, Int.cast_ofNat] using
      certified_tail_node_137
  · have hIdx : k5Index 57 = 144 := by decide
    have hError : k5ErrorInt 57 = 41350012729316688156359507 := by decide
    simpa only [k5Node, k5Epsilon, hIdx, hError, Nat.cast_ofNat, Nat.cast_one, Int.cast_ofNat] using
      certified_tail_node_144
  · have hIdx : k5Index 58 = 150 := by decide
    have hError : k5ErrorInt 58 = 350837504999048900233243 := by decide
    simpa only [k5Node, k5Epsilon, hIdx, hError, Nat.cast_ofNat, Nat.cast_one, Int.cast_ofNat] using
      certified_tail_node_150
  · have hIdx : k5Index 59 = 156 := by decide
    have hError : k5ErrorInt 59 = 1661609756661113508108 := by decide
    simpa only [k5Node, k5Epsilon, hIdx, hError, Nat.cast_ofNat, Nat.cast_one, Int.cast_ofNat] using
      certified_tail_node_156
  · have hIdx : k5Index 60 = 162 := by decide
    have hError : k5ErrorInt 60 = 4048891278665744405 := by decide
    simpa only [k5Node, k5Epsilon, hIdx, hError, Nat.cast_ofNat, Nat.cast_one, Int.cast_ofNat] using
      certified_tail_node_162
  · have hIdx : k5Index 61 = 168 := by decide
    have hError : k5ErrorInt 61 = 4671130863075414 := by decide
    simpa only [k5Node, k5Epsilon, hIdx, hError, Nat.cast_ofNat, Nat.cast_one, Int.cast_ofNat] using
      certified_tail_node_168
  · have hIdx : k5Index 62 = 174 := by decide
    have hError : k5ErrorInt 62 = 2355353056679 := by decide
    simpa only [k5Node, k5Epsilon, hIdx, hError, Nat.cast_ofNat, Nat.cast_one, Int.cast_ofNat] using
      certified_tail_node_174
  · have hIdx : k5Index 63 = 180 := by decide
    have hError : k5ErrorInt 63 = 455806706 := by decide
    simpa only [k5Node, k5Epsilon, hIdx, hError, Nat.cast_ofNat, Nat.cast_one, Int.cast_ofNat] using
      certified_tail_node_180
  · have hIdx : k5Index 64 = 185 := by decide
    have hError : k5ErrorInt 64 = 165674 := by decide
    simpa only [k5Node, k5Epsilon, hIdx, hError, Nat.cast_ofNat, Nat.cast_one, Int.cast_ofNat] using
      certified_tail_node_185
  · have hIdx : k5Index 65 = 190 := by decide
    have hError : k5ErrorInt 65 = 27 := by decide
    simpa only [k5Node, k5Epsilon, hIdx, hError, Nat.cast_ofNat, Nat.cast_one, Int.cast_ofNat] using
      certified_tail_node_190
  · have hIdx : k5Index 66 = 195 := by decide
    have hError : k5ErrorInt 66 = 1 := by decide
    simpa [k5Node, k5Epsilon, hIdx, hError] using
      certified_tail_node_195
  · have hIdx : k5Index 67 = 200 := by decide
    have hError : k5ErrorInt 67 = 1 := by decide
    simpa [k5Node, k5Epsilon, hIdx, hError] using
      certified_tail_node_200
  · have hIdx : k5Index 68 = 205 := by decide
    have hError : k5ErrorInt 68 = 1 := by decide
    simpa [k5Node, k5Epsilon, hIdx, hError] using
      certified_tail_node_205
  · have hIdx : k5Index 69 = 210 := by decide
    have hError : k5ErrorInt 69 = 1 := by decide
    simpa [k5Node, k5Epsilon, hIdx, hError] using
      certified_tail_node_210
  · have hIdx : k5Index 70 = 215 := by decide
    have hError : k5ErrorInt 70 = 1 := by decide
    simpa [k5Node, k5Epsilon, hIdx, hError] using
      certified_tail_node_215
  · have hIdx : k5Index 71 = 220 := by decide
    have hError : k5ErrorInt 71 = 1 := by decide
    simpa [k5Node, k5Epsilon, hIdx, hError] using
      certified_tail_node_220
  · have hIdx : k5Index 72 = 225 := by decide
    have hError : k5ErrorInt 72 = 1 := by decide
    simpa [k5Node, k5Epsilon, hIdx, hError] using
      certified_tail_node_225
  · have hIdx : k5Index 73 = 230 := by decide
    have hError : k5ErrorInt 73 = 1 := by decide
    simpa [k5Node, k5Epsilon, hIdx, hError] using
      certified_tail_node_230
  · have hIdx : k5Index 74 = 235 := by decide
    have hError : k5ErrorInt 74 = 1 := by decide
    simpa [k5Node, k5Epsilon, hIdx, hError] using
      certified_tail_node_235
  · have hIdx : k5Index 75 = 240 := by decide
    have hError : k5ErrorInt 75 = 1 := by decide
    simpa [k5Node, k5Epsilon, hIdx, hError] using
      certified_tail_node_240
  · have hIdx : k5Index 76 = 245 := by decide
    have hError : k5ErrorInt 76 = 1 := by decide
    simpa [k5Node, k5Epsilon, hIdx, hError] using
      certified_tail_node_245
  · have hIdx : k5Index 77 = 249 := by decide
    have hError : k5ErrorInt 77 = 1 := by decide
    simpa [k5Node, k5Epsilon, hIdx, hError] using
      certified_tail_node_249
  · have hIdx : k5Index 78 = 253 := by decide
    have hError : k5ErrorInt 78 = 1 := by decide
    simpa [k5Node, k5Epsilon, hIdx, hError] using
      certified_tail_node_253
  · have hIdx : k5Index 79 = 257 := by decide
    have hError : k5ErrorInt 79 = 1 := by decide
    simpa [k5Node, k5Epsilon, hIdx, hError] using
      certified_tail_node_257
  · have hIdx : k5Index 80 = 261 := by decide
    have hError : k5ErrorInt 80 = 1 := by decide
    simpa [k5Node, k5Epsilon, hIdx, hError] using
      certified_tail_node_261
  · have hIdx : k5Index 81 = 265 := by decide
    have hError : k5ErrorInt 81 = 1 := by decide
    simpa [k5Node, k5Epsilon, hIdx, hError] using
      certified_tail_node_265
  · have hIdx : k5Index 82 = 269 := by decide
    have hError : k5ErrorInt 82 = 1 := by decide
    simpa [k5Node, k5Epsilon, hIdx, hError] using
      certified_tail_node_269
  · have hIdx : k5Index 83 = 273 := by decide
    have hError : k5ErrorInt 83 = 1 := by decide
    simpa [k5Node, k5Epsilon, hIdx, hError] using
      certified_tail_node_273
  · have hIdx : k5Index 84 = 277 := by decide
    have hError : k5ErrorInt 84 = 1 := by decide
    simpa [k5Node, k5Epsilon, hIdx, hError] using
      certified_tail_node_277
  · have hIdx : k5Index 85 = 281 := by decide
    have hError : k5ErrorInt 85 = 1 := by decide
    simpa [k5Node, k5Epsilon, hIdx, hError] using
      certified_tail_node_281
  · have hIdx : k5Index 86 = 285 := by decide
    have hError : k5ErrorInt 86 = 1 := by decide
    simpa [k5Node, k5Epsilon, hIdx, hError] using
      certified_tail_node_285
  · have hIdx : k5Index 87 = 289 := by decide
    have hError : k5ErrorInt 87 = 1 := by decide
    simpa [k5Node, k5Epsilon, hIdx, hError] using
      certified_tail_node_289
  · have hIdx : k5Index 88 = 293 := by decide
    have hError : k5ErrorInt 88 = 1 := by decide
    simpa [k5Node, k5Epsilon, hIdx, hError] using
      certified_tail_node_293
  · have hIdx : k5Index 89 = 297 := by decide
    have hError : k5ErrorInt 89 = 1 := by decide
    simpa [k5Node, k5Epsilon, hIdx, hError] using
      certified_tail_node_297
  · have hIdx : k5Index 90 = 301 := by decide
    have hError : k5ErrorInt 90 = 1 := by decide
    simpa [k5Node, k5Epsilon, hIdx, hError] using
      certified_tail_node_301
  · have hIdx : k5Index 91 = 306 := by decide
    have hError : k5ErrorInt 91 = 1 := by decide
    simpa [k5Node, k5Epsilon, hIdx, hError] using
      certified_tail_node_306
  · have hIdx : k5Index 92 = 311 := by decide
    have hError : k5ErrorInt 92 = 1 := by decide
    simpa [k5Node, k5Epsilon, hIdx, hError] using
      certified_tail_node_311
  · have hIdx : k5Index 93 = 316 := by decide
    have hError : k5ErrorInt 93 = 1 := by decide
    simpa [k5Node, k5Epsilon, hIdx, hError] using
      certified_tail_node_316
  · have hIdx : k5Index 94 = 321 := by decide
    have hError : k5ErrorInt 94 = 1 := by decide
    simpa [k5Node, k5Epsilon, hIdx, hError] using
      certified_tail_node_321
  · have hIdx : k5Index 95 = 326 := by decide
    have hError : k5ErrorInt 95 = 1 := by decide
    simpa [k5Node, k5Epsilon, hIdx, hError] using
      certified_tail_node_326
  · have hIdx : k5Index 96 = 331 := by decide
    have hError : k5ErrorInt 96 = 1 := by decide
    simpa [k5Node, k5Epsilon, hIdx, hError] using
      certified_tail_node_331
  · have hIdx : k5Index 97 = 336 := by decide
    have hError : k5ErrorInt 97 = 1 := by decide
    simpa [k5Node, k5Epsilon, hIdx, hError] using
      certified_tail_node_336
  · have hIdx : k5Index 98 = 341 := by decide
    have hError : k5ErrorInt 98 = 1 := by decide
    simpa [k5Node, k5Epsilon, hIdx, hError] using
      certified_tail_node_341
  · have hIdx : k5Index 99 = 346 := by decide
    have hError : k5ErrorInt 99 = 1 := by decide
    simpa [k5Node, k5Epsilon, hIdx, hError] using
      certified_tail_node_346
  · have hIdx : k5Index 100 = 351 := by decide
    have hError : k5ErrorInt 100 = 1 := by decide
    simpa [k5Node, k5Epsilon, hIdx, hError] using
      certified_tail_node_351
  · have hIdx : k5Index 101 = 356 := by decide
    have hError : k5ErrorInt 101 = 1 := by decide
    simpa [k5Node, k5Epsilon, hIdx, hError] using
      certified_tail_node_356
  · have hIdx : k5Index 102 = 361 := by decide
    have hError : k5ErrorInt 102 = 1 := by decide
    simpa [k5Node, k5Epsilon, hIdx, hError] using
      certified_tail_node_361
  · have hIdx : k5Index 103 = 366 := by decide
    have hError : k5ErrorInt 103 = 1 := by decide
    simpa [k5Node, k5Epsilon, hIdx, hError] using
      certified_tail_node_366
  · have hIdx : k5Index 104 = 370 := by decide
    have hError : k5ErrorInt 104 = 1 := by decide
    simpa [k5Node, k5Epsilon, hIdx, hError] using
      certified_tail_node_370
  · have hIdx : k5Index 105 = 374 := by decide
    have hError : k5ErrorInt 105 = 1 := by decide
    simpa [k5Node, k5Epsilon, hIdx, hError] using
      certified_tail_node_374
  · have hIdx : k5Index 106 = 378 := by decide
    have hError : k5ErrorInt 106 = 1 := by decide
    simpa [k5Node, k5Epsilon, hIdx, hError] using
      certified_tail_node_378
  · have hIdx : k5Index 107 = 382 := by decide
    have hError : k5ErrorInt 107 = 1 := by decide
    simpa [k5Node, k5Epsilon, hIdx, hError] using
      certified_tail_node_382
  · have hIdx : k5Index 108 = 386 := by decide
    have hError : k5ErrorInt 108 = 1 := by decide
    simpa [k5Node, k5Epsilon, hIdx, hError] using
      certified_tail_node_386
  · have hIdx : k5Index 109 = 390 := by decide
    have hError : k5ErrorInt 109 = 1 := by decide
    simpa [k5Node, k5Epsilon, hIdx, hError] using
      certified_tail_node_390
  · have hIdx : k5Index 110 = 394 := by decide
    have hError : k5ErrorInt 110 = 1 := by decide
    simpa [k5Node, k5Epsilon, hIdx, hError] using
      certified_tail_node_394
  · have hIdx : k5Index 111 = 397 := by decide
    have hError : k5ErrorInt 111 = 1 := by decide
    simpa [k5Node, k5Epsilon, hIdx, hError] using
      certified_tail_node_397
  · have hIdx : k5Index 112 = 400 := by decide
    have hError : k5ErrorInt 112 = 1 := by decide
    simpa [k5Node, k5Epsilon, hIdx, hError] using
      certified_tail_node_400
  · have hIdx : k5Index 113 = 403 := by decide
    have hError : k5ErrorInt 113 = 1 := by decide
    simpa [k5Node, k5Epsilon, hIdx, hError] using
      certified_tail_node_403
  · have hIdx : k5Index 114 = 406 := by decide
    have hError : k5ErrorInt 114 = 1 := by decide
    simpa [k5Node, k5Epsilon, hIdx, hError] using
      certified_tail_node_406
  · have hIdx : k5Index 115 = 409 := by decide
    have hError : k5ErrorInt 115 = 1 := by decide
    simpa [k5Node, k5Epsilon, hIdx, hError] using
      certified_tail_node_409
  · have hIdx : k5Index 116 = 412 := by decide
    have hError : k5ErrorInt 116 = 1 := by decide
    simpa [k5Node, k5Epsilon, hIdx, hError] using
      certified_tail_node_412
  · have hIdx : k5Index 117 = 415 := by decide
    have hError : k5ErrorInt 117 = 1 := by decide
    simpa [k5Node, k5Epsilon, hIdx, hError] using
      certified_tail_node_415
  · have hIdx : k5Index 118 = 418 := by decide
    have hError : k5ErrorInt 118 = 1 := by decide
    simpa [k5Node, k5Epsilon, hIdx, hError] using
      certified_tail_node_418
  · have hIdx : k5Index 119 = 421 := by decide
    have hError : k5ErrorInt 119 = 1 := by decide
    simpa [k5Node, k5Epsilon, hIdx, hError] using
      certified_tail_node_421
  · have hIdx : k5Index 120 = 424 := by decide
    have hError : k5ErrorInt 120 = 1 := by decide
    simpa [k5Node, k5Epsilon, hIdx, hError] using
      certified_tail_node_424
  · have hIdx : k5Index 121 = 427 := by decide
    have hError : k5ErrorInt 121 = 1 := by decide
    simpa [k5Node, k5Epsilon, hIdx, hError] using
      certified_tail_node_427
  · have hIdx : k5Index 122 = 430 := by decide
    have hError : k5ErrorInt 122 = 1 := by decide
    simpa [k5Node, k5Epsilon, hIdx, hError] using
      certified_tail_node_430
  · have hIdx : k5Index 123 = 433 := by decide
    have hError : k5ErrorInt 123 = 1 := by decide
    simpa [k5Node, k5Epsilon, hIdx, hError] using
      certified_tail_node_433
  · have hIdx : k5Index 124 = 436 := by decide
    have hError : k5ErrorInt 124 = 1 := by decide
    simpa [k5Node, k5Epsilon, hIdx, hError] using
      certified_tail_node_436
  · have hIdx : k5Index 125 = 439 := by decide
    have hError : k5ErrorInt 125 = 1 := by decide
    simpa [k5Node, k5Epsilon, hIdx, hError] using
      certified_tail_node_439
  · have hIdx : k5Index 126 = 442 := by decide
    have hError : k5ErrorInt 126 = 1 := by decide
    simpa [k5Node, k5Epsilon, hIdx, hError] using
      certified_tail_node_442
  · have hIdx : k5Index 127 = 445 := by decide
    have hError : k5ErrorInt 127 = 1 := by decide
    simpa [k5Node, k5Epsilon, hIdx, hError] using
      certified_tail_node_445

theorem true_actual_E2605_K5000_fourier_tail_all_128_panels
    (i:ℕ) (hi:i<128) (t:ℝ)
    (ht:t∈Ioc (k5Node i) (k5Node (i+1))) :
    |FearlessExplicit2605.F t -
      (∑ n ∈ GPT6CloseActualEuler.selected 5000,
        GPT6CloseGrid.approx GPT6CloseActualEuler.a
          FearlessExplicit2605.C t n)|
        ≤ k5Epsilon i := by
  have hOne : (1:ℝ) ≤ k5Node i := by
    rw [←k5Node_start]
    exact k5Node_monotone (Nat.zero_le i)
  have htpos : 0<t := lt_of_lt_of_le (by norm_num : (0:ℝ)<1)
      (hOne.trans ht.1.le)
  have h := true_E2605_linear_fourier_tail
       FearlessExplicit2605.C t
       FearlessExplicit2605.Cpos htpos 5000
  change
    |FearlessSeriesBracket.series GPT6CloseActualEuler.eCoeffs
         FearlessExplicit2605.C t -
      (∑ k ∈ Finset.range 5000,
        GPT6CloseActualEuler.eCoeffs k *
          (FearlessSeriesBracket.q FearlessExplicit2605.C t)^(k+1))|
    ≤ GPT6FastHarness.linearTail (FearlessSeriesBracket.q FearlessExplicit2605.C t) 5001 at h
  rw [←GPT6CloseActualEuler.F_eq_generic_series t,
      ←GPT6CloseActualEuler.finite_prefix_matches 5000 t] at h
  exact h.trans ((linearTail_antitone_time FearlessExplicit2605.C
       FearlessExplicit2605.Cpos 5001 (k5Node i) t ht.1.le
       (by linarith)).trans (k5_tail_radii_all_128 i hi))

#print axioms k5_tail_radii_all_128
#print axioms true_actual_E2605_K5000_fourier_tail_all_128_panels
end GPT6HardClose
