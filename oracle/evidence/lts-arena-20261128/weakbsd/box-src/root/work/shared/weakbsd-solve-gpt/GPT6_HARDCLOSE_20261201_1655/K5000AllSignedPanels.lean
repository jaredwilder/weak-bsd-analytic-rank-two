import K5000ConditionalClose
import K5000SignedPanels_00
import K5000SignedPanels_01
import K5000SignedPanels_02
import K5000SignedPanels_03
import K5000SignedPanels_04
import K5000SignedPanels_05
import K5000SignedPanels_06
import K5000SignedPanels_07
import K5000SignedPanels_08
import K5000SignedPanels_09
import K5000SignedPanels_10
import K5000SignedPanels_11
import K5000SignedPanels_12
import K5000SignedPanels_13
import K5000SignedPanels_14
import K5000SignedPanels_15
/-! EXACT ALL 128 signed original E2605 5000-coeff panels, given
the ONE true coefficient-table identity. The real infinite tail,
real logarithm values, far Mellin integral and positive 128-cell
grid are already fully kernel-proved. No GZK assumed in numeric layer.
-/
namespace GPT6HardClose
open GPT6FastHarness GPT6CM GPT6SignedBridge
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

theorem k5_all_actual_signed_panels_of_exact_table
    (hTable : ExactK5000CMCoefficientTable) :
    ∀ i<128,
      (((k5Cell i).p-(k5Cell i).n:ℤ):ℝ)/
        (FearlessGridWitness.S:ℝ) ≤
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.posPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node (i+1)))^n) -
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.negPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node i))^n) := by
  intro i hi
  interval_cases i
  · exact k5_actual_signed_panel_000 hTable
  · exact k5_actual_signed_panel_001 hTable
  · exact k5_actual_signed_panel_002 hTable
  · exact k5_actual_signed_panel_003 hTable
  · exact k5_actual_signed_panel_004 hTable
  · exact k5_actual_signed_panel_005 hTable
  · exact k5_actual_signed_panel_006 hTable
  · exact k5_actual_signed_panel_007 hTable
  · exact k5_actual_signed_panel_008 hTable
  · exact k5_actual_signed_panel_009 hTable
  · exact k5_actual_signed_panel_010 hTable
  · exact k5_actual_signed_panel_011 hTable
  · exact k5_actual_signed_panel_012 hTable
  · exact k5_actual_signed_panel_013 hTable
  · exact k5_actual_signed_panel_014 hTable
  · exact k5_actual_signed_panel_015 hTable
  · exact k5_actual_signed_panel_016 hTable
  · exact k5_actual_signed_panel_017 hTable
  · exact k5_actual_signed_panel_018 hTable
  · exact k5_actual_signed_panel_019 hTable
  · exact k5_actual_signed_panel_020 hTable
  · exact k5_actual_signed_panel_021 hTable
  · exact k5_actual_signed_panel_022 hTable
  · exact k5_actual_signed_panel_023 hTable
  · exact k5_actual_signed_panel_024 hTable
  · exact k5_actual_signed_panel_025 hTable
  · exact k5_actual_signed_panel_026 hTable
  · exact k5_actual_signed_panel_027 hTable
  · exact k5_actual_signed_panel_028 hTable
  · exact k5_actual_signed_panel_029 hTable
  · exact k5_actual_signed_panel_030 hTable
  · exact k5_actual_signed_panel_031 hTable
  · exact k5_actual_signed_panel_032 hTable
  · exact k5_actual_signed_panel_033 hTable
  · exact k5_actual_signed_panel_034 hTable
  · exact k5_actual_signed_panel_035 hTable
  · exact k5_actual_signed_panel_036 hTable
  · exact k5_actual_signed_panel_037 hTable
  · exact k5_actual_signed_panel_038 hTable
  · exact k5_actual_signed_panel_039 hTable
  · exact k5_actual_signed_panel_040 hTable
  · exact k5_actual_signed_panel_041 hTable
  · exact k5_actual_signed_panel_042 hTable
  · exact k5_actual_signed_panel_043 hTable
  · exact k5_actual_signed_panel_044 hTable
  · exact k5_actual_signed_panel_045 hTable
  · exact k5_actual_signed_panel_046 hTable
  · exact k5_actual_signed_panel_047 hTable
  · exact k5_actual_signed_panel_048 hTable
  · exact k5_actual_signed_panel_049 hTable
  · exact k5_actual_signed_panel_050 hTable
  · exact k5_actual_signed_panel_051 hTable
  · exact k5_actual_signed_panel_052 hTable
  · exact k5_actual_signed_panel_053 hTable
  · exact k5_actual_signed_panel_054 hTable
  · exact k5_actual_signed_panel_055 hTable
  · exact k5_actual_signed_panel_056 hTable
  · exact k5_actual_signed_panel_057 hTable
  · exact k5_actual_signed_panel_058 hTable
  · exact k5_actual_signed_panel_059 hTable
  · exact k5_actual_signed_panel_060 hTable
  · exact k5_actual_signed_panel_061 hTable
  · exact k5_actual_signed_panel_062 hTable
  · exact k5_actual_signed_panel_063 hTable
  · exact k5_actual_signed_panel_064 hTable
  · exact k5_actual_signed_panel_065 hTable
  · exact k5_actual_signed_panel_066 hTable
  · exact k5_actual_signed_panel_067 hTable
  · exact k5_actual_signed_panel_068 hTable
  · exact k5_actual_signed_panel_069 hTable
  · exact k5_actual_signed_panel_070 hTable
  · exact k5_actual_signed_panel_071 hTable
  · exact k5_actual_signed_panel_072 hTable
  · exact k5_actual_signed_panel_073 hTable
  · exact k5_actual_signed_panel_074 hTable
  · exact k5_actual_signed_panel_075 hTable
  · exact k5_actual_signed_panel_076 hTable
  · exact k5_actual_signed_panel_077 hTable
  · exact k5_actual_signed_panel_078 hTable
  · exact k5_actual_signed_panel_079 hTable
  · exact k5_actual_signed_panel_080 hTable
  · exact k5_actual_signed_panel_081 hTable
  · exact k5_actual_signed_panel_082 hTable
  · exact k5_actual_signed_panel_083 hTable
  · exact k5_actual_signed_panel_084 hTable
  · exact k5_actual_signed_panel_085 hTable
  · exact k5_actual_signed_panel_086 hTable
  · exact k5_actual_signed_panel_087 hTable
  · exact k5_actual_signed_panel_088 hTable
  · exact k5_actual_signed_panel_089 hTable
  · exact k5_actual_signed_panel_090 hTable
  · exact k5_actual_signed_panel_091 hTable
  · exact k5_actual_signed_panel_092 hTable
  · exact k5_actual_signed_panel_093 hTable
  · exact k5_actual_signed_panel_094 hTable
  · exact k5_actual_signed_panel_095 hTable
  · exact k5_actual_signed_panel_096 hTable
  · exact k5_actual_signed_panel_097 hTable
  · exact k5_actual_signed_panel_098 hTable
  · exact k5_actual_signed_panel_099 hTable
  · exact k5_actual_signed_panel_100 hTable
  · exact k5_actual_signed_panel_101 hTable
  · exact k5_actual_signed_panel_102 hTable
  · exact k5_actual_signed_panel_103 hTable
  · exact k5_actual_signed_panel_104 hTable
  · exact k5_actual_signed_panel_105 hTable
  · exact k5_actual_signed_panel_106 hTable
  · exact k5_actual_signed_panel_107 hTable
  · exact k5_actual_signed_panel_108 hTable
  · exact k5_actual_signed_panel_109 hTable
  · exact k5_actual_signed_panel_110 hTable
  · exact k5_actual_signed_panel_111 hTable
  · exact k5_actual_signed_panel_112 hTable
  · exact k5_actual_signed_panel_113 hTable
  · exact k5_actual_signed_panel_114 hTable
  · exact k5_actual_signed_panel_115 hTable
  · exact k5_actual_signed_panel_116 hTable
  · exact k5_actual_signed_panel_117 hTable
  · exact k5_actual_signed_panel_118 hTable
  · exact k5_actual_signed_panel_119 hTable
  · exact k5_actual_signed_panel_120 hTable
  · exact k5_actual_signed_panel_121 hTable
  · exact k5_actual_signed_panel_122 hTable
  · exact k5_actual_signed_panel_123 hTable
  · exact k5_actual_signed_panel_124 hTable
  · exact k5_actual_signed_panel_125 hTable
  · exact k5_actual_signed_panel_126 hTable
  · exact k5_actual_signed_panel_127 hTable

theorem E2605_weakBSD_of_exact_5000_CM_table_and_published_GZK
    (hGZK : GPT6CloseRankThree.PublishedGZK2605)
    (hTable : ExactK5000CMCoefficientTable) :
    WeierstrassCurve.Affine.NumberField.WeakBSD
      (FearlessSquarefreeAnalytic.W 2605).toAffine := by
  exact E2605_weakBSD_of_128_5000_true_CM_panels_and_GZK
    hGZK (k5_all_actual_signed_panels_of_exact_table hTable)

#print axioms k5_all_actual_signed_panels_of_exact_table
#print axioms E2605_weakBSD_of_exact_5000_CM_table_and_published_GZK
end GPT6HardClose
