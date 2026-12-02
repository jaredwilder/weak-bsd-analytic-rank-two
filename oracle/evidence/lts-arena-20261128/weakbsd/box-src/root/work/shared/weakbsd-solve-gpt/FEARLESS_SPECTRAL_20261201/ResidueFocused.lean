import ResidueTree
open CowboySymSquare Campaign3Inverse Filter Complex
open scoped Topology
/-! Actual boundary-residue goal, not the formal coefficient identity. -/
set_option maxHeartbeats 0
set_option maxRecDepth 10000
theorem actual_symmetric_square_zero_residue
    (E : WeierstrassCurve ℚ) [E.IsElliptic] :
    Tendsto (fun t:ℝ=>((t:ℂ)-1)*SymPrimePart E t) (𝓝[>] (1:ℝ)) (𝓝 0) := by
  tree_close 5 300
audit_clean actual_symmetric_square_zero_residue
