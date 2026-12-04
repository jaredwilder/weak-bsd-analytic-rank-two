import Mathlib

-- does `exact absurd h ?k` leave ?k as a reported goal, or swallow it?
theorem holeProbe (p : Prop) (h : p) : False := by
  exact absurd h ?k

#print axioms holeProbe
