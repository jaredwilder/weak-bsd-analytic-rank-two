
end Peer

/-! /solve run 6 step 1 (/impossible): THE CLOSE, conditional on exactly the open walls.
Peer wall (A) assembly (E32 side fully discharged) + race hc + race analytic close. -/
def hcA6 : ArithmeticFunction ℤ := ⟨fun n => hc n, by decide⟩

theorem E32_weakBSD_close (c : ℂ) (hm : hcA6.IsMultiplicative)
    (hprime : ∀ p, p.Prime → Peer.E32Q.LFunction p = hcA6 p)
    (hrec : ∀ p, p.Prime → ∀ k, hcA6 (p ^ (k + 2)) =
      hcA6 p * hcA6 (p ^ (k + 1)) - (if p = 2 then 0 else (p : ℤ)) * hcA6 (p ^ k))
    (hB : ∀ s : ℂ, 3 / 2 < s.re → LambdaE32 s * Gnorm c s = LSeries (fun n => (hc n : ℂ)) s) :
    WeierstrassCurve.Affine.NumberField.WeakBSD E32R.E :=
  E32_weakBSD_of_two_walls' c (fun n => Peer.E32_wallA hcA6 hm hprime hrec n) hB

#print axioms E32_weakBSD_close
