module

public import Audit.RouteHost

/-! Enumerate exactly the early indices of the single graph. These are the two frame points, the common anchor and distinct first entries, all test variables, the three visible switch indices, and the leaf colours. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Plant
open Selector Finset Transport Boards Routing Wire SimpleGraph
open scoped Classical
variable {W A X J P L : Type*} {n : ℕ}
    {D : Specs n A X} {t : Wire.Forest X J P L}
    {k : Stable n A X J → W} {a : Option J → W} {b : X ⊕ Option Bool → W} {c : J → W}
    {y : P → W} {r : L → W}

abbrev Slot (X J : Type*) := Bool ⊕ (Option J ⊕ ((X ⊕ Option Bool) ⊕ J))

def put (n : ℕ) (A : Type*) : Slot X J → Stable n A X J
  | .inl false => .v
  | .inl true => .o
  | .inr (.inl none) => .anchor
  | .inr (.inl (some e)) => .leaf e false
  | .inr (.inr (.inl (.inl x))) => .right (.inl (.var x))
  | .inr (.inr (.inl (.inr none))) => .right (.inl .h)
  | .inr (.inr (.inl (.inr (some false)))) => .right (.inl (.s 0))
  | .inr (.inr (.inl (.inr (some true)))) => .right (.inl (.s (Fin.last n)))
  | .inr (.inr (.inr e)) => .leaf e true

theorem right_initial {u : Base n A X}
    (h : (Stable.right u : Stable n A X J) ∈ initial) : ¬privateOnly u := by
  change delay _ = none at h
  intro hu
  simp [delay,hu] at h

theorem all_initial {u : Stable n A X J} (h : u∈initial) : ∃ z, put n A z=u := by
  rcases u with _|_|_|p|⟨e,d⟩|⟨w,j⟩
  · exact ⟨.inl false,rfl⟩
  · exact ⟨.inl true,rfl⟩
  · exact ⟨.inr (.inl none),rfl⟩
  · have hp := right_initial h
    rcases p with (_|s|x|⟨i,j⟩|⟨i,j⟩|⟨i,j,d⟩)|_
    · exact ⟨.inr (.inr (.inl (.inr none))),rfl⟩
    · by_cases he : s.val=0
      · have hs : s=0 := Fin.ext he
        subst s
        exact ⟨.inr (.inr (.inl (.inr (some false)))),rfl⟩
      · have hs : s=Fin.last n := Fin.ext (by simp;by_contra kn;exact hp ⟨he,kn⟩)
        subst s
        exact ⟨.inr (.inr (.inl (.inr (some true)))),rfl⟩
    · exact ⟨.inr (.inr (.inl (.inl x))),rfl⟩
    all_goals exact False.elim (hp trivial)
  · cases d
    · exact ⟨.inr (.inl (some e)),rfl⟩
    · exact ⟨.inr (.inr (.inr e)),rfl⟩
  · change delay _ = none at h
    cases w <;> simp [delay] at h

end Turaudit.Plant
