module

public import Audit.WordCircuit

/-! Internal indices of the 999-edge replacement. Endpoint vertices and the five indices on the omitted edge cannot appear in the interior. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Transport
open SimpleGraph Finset Boards Wire
open scoped Classical
variable {W : Type*} {S : Finset (Arrow W)} {F : Arrow W → Finset W} {c : W → Fin 3}
    {E : Time → Arrow W} {x : W}

def innerTime (j : Fin 998) : Time := j.succ.castSucc

def fill (E : Time → Arrow W) : Wire.Piece → W
  | .inl (j,b) => node E (innerTime j) b
  | .inr (j,t) => (E j.castSucc).path t

theorem inner_pos (j : Fin 998) : innerTime j≠0 := by
  intro h
  have he : j.val+1=0 := congrArg Fin.val h
  omega

theorem inner_lt (j : Fin 998) : innerTime j≠999 := by
  intro h
  have he : j.val+1=999 := congrArg Fin.val h
  omega

theorem inner_inj : Function.Injective innerTime := by
  intro i j he
  have hh : i.val+1=j.val+1 := congrArg Fin.val he
  exact Fin.ext (by omega)

theorem step_lt (j : Step) : j.castSucc≠(999 : Time) := by
  intro h
  have he : j.val=999 := congrArg Fin.val h
  omega

theorem in_node (E : Time → Arrow W) (i : Time) (b : Bool) :
    node E i b ∈ tag (node E i) := tag_mem.mpr ⟨_,rfl⟩

theorem in_end (E : Time → Arrow W) (i : Time) (b : Bool) :
    node E i b ∈ ends (E i) := ends_mem.mpr ⟨parity i,b,rfl⟩

theorem in_lab (E : Time → Arrow W) (i : Time) (t : Fin 5) :
    (E i).path t ∈ label (E i) := label_mem.mpr ⟨t,rfl⟩

theorem Circuit.old_end (h : Circuit S E) (x : W) (hx : x ∈ ends (E 999)) :
    x ∈ tag (node E 0) ∨ x ∈ tag (node E 999) := by
  rcases mem_union.mp hx with hx|hx
  · rw [h.wrap] at hx
    exact .inl hx
  exact .inr hx

theorem Circuit.dodge (h : Circuit S E) (hp : Painted S F c) (z : Wire.Piece) :
    fill E z ∉ F (E 999) := by
  rcases z with ⟨j,b⟩|⟨j,t⟩
  · apply hp.block (h.mem 999) (h.mem (innerTime j)) (mem_union_left _ (in_end _ _ _))
    intro he
    rcases mem_union.mp he with he|he
    · rcases h.old_end _ he with hh|hh
      · exact Finset.disjoint_left.mp (h.tags _ _ (inner_pos j)) (in_node _ _ _) hh
      · exact Finset.disjoint_left.mp (h.tags _ _ (inner_lt j)) (in_node _ _ _) hh
    exact Finset.disjoint_left.mp (hp.separate (h.mem (innerTime j)) (h.mem 999))
      (in_end _ _ b) he
  · apply hp.block (h.mem 999) (h.mem j.castSucc) (mem_union_right _ (in_lab _ _ _))
    intro he
    rcases mem_union.mp he with he|he
    · exact Finset.disjoint_left.mp (hp.separate (h.mem 999) (h.mem j.castSucc))
        he (in_lab _ _ t)
    exact Finset.disjoint_left.mp (h.labels _ _ (step_lt j)) (in_lab _ _ t) he

end Turaudit.Transport
