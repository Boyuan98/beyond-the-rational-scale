module

public import Audit.WordPath

/-! With both endpoints fixed, different four-step paths give different words. The same word is a partial injection in both directions. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Transport
open SimpleGraph Finset Boards Wire
open scoped Classical
variable {W : Type*} [Fintype W] {G : SimpleGraph W} {q K m : ℕ}
    {s : UnitScale} {T : Tables s G q} {i : Bool} {x y z a b : W}
variable {w : Spell W} {p r : Track W}

def AtPair (T : Tables s G q) (i : Bool) (w : Spell W) (x y : W) :=
  ∃ p, Reads T i w p ∧ p 0=x ∧ p 4=y

def words (T : Tables s G q) (i : Bool) (x y : W) :=
  univ.filter fun w => AtPair T i w x y

theorem word_mem : w ∈ words T i x y ↔ AtPair T i w x y := by
  simp only [words,mem_filter,mem_univ,true_and]

theorem AtPair.off (h : AtPair T i w x y) : x≠y := by
  obtain ⟨_,h,rfl,rfl⟩ := h
  exact h.off

theorem AtPair.one (h : AtPair T i w x y) (g : AtPair T i w x z) : y=z := by
  obtain ⟨_,h,rfl,rfl⟩ := h
  obtain ⟨_,g,he,rfl⟩ := g
  rw [g.unique h he]

theorem AtPair.reverse (h : AtPair T i w x y) (g : AtPair T i w z y) : x=z := by
  obtain ⟨_,h,rfl,rfl⟩ := h
  obtain ⟨_,g,he,hf⟩ := g
  rw [← he,g.unique h hf]

theorem from_road (hx : x∈T.V) (hy : y∈T.V) (he : x≠y) {u : Route W}
    (hu : u ∈ (T.book i).roads T.X x y) :
    Reads T i ((T.book i).word x y u) (vertices x y u) := by
  rcases u with ⟨z,a,b⟩
  exact ⟨hx,hy,he,hu,rfl⟩

theorem word_count (T : Tables s G q) (i : Bool) (hx : x∈T.V) (hy : y∈T.V) (he : x≠y) :
    s.M 3 0 ≤ (words T i x y).card := by
  apply (T.roads i x hx y hy).trans
  apply card_le_card_of_injOn ((T.book i).word x y)
  · rintro ⟨z,a,b⟩ hu
    exact word_mem.mpr ⟨_,from_road hx hy he hu,rfl,rfl⟩
  · rintro ⟨z,a,b⟩ hu ⟨z',a',b'⟩ hv hw
    have h := from_road hx hy he hu
    have g := from_road hx hy he hv
    rw [hw] at h
    exact congrArg route (h.unique g (j:=0) rfl)

end Turaudit.Transport
