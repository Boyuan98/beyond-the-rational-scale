module

public import Audit.CubicBox

/-! Order every transversal by its two base roles. The omitted one then has the designated terminal order without any symmetry assumption. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Cubic
open Finset SimpleGraph Rect
open scoped Classical
variable {W : Type*} {n : ℕ} {T : Finset (Tri W)}

def slot (f : R0.Pt n → W) (b : Bool) (i : Fin (n+1)) : Tri W :=
  if R0.side i then (f (.row b (R0.after i)),f (.row b i),f (.z i))
  else (f (.row b i),f (.row b (R0.after i)),f (.z i))

def target (f : R0.Pt n → W) : Tri W := slot f false (Fin.last n)

theorem slot_tag (hn : R0.Legal n) (f : R0.Pt n → W) (i : Fin 3) :
    vec (target f) i = f (R0.tag i) := by
  have hs : R0.side (Fin.last n)=true := by simp [R0.side,hn.2]
  fin_cases i <;> simp [vec,target,slot,hs,R0.last_after,R0.tag]

theorem member_slot (f : R0.Pt n → W) (p : R0.Pt n) :
    ∃ b i k, f p = vec (slot f b i) k := by
  cases p with
  | row b i =>
    by_cases h : R0.side i = true
    · exact ⟨b,i,1,by rw [slot,ite_eq_left h];rfl⟩
    · exact ⟨b,i,0,by rw [slot,ite_eq_right h];rfl⟩
  | z i => exact ⟨false,i,2,by unfold slot;split <;> rfl⟩

theorem slot_hit (f : R0.Pt n → W) {p : R0.Pt n} (j : R0.Link n)
    (h : R0.inc p (.cross j)) : ∃ k, f p = vec (slot f j.val.1 j.val.2) k := by
  cases p with
  | row b i =>
    rcases h with ⟨rfl,rfl|rfl⟩
    · by_cases e : R0.side j.val.2 = true
      · exact ⟨1,by rw [slot,ite_eq_left e];rfl⟩
      · exact ⟨0,by rw [slot,ite_eq_right e];rfl⟩
    · by_cases e : R0.side j.val.2 = true
      · exact ⟨0,by rw [slot,ite_eq_left e];rfl⟩
      · exact ⟨1,by rw [slot,ite_eq_right e];rfl⟩
  | z i =>
    change i=j.val.2 at h
    subst i
    exact ⟨2,by unfold slot;split <;> rfl⟩

def roleSet (X Y Z : Finset W) : R0.Pt n → Finset W
  | .row _ i => if R0.side i then Y else X
  | .z _ => Z

def width (n : ℕ) := Fintype.card (R0.Pt n)+1

theorem positions [Nonempty W] (hn : R0.Legal n) {X Y Z : Finset W}
    (hx : width n ≤ X.card) (hy : width n ≤ Y.card) (hz : width n ≤ Z.card)
    (ht : X ×ˢ Y ×ˢ Z ⊆ T) :
    ∃ f : R0.Pt n → W, Function.Injective f ∧ ∀ b i, slot f b i ∈ T := by
  obtain ⟨f,hf,hp⟩ := fresh_lists ∅ (roleSet (n:=n) X Y Z) (by
    intro p
    rw [card_empty,zero_add]
    cases p with
    | row b i => rw [roleSet]; split <;> assumption
    | z i => exact hz)
  refine ⟨f,hf,?_⟩
  intro b i
  have h₁ := (hp (.row b i)).1
  have h₂ := (hp (.row b (R0.after i))).1
  have h₃ := (hp (.z i)).1
  apply ht
  have he := R0.alt hn i
  cases h : R0.side i <;> cases g : R0.side (R0.after i) <;>
    simp [slot,roleSet,h,g] at he h₁ h₂ h₃ ⊢ <;> exact ⟨by assumption,by assumption,h₃⟩

end Turaudit.Cubic
