module

public import Audit.WordDetermine

/-! Put unit weights on the auxiliary edges for a fixed word. Their five path labels and two opposite coordinates have bounded multiplicity at each state. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Transport
open SimpleGraph Finset Boards Wire
open scoped Classical
variable {W : Type*} [Fintype W] {G : SimpleGraph W} {q K m : ℕ}
    {s : UnitScale} {T : Tables s G q} {i : Bool} {x y z a b : W}
variable {w : Spell W} {p r : Track W}
variable {e f : Arrow W} {S R : Finset (Arrow W)}
variable {N b₀ ρ : ℝ}

def atSide (b : Bool) (e : Arrow W) := e.state b

def net (W : Type*) : Darts.Table (Node W) (Arrow W) W W :=
  ⟨atSide,label,tag,fun _ => 1⟩

def Family (T : Tables s G q) (i : Bool) (w : Spell W) (S : Finset (Arrow W)) :=
  ∀ e ∈ S, Fits T i w e

theorem Family.sub (h : Family T i w S) (hs : R ⊆ S) : Family T i w R :=
  fun e he => h e (hs he)

theorem Family.states (h : Family T i w S) (b : Bool) :
    (S.image (atSide b)).card ≤ (T.indices (sourceSide b)).card^2 := by
  let A := Fintype.piFinset fun _ : Bool => T.indices (sourceSide b)
  have he : S.image (atSide b) ⊆ A := by
    intro a ha
    obtain ⟨e,he,rfl⟩ := mem_image.mp ha
    exact Fintype.mem_piFinset.mpr ((h e he).slot b)
  exact (card_le_card he).trans (by simp [A,Fintype.card_piFinset,sq])

theorem slots {E J : Type*} [Fintype J] {S : Finset E} (P : J → E → Prop)
    (hs : ∀ e ∈ S, ∃ j, P j e) (hi : ∀ j, ∀ e ∈ S, ∀ f ∈ S, P j e → P j f → e=f) :
    S.card ≤ Fintype.card J := by
  by_cases hj : Nonempty J
  · choose! j hj' using hs
    rw [← card_univ]
    apply card_le_card_of_injOn j (fun _ _ => mem_univ _)
    exact fun e he f hf h => hi (j f) e he f hf (h ▸ hj' e he) (hj' f hf)
  · have hu : S=∅ := eq_empty_iff_forall_notMem.mpr fun e he =>
      hj ⟨Classical.choose (hs e he)⟩
    simp [hu]

theorem Family.path_count (h : Family T i w S) (b : Bool) (a : Node W) (z : W) :
    (S.filter fun e => atSide b e=a ∧ z ∈ label e).card ≤ 5 := by
  apply le_trans _ (show Fintype.card (Fin 5) ≤ 5 by simp)
  apply slots (fun j e => e.path j=z)
  · exact fun _ he => label_mem.mp (mem_filter.mp he).2.2
  intro j e he f hf h₁ h₂
  obtain ⟨he,he',_⟩ := mem_filter.mp he
  obtain ⟨hf,hf',_⟩ := mem_filter.mp hf
  exact (h e he).by_label (h f hf) (j:=b) (he'.trans hf'.symm) (h₁.trans h₂.symm)

theorem Family.tag_count (h : Family T i w S) (b : Bool) (a : Node W) (z : W) :
    (S.filter fun e => atSide b e=a ∧ z ∈ tag (atSide (!b) e)).card ≤ 2 := by
  apply le_trans _ (show Fintype.card Bool ≤ 2 by simp)
  apply slots (fun j e => e.state (!b) j=z)
  · exact fun _ he => tag_mem.mp (mem_filter.mp he).2.2
  intro j e he f hf h₁ h₂
  obtain ⟨he,he',_⟩ := mem_filter.mp he
  obtain ⟨hf,hf',_⟩ := mem_filter.mp hf
  exact (h e he).by_tag (h f hf) (j:=b) (he'.trans hf'.symm) (b:=j) (h₁.trans h₂.symm)

end Turaudit.Transport
