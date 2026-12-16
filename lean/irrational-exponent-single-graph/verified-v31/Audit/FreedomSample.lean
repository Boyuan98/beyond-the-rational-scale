module

public import Audit.FreedomIndex

/-! Sampling with prescribed pairwise exclusions. Each successive block is algebraically independent over all previous blocks and all common coefficients. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Freedom
open Finset
open scoped Classical
variable {D A K F Z : Type} [Field K] [Field F] [Algebra F K] [Fintype A] [Fintype D]
    {a : A → K}

def Supply (F : Type) [Field F] [Algebra F K] (P : Z → (D → K) → Prop) (B : Z → Z → Prop) :=
  ∀ (s : Finset K) (t : Finset Z), (∀ z∈t, ∃ y, P z y) →
    ∃ z y, P z y ∧ AlgebraicIndependent (span F s) y ∧ ∀ w∈t, ¬B z w ∧ ¬B w z

theorem sample {P : Z → (D → K) → Prop} {B : Z → Z → Prop}
    (h : Supply F P B) (ha : AlgebraicIndependent F a) (n : ℕ) :
    ∃ (x : Fin n → Z) (y : Fin n → D → K), (∀ i, P (x i) (y i)) ∧
      (∀ i j, B (x i) (x j) → i=j) ∧
      AlgebraicIndependent F (Sum.elim (Function.uncurry y) a) := by
  induction n with
  | zero =>
    refine ⟨Fin.elim0,Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i,?_⟩
    let g : (Fin 0 × D) ⊕ A → A := Sum.elim (fun t => Fin.elim0 t.1) id
    have hg : Function.Injective g := by
      rintro (i|j) (p|q) he
      · exact Fin.elim0 i.1
      · exact Fin.elim0 i.1
      · exact Fin.elim0 p.1
      exact congrArg Sum.inr (show j=q from he)
    have he : Sum.elim (Function.uncurry (Fin.elim0 : Fin 0 → D → K)) a = a ∘ g := by
      funext t
      rcases t with p|q
      · exact Fin.elim0 p.1
      rfl
    rw [he]
    exact ha.comp _ hg
  | succ n ih =>
    obtain ⟨x,y,hp,hb,hi⟩ := ih
    let v := Sum.elim (Function.uncurry y) a
    have ht : ∀ z∈vals x, ∃ w, P z w := by
      intro z hz
      obtain ⟨i,_,rfl⟩ := mem_image.mp hz
      exact ⟨_,hp i⟩
    obtain ⟨z,u,hz,hu,hA⟩ := h (vals v) (vals x) ht
    refine ⟨Fin.cons z x,Fin.cons u y,?_,?_,?_⟩
    · intro i
      cases i using Fin.cases
      · exact hz
      exact hp _
    · intro i j hB
      cases i using Fin.cases <;> cases j using Fin.cases
      · rfl
      · exact False.elim ((hA _ (mem_vals x _)).1 hB)
      · exact False.elim ((hA _ (mem_vals x _)).2 hB)
      exact congrArg Fin.succ (hb _ _ hB)
    apply prepend
    exact hi.sumElim_of_tower (S:=span F (vals v))
      (Set.range_subset_iff.mpr fun i => ⟨⟨_,mem F (mem_vals v i)⟩,rfl⟩) hu

end Turaudit.Freedom
