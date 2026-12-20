module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Union
public import Mathlib.Tactic.Linarith

/-! Adaptive avoidance after the private choices are fixed. Common roots,
frame vertices, prescribed endpoints and shared colours must be handled
separately. A footprint contains only the new vertices. -/
@[expose] public section
set_option autoImplicit false
namespace Turaudit.Fresh
open Finset

variable {ι X V Y : Type*}

theorem choose_disjoint [Nonempty X] (I : Finset ι) (reserved : Finset V)
    (good : ι → X → Prop) (foot : ι → X → Finset V) (r K : ℕ)
    (budget : reserved.card + I.card * r ≤ K)
    (supply : ∀ i ∈ I, ∀ S : Finset V, S.card ≤ K →
      ∃ x : X, good i x ∧ (foot i x).card ≤ r ∧ Disjoint (foot i x) S) :
    ∃ g : ι → X, (∀ i ∈ I, good i (g i) ∧ (foot i (g i)).card ≤ r ∧
      Disjoint (foot i (g i)) reserved) ∧
      ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (foot i (g i)) (foot j (g j)) := by
  classical
  induction I using Finset.induction_on with
  | empty => exact ⟨fun _ => Classical.arbitrary X,by simp⟩
  | @insert i I hi ih =>
    rw [card_insert_of_notMem hi,Nat.add_mul,one_mul] at budget
    obtain ⟨g,hg,hdis⟩ := ih (by omega) (fun j hj => supply j (mem_insert_of_mem hj))
    let fs := fun j => foot j (g j)
    let used := I.biUnion fs
    have hcard : used.card ≤ I.card * r := by
      refine card_biUnion_le.trans ?_
      simpa using (Finset.sum_le_sum (s := I) (f := fun j => (fs j).card)
        (g := fun _ => r) (fun j hj => (hg j hj).2.1))
    have hbound : (reserved ∪ used).card ≤ K :=
      (card_union_le _ _).trans (by omega)
    obtain ⟨x,hx,hr,hx'⟩ := supply i (mem_insert_self _ _) (reserved ∪ used) hbound
    obtain ⟨hres,hnew⟩ := Finset.disjoint_union_right.mp hx'
    have hsep : ∀ j ∈ I, Disjoint (foot i x) (foot j (g j)) := by
      intro j hj
      apply hnew.mono_right
      intro v hv
      exact mem_biUnion.mpr ⟨j,hj,hv⟩
    let g' := Function.update g i x
    have hg' : ∀ j ∈ I, g' j = g j := fun j hj =>
      Function.update_of_ne (by intro h; exact hi (h ▸ hj)) _ _
    have he : g' i = x := Function.update_self _ _ _
    refine ⟨g',?_,?_⟩
    · intro j hj
      rcases mem_insert.mp hj with rfl|hj
      · rw [he]; exact ⟨hx,hr,hres⟩
      rw [hg' _ hj]
      exact hg _ hj
    · intro j hj l hl hne
      rcases mem_insert.mp hj with ej|hj' <;> rcases mem_insert.mp hl with el|hl'
      · exact False.elim (hne (ej.trans el.symm))
      · rw [ej,he,hg' l hl']; exact hsep l hl'
      · rw [el,hg' j hj',he]; exact (hsep _ hj').symm
      · rw [hg' j hj',hg' l hl']; exact hdis _ hj' _ hl' hne

/-- Two certificates at one root may overlap. Comparison with one third
certificate, fresh for both, suffices. -/
theorem independent {valid : X → Prop} (foot : X → Finset V) (value : X → Y)
    (r : ℕ) (size : ∀ x, valid x → (foot x).card ≤ r)
    (supply : ∀ S : Finset V, S.card ≤ 2*r → ∃ z, valid z ∧ Disjoint (foot z) S)
    (merge : ∀ x y, valid x → valid y → Disjoint (foot x) (foot y) → value x = value y)
    {x y : X} (hx : valid x) (hy : valid y) : value x = value y := by
  classical
  obtain ⟨z,hz,hfresh⟩ := supply (foot x ∪ foot y)
    ((card_union_le _ _).trans (by have := size x hx; have := size y hy; omega))
  obtain ⟨h₁,h₂⟩ := Finset.disjoint_union_right.mp hfresh
  exact (merge z x hz hx h₁).symm.trans (merge z y hz hy h₂)

/-- Same-root merging does not imply distinct-root injectivity. The latter
requires one joint realization at the two different roots. -/
theorem roots_injective {valid : ι → X → Prop} (value : ι → X → Y) (ans : ι → Y)
    (agree : ∀ i x, valid i x → value i x = ans i)
    (joint : ∀ i j, i ≠ j → ∃ x y, valid i x ∧ valid j y ∧ value i x ≠ value j y) :
    Function.Injective ans := by
  intro i j he
  by_contra hij
  obtain ⟨x,y,hx,hy,hne⟩ := joint i j hij
  exact hne ((agree i x hx).trans (he.trans (agree j y hy).symm))

/-- The two point certificates in a line certificate may be reused only
as specified. One of them witnesses a given incident point. -/
theorem incident {P L CP CL YP YL : Type*} (Vₚ : P → CP → Prop) (Vₗ : L → CL → Prop)
    (pval : P → CP → YP) (lval : L → CL → YL) (pa : P → YP) (la : L → YL)
    (I : P → L → Prop) (J : YP → YL → Prop)
    (pc : ∀ p x, Vₚ p x → pval p x = pa p) (lc : ∀ l y, Vₗ l y → lval l y = la l)
    (in_tree : ∀ p l, I p l → ∃ x y, Vₚ p x ∧ Vₗ l y ∧ J (pval p x) (lval l y)) :
    ∀ p l, I p l → J (pa p) (la l) := by
  intro p l h
  obtain ⟨x,y,hx,hy,hi⟩ := in_tree p l h
  rwa [pc p x hx, lc l y hy] at hi

end Turaudit.Fresh
