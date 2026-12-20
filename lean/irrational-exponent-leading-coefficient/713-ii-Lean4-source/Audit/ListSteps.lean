module

public import Audit.ListChoice

/-! §5.2. Quantified local consistency. Each candidate pair need only be
realised for each requested batch separately. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Select
open Finset Local
open scoped Classical

variable {R E Ω : Type*} {d u b J : ℕ} {Γ : Set (Ω → Prop)}
  {S : R → Finset E} {P : R → E → Ω → Prop}

def options (Γ : Set (Ω → Prop)) (S : R → Finset E) (P : R → E → Ω → Prop)
    (b : ℕ) (x : R) : Finset E :=
  (S x).filter fun a => Cons (insert (P x a) Γ) b

def pairs (Γ : Set (Ω → Prop)) (S : R → Finset E) (P : R → E → Ω → Prop)
    (b : ℕ) (x y : R) : Finset (E × E) :=
  (S x ×ˢ S y).filter fun ac => Cons (insert (P y ac.2) (insert (P x ac.1) Γ)) b

def Lists (Γ : Set (Ω → Prop)) (S : R → Finset E) (P : R → E → Ω → Prop) :=
  ∀ x, (fun ω => ∃ a : S x, P x a.val ω) ∈ Γ

theorem first_coords (hL : Lists Γ S P) (hS : ∀ x, (S x).card ≤ d)
    (x y : R) (hb : 1+d*J ≤ b) :
    options Γ S P b x ⊆ (pairs Γ S P J x y).image Prod.fst := by
  intro a ha
  obtain ⟨ha₁,ha₂⟩ := mem_filter.mp ha
  have hW := old (Set.mem_insert_of_mem (P x a) (hL y)) (show 0 < 1 by decide)
  have hc : Cons (insert (P x a) Γ) (1+Fintype.card (S y)*J) := by
    rw [Fintype.card_coe]
    exact lower ha₂ ((Nat.add_le_add_left (Nat.mul_le_mul_right J (hS y)) 1).trans hb)
  obtain ⟨z,hz⟩ := choose_branch (fun z : S y => P y z.val) hW hc
  exact mem_image.mpr ⟨(a,z.val),mem_filter.mpr
    ⟨mem_product.mpr ⟨ha₁,z.property⟩,hz⟩,rfl⟩

theorem unique_force (hL : Lists Γ S P) (hS : ∀ x, (S x).card ≤ d) {x y : R} {a c : E}
    (ha : a ∈ S x)
    (hu : ∀ z, (a,z) ∈ pairs Γ S P J x y → z=c) :
    Witness (insert (P x a) Γ) (1+d*J) (P y c) := by
  let Q := fun z : E => fun ω => P y z ω → z = c
  have hbad : ∀ z ∈ S y, Witness (insert (P x a) Γ) J (Q z) := by
    intro z hz
    by_cases h : z=c
    · exact ⟨∅,by simp,by simp,fun _ _ _ => h⟩
    have hf : ¬ Cons (insert (P y z) (insert (P x a) Γ)) J := by
      intro hc
      exact h (hu _ (mem_filter.mpr ⟨mem_product.mpr ⟨ha,hz⟩,hc⟩))
    obtain ⟨T,hT,ht,hh⟩ := failed_branch hf
    exact ⟨T,hT,ht,fun ω hω h' => (hh ω hω h').elim⟩
  obtain ⟨T,hT,ht,hω⟩ := join_witnesses _ _ hbad
  let L : Ω → Prop := fun ω => ∃ z : S y, P y z.val ω
  refine ⟨insert L T,?_,?_,?_⟩
  · rw [coe_insert]
    exact Set.insert_subset (Set.mem_insert_of_mem _ (hL y)) hT
  · apply (card_insert_le _ _).trans
    have hx := ht.trans (Nat.mul_le_mul_right J (hS y))
    omega
  · intro ω he
    obtain ⟨z,hz⟩ := he L (mem_insert_self _ _)
    have hh := hω ω (fun q hq => he q (mem_insert_of_mem hq)) z.val z.property hz
    rw [← hh]
    exact hz

variable [Field E]
def Computes (Γ : Set (Ω → Prop)) (S : R → Finset E) (P : R → E → Ω → Prop)
    (T : Finset E) (mix : E → R → R → R) (u : ℕ) :=
  ∀ x y, ∀ a ∈ S x, ∀ c ∈ S y, ∀ t ∈ T,
    Witness Γ u (fun ω => P x a ω → P y c ω →
      a+t*c ∈ S (mix t x y) ∧ P (mix t x y) (a+t*c) ω)

theorem project_options {T : Finset E} {mix : E → R → R → R}
    (hC : Computes Γ S P T mix u) {x y : R} {t : E} (ht : t ∈ T)
    (hb : b+u+2 ≤ J) :
    (pairs Γ S P J x y).image (projection t) ⊆ options Γ S P b (mix t x y) := by
  intro z hz
  obtain ⟨⟨a,c⟩,hac,rfl⟩ := mem_image.mp hz
  obtain ⟨hm,hco⟩ := mem_filter.mp hac
  obtain ⟨ha,hc⟩ := mem_product.mp hm
  obtain ⟨W,hW,hw,hp⟩ := hC x y a ha c hc t ht
  have hrun : ∀ V : Finset (Ω → Prop), ↑V ⊆ Γ → V.card ≤ b →
      ∃ ω, Holds ω V ∧ a+t*c ∈ S (mix t x y) ∧ P (mix t x y) (a+t*c) ω := by
    intro V hV hv
    let Y := insert (P y c) (insert (P x a) (V ∪ W))
    have hsub : ↑Y ⊆ insert (P y c) (insert (P x a) Γ) := by
      simp only [Y,coe_insert,coe_union]
      exact Set.insert_subset_insert (Set.insert_subset_insert (Set.union_subset hV hW))
    have hcard : Y.card ≤ J := by
      have h₀ := card_union_le V W
      have h₁ := card_insert_le (P x a) (V ∪ W)
      have h₂ := card_insert_le (P y c) (insert (P x a) (V ∪ W))
      unfold Y;omega
    obtain ⟨ω,hω⟩ := hco Y hsub hcard
    refine ⟨ω,fun q hq => hω q (by simp [Y,hq]),hp ω (fun q hq => hω q (by simp [Y,hq]))
      (hω _ (by simp [Y])) (hω _ (by simp [Y]))⟩
  obtain ⟨_,_,he,-⟩ := hrun ∅ (by simp) (by simp)
  apply mem_filter.mpr
  refine ⟨he,?_⟩
  let Q := P (mix t x y) (a+t*c)
  intro V hV hv
  have hsub : ↑(V.erase Q) ⊆ Γ := by
    intro q hq
    obtain ⟨hne,hq'⟩ := mem_erase.mp hq
    exact (Set.mem_insert_iff.mp (hV hq')).resolve_left hne
  obtain ⟨ω,hω,-,hP⟩ := hrun _ hsub (card_erase_le.trans hv)
  refine ⟨ω,?_⟩
  intro q hq
  by_cases hh : q=Q
  · exact hh.symm ▸ hP
  exact hω _ (mem_erase.mpr ⟨hh,hq⟩)

end Turaudit.Select
