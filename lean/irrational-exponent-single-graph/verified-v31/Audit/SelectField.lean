module

public import Audit.ListSelection
public import Audit.Subfield

/-! Field-valued version of §5.2, with all costs for the list step.
The hypotheses are local witnesses for one-element lists, linear
combinations, and scalar field laws. They make no global assumption
that an assignment preserves a complete field table. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Select
open Finset Local
open scoped Classical

variable {Ω R E : Type*} [Field R] [Fintype R] [Field E]
   {d b u p : ℕ} {Γ : Set (Ω → Prop)} {S : R → Finset E} {P : R → E → Ω → Prop}

structure Laws (Γ : Set (Ω → Prop)) (S : R → Finset E) (P : R → E → Ω → Prop)
    (d u : ℕ) : Prop where
  small : ∀ x, (S x).card ≤ d
  lists : Lists Γ S P
  linear : ∀ x y, ∀ a ∈ S x, ∀ z ∈ S y, ∀ i : ℕ, i ≤ d^4 →
    Witness Γ u (fun ω => P x a ω → P y z ω →
      a+i*z ∈ S (x+i*y) ∧ P (x+i*y) (a+i*z) ω)
  one : ∀ a ∈ S 1, Witness Γ u (fun ω => P 1 a ω → a=1)
  add : ∀ x y, ∀ a ∈ S x, ∀ z ∈ S y, ∀ c ∈ S (x+y),
    Witness Γ u (fun ω => P x a ω → P y z ω → P (x+y) c ω → c=a+z)
  mul : ∀ x y, ∀ a ∈ S x, ∀ z ∈ S y, ∀ c ∈ S (x*y),
    Witness Γ u (fun ω => P x a ω → P y z ω → P (x*y) c ω → c=a*z)

omit [Field R] [Fintype R] [Field E] in
theorem three {c : R → E} {Q : Prop}
    (h : Cons (Γ ∪ Set.range (fun x => P x (c x))) (max b (u+3)))
    (x y z : R) (hw : Witness Γ u
      (fun ω => P x (c x) ω → P y (c y) ω → P z (c z) ω → Q)) : Q := by
  obtain ⟨A,hA,ha,he⟩ := hw
  let B := insert (P x (c x)) (insert (P y (c y)) (insert (P z (c z)) A))
  have hB : ↑B ⊆ Γ ∪ Set.range (fun t => P t (c t)) := by
    simp only [B,coe_insert]
    exact Set.insert_subset (Or.inr ⟨_,rfl⟩)
      (Set.insert_subset (Or.inr ⟨_,rfl⟩)
        (Set.insert_subset (Or.inr ⟨_,rfl⟩) (hA.trans Set.subset_union_left)))
  have hb : B.card ≤ max b (u+3) := by
    have h₁ := card_insert_le (P z (c z)) A
    have h₂ := card_insert_le (P y (c y)) (insert (P z (c z)) A)
    have h₃ := card_insert_le (P x (c x)) (insert (P y (c y)) (insert (P z (c z)) A))
    unfold B;omega
  obtain ⟨ω,hω⟩ := h _ hB hb
  exact he ω (fun q hq => hω q (by simp [B,hq])) (hω _ (by simp [B]))
    (hω _ (by simp [B])) (hω _ (by simp [B]))

theorem select_field [CharP E p] (ι : R →+* E) (hp : d^4 < p)
    (hl : Laws Γ S P d u) (h : Cons Γ (budget d u (max b (u+3)))) :
    ∃ σ : R ≃+* R, (∀ x, ι (σ x) ∈ S x) ∧
      Cons (Γ ∪ Set.range (fun x => P x (ι (σ x)))) b := by
  obtain ⟨T,hT,hidx⟩ := integer_set E hp
  have hi : ∀ t : E, ∃ i : ℕ, t ∈ T → i ≤ d^4 ∧ (i:E)=t := by
    intro t
    by_cases ht : t ∈ T
    · obtain ⟨i,hi⟩ := hidx t ht
      exact ⟨i,fun _ => hi⟩
    exact ⟨0,fun he => (ht he).elim⟩
  choose i hi using hi
  let mix : E → R → R → R := fun t x y => x + (i t:R)*y
  have hC : Computes Γ S P T mix u := by
    intro x y a ha z hz t ht
    have hw := hl.linear x y a ha z hz (i t) (hi t ht).1
    rw [(hi t ht).2] at hw
    exact hw
  obtain ⟨c,hc,hΓ⟩ := finite_selection hl.small hl.lists hT hC h
  have h₁ : c 1 = 1 := by
    apply three hΓ 1 1 1
    obtain ⟨A,hA,ha,hω⟩ := hl.one _ (hc 1)
    exact ⟨A,hA,ha,fun ω ha hx _ _ => hω ω ha hx⟩
  have hadd : ∀ x y, c (x+y) = c x+c y :=
    fun x y => three hΓ x y (x+y) (hl.add x y _ (hc x) _ (hc y) _ (hc _))
  have hmul : ∀ x y, c (x*y) = c x*c y :=
    fun x y => three hΓ x y (x*y) (hl.mul x y _ (hc x) _ (hc y) _ (hc _))
  let f : R →+* E := RingHom.mk' (⟨⟨c,h₁⟩,hmul⟩ : R →* E) hadd
  obtain ⟨σ,hσ⟩ := automorphism ι f
  change ∀ x, ι (σ x) = c x at hσ
  refine ⟨σ,?_,?_⟩
  · simpa only [hσ] using hc
  · simp_rw [hσ]
    exact lower hΓ (le_max_left _ _)

end Turaudit.Select
