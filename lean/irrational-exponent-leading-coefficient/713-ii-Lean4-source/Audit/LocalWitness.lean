module

public import Audit.Consistency
public import Audit.SymbolFacts

/-! Explicit witness calculus for arbitrary spaces of assignments. No fixed ambient field or model is needed when joining the witnesses. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Local
open Finset Symbols
open scoped Classical
variable {Ω I : Type*} {Γ : Set (Ω → Prop)} {u v b : ℕ}
    {P Q : Ω → Prop}

theorem Witness.weaken (h : Witness Γ u P) (hu : u≤v) : Witness Γ v P := by
  obtain ⟨T,hT,hc,h⟩ := h
  exact ⟨T,hT,hc.trans hu,h⟩

theorem Witness.extend (h : Witness Γ u P) {Δ : Set (Ω → Prop)} (hs : Γ ⊆ Δ) :
    Witness Δ u P := by
  obtain ⟨T,hT,hc,h⟩ := h
  exact ⟨T,hT.trans hs,hc,h⟩

theorem Witness.map (h : Witness Γ u P) (f : ∀ ω, P ω → Q ω) : Witness Γ u Q := by
  obtain ⟨T,hT,hc,h⟩ := h
  exact ⟨T,hT,hc,fun ω hh => f ω (h ω hh)⟩

theorem Witness.free (h : ∀ ω, P ω) : Witness Γ u P :=
  ⟨∅,by simp,by simp,fun ω _ => h ω⟩

theorem Witness.both (h : Witness Γ u P) (k : Witness Γ v Q) :
    Witness Γ (u+v) (fun ω => P ω ∧ Q ω) := by
  obtain ⟨S,hS,hs,h⟩ := h
  obtain ⟨T,hT,ht,k⟩ := k
  exact ⟨S∪T,by simpa using Set.union_subset hS hT,
    (card_union_le _ _).trans (Nat.add_le_add hs ht),
    fun ω hω => ⟨h ω (fun x hx => hω x (mem_union_left _ hx)),
      k ω (fun x hx => hω x (mem_union_right _ hx))⟩⟩

theorem Witness.each [Fintype I] {A : I → Ω → Prop} (h : ∀ i, Witness Γ u (A i)) :
    Witness Γ (Fintype.card I*u) (fun ω => ∀ i, A i ω) := by
  have he := join_witnesses univ A (fun i _ => h i)
  simpa only [card_univ,mem_univ,forall_const] using he

theorem Witness.realize (h : Witness Γ u P) (hc : Cons Γ b) (hu : u≤b) :
    ∃ ω, P ω := by
  obtain ⟨T,hT,ht,h⟩ := h
  obtain ⟨ω,hω⟩ := hc T hT (ht.trans hu)
  exact ⟨ω,h ω hω⟩

theorem Witness.impossible (h : Witness Γ u P) (hc : Cons Γ b) (hu : u≤b)
    (he : ∀ ω, ¬ P ω) : False := by
  obtain ⟨ω,hω⟩ := h.realize hc hu
  exact he ω hω

theorem Cons.reduce (h : Cons Γ b) (hu : u≤b) : Cons Γ u := lower h hu

end Turaudit.Local
