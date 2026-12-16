module

public import Audit.LocalTracks

/-! Pointwise field facts for bounded finite sums, products and iterates, uniform over assignments. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Local
open Finset Symbols
open scoped Classical
variable {Ω : Type*} {Γ : Set (Ω → Prop)} {u v b : ℕ}
    {L : Type} [Field L] {K : Ω → Type} [∀ ω, Field (K ω)]
    {θ : ∀ ω, L → K ω} {σ : ∀ ω, K ω ≃+* K ω}

variable (g : Fields Γ θ)

include g in
theorem Fields.sum {I : Type*} (S : Finset I) (f : I → L) :
    Witness Γ (1+S.card) (fun ω => θ ω (∑ i∈S, f i)=∑ i∈S, θ ω (f i)) := by
  induction S using Finset.induction_on with
  | empty => simpa using g.zero
  | @insert x s hx ih =>
    rw [card_insert_of_notMem hx,←Nat.add_assoc]
    apply (ih.both (g.add (f x) (∑ i∈s,f i))).map
    intro ω h
    rw [sum_insert hx,sum_insert hx,h.2,h.1]

include g in
theorem Fields.prod {I : Type*} (S : Finset I) (f : I → L) :
    Witness Γ (1+S.card) (fun ω => θ ω (∏ i∈S, f i)=∏ i∈S, θ ω (f i)) := by
  induction S using Finset.induction_on with
  | empty => simpa using g.one
  | @insert x s hx ih =>
    rw [card_insert_of_notMem hx,←Nat.add_assoc]
    apply (ih.both (g.mul (f x) (∏ i∈s,f i))).map
    intro ω h
    rw [prod_insert hx,prod_insert hx,h.2,h.1]

theorem iterate {e : L ≃+* L} (h : ∀ x, Tracks Γ θ σ 1 x (e x))
    (x : L) (n : ℕ) :
    Witness Γ n (fun ω => θ ω ((e^n) x)=(σ ω^n) (θ ω x)) := by
  induction n with
  | zero => exact Witness.free fun _ => by rw [pow_zero,pow_zero];rfl
  | succ n ih =>
    apply (ih.both (show Witness Γ 1 _ from h ((e^n) x))).map
    intro ω hw
    rw [pow_succ',pow_succ']
    exact hw.2.symm.trans (congrArg (σ ω) hw.1)

end Turaudit.Local
