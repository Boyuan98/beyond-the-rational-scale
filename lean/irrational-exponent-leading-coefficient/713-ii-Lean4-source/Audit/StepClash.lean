module

public import Audit.StepRules

/-! Count all three coincidences against the unpaired steps. Fix the first step throughout, leaving at most p² or Kp choices for the second. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Steps
open Finset SimpleGraph Pairing Cubic Rect High
open scoped Classical
variable {W : Type*} {S : Finset (Step W)} {e f : Edge W W} {b : Bool}

def first (e : Edge W W) := part e false

theorem recover (h : first e=first f) (hw : e.wit true=f.wit true)
    (hr : ∀ a, e.row a true=f.row a true) : e=f := by
  have hp := congrArg Step.q h
  have hc := congrArg Step.c h
  have h₂ : part e true = part f true := by
    change Step.mk (pole e) (e.wit true) e.c (e.row false true) (e.row true true) =
      Step.mk (pole f) (f.wit true) f.c (f.row false true) (f.row true true)
    change pole e=pole f at hp
    change e.c=f.c at hc
    rw [hp,hw,hc,hr,hr]
  exact (link_read e).symm.trans ((congrArg link (Prod.ext h h₂)).trans (link_read f))

variable [Fintype W] {D : Board W W} {K : ℕ}

theorem repeated_wit (hl : ∀ e ∈ raw S, Legal D e) :
    ((raw S).filter fun e => e.wit false=e.wit true).card ≤ S.card*D.p^2 := by
  apply FinCount.upper (f:=first) (fun _ he => mem_raw.mp (mem_filter.mp he).1 false)
  intro u _
  let V := fun b => short D u.i (base u.q b)
  apply le_trans _ (show (V false ×ˢ V true).card ≤ D.p^2 by
    rw [card_product,sq]
    exact Nat.mul_le_mul (short_le _ _ _) (short_le _ _ _))
  apply card_le_card_of_injOn (fun e => (e.row false true,e.row true true))
  · intro e he
    obtain ⟨h,rfl⟩ := FinCount.mem.mp he
    obtain ⟨h,hw⟩ := mem_filter.mp h
    have hh (b : Bool) : e.row b true ∈ short D (e.wit false) (e.base b) := by
      rw [hw]
      exact (hl _ h).through b true
    exact mem_product.mpr ⟨hh false,hh true⟩
  · intro e he f hf h
    obtain ⟨hx,h₁⟩ := FinCount.mem.mp he
    obtain ⟨hy,h₂⟩ := FinCount.mem.mp hf
    have heq := h₁.trans h₂.symm
    refine recover heq ?_ ?_
    · rw [← (mem_filter.mp hx).2,← (mem_filter.mp hy).2]
      exact congrArg Step.i heq
    · rintro (_|_)
      · exact (Prod.mk.inj h).1
      · exact (Prod.mk.inj h).2

theorem repeated_row (hl : ∀ e ∈ raw S, Legal D e) (hc : ∀ u ∈ S, Narrow D K u) (a : Bool) :
    ((raw S).filter fun e => e.row a false=e.row a true).card ≤ S.card*(K*D.p) := by
  apply FinCount.upper (f:=first) (fun _ he => mem_raw.mp (mem_filter.mp he).1 false)
  intro u hu
  let V := D.N u.q.v ∩ D.N (row u a) ∩ D.N u.q.z
  let Q := choices V (fun i => short D i (base u.q (!a)))
  have hv : V.card ≤ K := hc _ hu (some a) none (by simp)
  apply le_trans _ (show Q.card ≤ K*D.p from (choices_le (fun _ _ => short_le _ _ _)).trans
    (Nat.mul_le_mul_right _ hv))
  apply card_le_card_of_injOn (fun e => (e.wit true,e.row (!a) true))
  · intro e he
    obtain ⟨h,he⟩ := FinCount.mem.mp he
    obtain ⟨h,hr⟩ := mem_filter.mp h
    have hh := hl _ h
    have hr' : row u a=e.row a true := by rw [← he,first,row_part,hr]
    apply mem_choices.mpr
    unfold V
    rw [hr',← he,first,part,base_part]
    exact ⟨mem_inter.mpr ⟨mem_inter.mpr ⟨hh.wit true,hh.on.rw a true⟩,hh.on.zw true⟩,
      hh.through _ _⟩
  · intro e he f hf h
    obtain ⟨hx,h₁⟩ := FinCount.mem.mp he
    obtain ⟨hy,h₂⟩ := FinCount.mem.mp hf
    have heq := h₁.trans h₂.symm
    apply recover heq (Prod.mk.inj h).1
    have hh : e.row a true=f.row a true := by
      rw [← (mem_filter.mp hx).2,← (mem_filter.mp hy).2,← row_part,← row_part]
      exact congrArg (fun u => row u a) heq
    have ho := (Prod.mk.inj h).2
    intro j
    cases a <;> cases j <;> first | exact hh | exact ho

end Turaudit.Steps
