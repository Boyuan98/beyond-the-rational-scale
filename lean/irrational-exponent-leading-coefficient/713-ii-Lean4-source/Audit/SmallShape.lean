module

public import Audit.SmallCosts
public import Audit.StepColour

/-! One representative for each ordered triple on fixed base lines. Prescribing the witness allows at most D choices at each base. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Small
open Finset SimpleGraph Pairing Filter PowScale Real Topology
open scoped Classical
variable {W E : Type*} {S T : Finset E} {p : E → Twin W} {q Q n m : ℕ}
    {A : Option Bool → W} {v : W} {b : Bool} {s : W × W} {ρ : ℝ}
variable {L : Finset (Single W)} {U : Finset (Twin W)} {D B R H K F g : ℕ} {k : Bool}
variable {a : Option Bool} {P : Finset (Single W)} {u t : Single W}

abbrev Slot := Option Bool
def row (b : Bool) (e : Single W) := e.r b
def axis (a : Slot) (e : Single W) := Low.point e a
def joint (b : Bool) (e : Single W) := (e.z,e.r b)
def across (e : Single W) := (e.r false,e.r true)

structure Shape (L : Finset (Single W)) (D : ℕ) : Prop where
  unique : ∀ e ∈ L, ∀ f ∈ L, e.z=f.z → e.r=f.r → e=f
  choices : ∀ (w : W) (a : Slot), ∃ A : Finset W, A.card ≤ D ∧
    ∀ e ∈ L, e.w=w → axis a e ∈ A
  pos : 0<D

theorem Shape.sub (h : Shape L D) (hs : P ⊆ L) : Shape P D := by
  refine ⟨fun _ he _ hf => h.unique _ (hs he) _ (hs hf),?_,h.pos⟩
  intro w a
  obtain ⟨A,ha,hc⟩ := h.choices w a
  exact ⟨A,ha,fun _ he => hc _ (hs he)⟩

theorem Shape.eq (h : Shape L D) (hu : u ∈ L) (ht : t ∈ L) (hz : u.z=t.z)
    (hp : u.r b=t.r b) (hq : u.r (!b)=t.r (!b)) : u=t :=
  h.unique _ hu _ ht hz (both hp hq)

theorem Shape.by_wit (h : Shape L D) (w : W) (a : Slot) (x : W) :
    (L.filter (fun e => e.w=w ∧ axis a e=x)).card ≤ D^2 := by
  have aux (f g : Slot) (hfg : ∀ u t : Single W, axis a u=axis a t →
      axis f u=axis f t → axis g u=axis g t → u.z=t.z ∧ u.r=t.r) :
      (L.filter (fun e => e.w=w ∧ axis a e=x)).card ≤ D^2 := by
    obtain ⟨A,ha,hc⟩ := h.choices w f
    obtain ⟨B,hb,hd⟩ := h.choices w g
    have hh : (A ×ˢ B).card ≤ D^2 := by rw [card_product,sq];exact Nat.mul_le_mul ha hb
    apply le_trans _ hh
    apply card_le_card_of_injOn (fun e => (axis f e,axis g e))
    · intro e he
      obtain ⟨he,hw,_⟩ := mem_filter.mp he
      exact mem_product.mpr ⟨hc e he hw,hd e he hw⟩
    · intro u hu t ht he
      obtain ⟨hu,_,hu'⟩ := mem_filter.mp hu
      obtain ⟨ht,_,ht'⟩ := mem_filter.mp ht
      obtain ⟨hx,hy⟩ := Prod.mk.inj he
      obtain ⟨hz,hr⟩ := hfg u t (hu'.trans ht'.symm) hx hy
      exact h.unique _ hu _ ht hz hr
  cases a with
  | none => exact aux (some false) (some true) fun _ _ hz h₁ h₂ => ⟨hz,both (b:=false) h₁ h₂⟩
  | some b => exact aux none (some (!b)) fun _ _ h₁ hz h₂ => ⟨hz,both (b:=b) h₁ h₂⟩

end Turaudit.Small
