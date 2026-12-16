module

public import Audit.FiniteColours
public import Audit.ZeroBound

/-! Colour seven roles in one ambient vertex type. All blocking set
members other than the step's own witness must be blue. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Low
open Finset Pairing SimpleGraph
open scoped Classical
variable {W : Type*} {n K : ℕ} {G : SimpleGraph W}

abbrev Job := Option Bool ⊕ Option (Option Bool)
abbrev Tint := Option Job
abbrev Frame (W : Type*) := Option Bool → W
abbrev Move (W : Type*) := Step W W

theorem colours : Fintype.card Tint = 8 := by simp [Tint,Job]

def point (e : Move W) : Option Bool → W
  | some a => e.r a
  | none => e.z

def column (A : Frame W) (e : Move W) : Option (Option Bool) → W
  | some a => A a
  | none => e.w

def assign (A : Frame W) (e : Move W) : Job → W := Sum.elim (point e) (column A e)

def ends (e : Move W) : Fin 3 → W := ![e.r false,e.r true,e.z]

def shade (A : Frame W) (e : Move W) (x : W) : Tint :=
  if h : ∃ j, assign A e j = x then some h.choose else none

def red (χ : W → Tint) (w : W) := χ w ≠ none

def shading (hn : R0.Legal n) (G : SimpleGraph W) (K : ℕ) (A : Frame W)
    (e : Move W) (χ : W → Tint) : Prop :=
  (∀ j, χ (assign A e j) = some j) ∧
    ∃ B, Stops (Glue.small hn) G K (ends e) B ∧ ∀ w ∈ B, red χ w → w=e.w

theorem point_out {e : Move W} {B : Finset W} (h : ∀ i, ends e i ∉ B) (b : Option Bool) :
    point e b ∉ B := by
  rcases b with _|(_|_)
  · exact h 2
  · exact h 0
  · exact h 1

theorem force_shade (hn : R0.Legal n) {e : Move W} {A : Frame W} {B : Finset W}
    (hb : Stops (Glue.small hn) G K (ends e) B) (ha : ∀ a, A a ∉ B)
    (hi : Function.Injective (assign A e)) :
    FinCount.localRequest (shading hn G K A e) (K+7) := by
  let R := univ.image (assign A e)
  have hr : R.card ≤ 7 := card_image_le.trans (by simp [Job])
  refine ⟨B ∪ R,shade A e,(card_union_le _ _).trans (Nat.add_le_add hb.size hr),?_⟩
  intro χ hc
  refine ⟨?_,B,hb,?_⟩
  · intro j
    have hx : ∃ k, assign A e k=assign A e j := ⟨j,rfl⟩
    rw [hc _ (mem_union_right _ (mem_image_of_mem _ (mem_univ j))),
      shade,dite_eq_left hx,hi hx.choose_spec]
  · intro w hw hred
    have hh : ∃ j, assign A e j=w := by
      by_contra hn'
      exact hred ((hc w (mem_union_left _ hw)).trans (by rw [shade,dite_eq_right hn']))
    obtain ⟨j,rfl⟩ := hh
    rcases j with (b|(_|a))
    · exact False.elim (point_out hb.out b hw)
    · rfl
    · exact False.elim (ha a hw)

theorem colour_steps [Fintype W] (hn : R0.Legal n) (G : SimpleGraph W)
    (K : ℕ) (A : Frame W) (T : Finset (Move W))
    (ht : ∀ e ∈ T, Function.Injective (assign A e) ∧
      ∃ B, Stops (Glue.small hn) G K (ends e) B ∧ ∀ a, A a ∉ B) :
    ∃ χ : W → Tint, T.card ≤ (T.filter fun e => shading hn G K A e χ).card * 8^(K+7) := by
  rw [← colours]
  apply FinCount.colour
  intro e he
  obtain ⟨hi,B,hb,ha⟩ := ht e he
  exact force_shade hn hb ha hi

end Turaudit.Low
