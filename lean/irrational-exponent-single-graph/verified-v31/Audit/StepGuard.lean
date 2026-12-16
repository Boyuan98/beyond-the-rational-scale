module

public import Audit.StepRules

/-! Promote a single colouring of the steps to the actual guarded pair family. The identity folding of the two sides is injective exactly where it is used. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Steps
open Finset SimpleGraph Pairing Cubic Rect High
open scoped Classical
variable {W : Type*} {D : Board W W} {S : Finset (Step W)} {G : SimpleGraph W}
    {e : Edge W W} {n K : ℕ} {hn : R0.Legal n} {C : Paint W W} {red : W → Prop}

def fold : W ⊕ W → W := Sum.elim id id

structure Shield (hn : R0.Legal n) (G : SimpleGraph W) (K : ℕ) (C : Paint W W)
    (red : W → Prop) (u : Step W) : Prop where
  row : ∀ a, C.row (segment u a)=a
  paint_p : ∀ a, C.col (point u a)=which a
  w : C.col u.i=.witness
  red_r : ∀ a, red (segment u a)
  red_p : ∀ a, red (point u a)
  red_w : red u.i
  stop : ∃ A, Stops (Glue.small hn) G K (vec (triple u)) A ∧ ∀ w ∈ A, red w → w=u.i

theorem point_part (e : Edge W W) (a : Option Bool) (b : Bool) :
    point (part e b) a=bases e a := by
  rcases a with _|a
  · rfl
  · exact base_part _ _

theorem inj_bit {f : Bool → W} (h : f false≠f true) : Function.Injective f := by
  rintro (_|_) (_|_) he <;> first | rfl | exact False.elim (h he) | exact False.elim (h he.symm)

theorem shielded (h : ∀ u ∈ S, Shield hn G K C red u) (he : e ∈ retained S) :
    Painted C e ∧ Red fold red e ∧ Guard hn G K fold red e := by
  obtain ⟨he,h₀,h₁,h₂⟩ := mem_filter.mp he
  have hs (b : Bool) := h _ (mem_raw.mp he b)
  refine ⟨⟨(hs false).row none,?_,?_,fun b => (hs b).w,?_,inj_bit h₀⟩,
    ⟨(hs false).red_r none,?_,?_,fun b => (hs b).red_w⟩,(hs false).stop⟩
  · intro a b
    rw [← row_part]
    exact (hs b).row (some a)
  · intro a
    rw [← point_part e a false]
    exact (hs false).paint_p a
  · rintro (_|_)
    · exact inj_bit h₁
    · exact inj_bit h₂
  · intro a b
    rw [← row_part]
    exact (hs b).red_r (some a)
  · intro a
    rw [← point_part e a false]
    exact (hs false).red_p a

variable [Fintype W]

theorem panel {T : Finset (Edge W W)} (hg : Inside G (tableOf D)) (h : ∀ e ∈ T, Legal D e) :
    Panel D.N G fold T := by
  have hr {x : W} (hx : Used T (.inl x)) : x ∈ rows (tableOf D) := by
    cases hx with
    | row he a b => exact Rect.row _ ((h _ he).on.rw a b)
    | z he => exact Rect.row _ (h _ he).on.zc
  have hp {i : W} (hi : Used T (.inr i)) : i ∈ rows (rev (tableOf D)) := by
    cases hi with
    | base he a =>
      rcases a with _|a
      · exact Rect.row _ (h _ he).on.zc
      · exact Rect.row _ ((h _ he).on.rb a false)
    | wit he b => exact Rect.row _ ((h _ he).on.zw b)
  refine ⟨?_,fun x i hi => hg.adj _ _ hi⟩
  rintro (x|i) (y|j) h₁ h₂ he
  · exact congrArg Sum.inl (show x=y from he)
  · exact False.elim (Finset.disjoint_left.mp hg.apart (hr h₁) ((show x=j from he).symm ▸ hp h₂))
  · exact False.elim (Finset.disjoint_left.mp hg.apart (hr h₂) ((show i=y from he) ▸ hp h₁))
  · exact congrArg Sum.inr (show i=j from he)

theorem guarded (hg : Inside G (tableOf D)) (hl : ∀ e ∈ retained S, Legal D e)
    (h : ∀ u ∈ S, Shield hn G K C red u) :
    Guarded D (retained S) G K (n+1) :=
  ⟨n,hn,rfl,fold,C,red,panel hg hl,fun _ he => shielded h he⟩

end Turaudit.Steps
