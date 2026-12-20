module

public import Audit.PairLimits

/-! §14.5. One encoding for a prescribed common row or either prescribed
coordinate at the opposite state. Each encoding uses the four successive
bounds S, p, S, p. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Pairing
open Finset
open scoped Classical
variable {X I : Type*} (D : Board X I)

def tiny (S : ℕ) (v x y : X) :=
  let V := D.N v ∩ D.N x ∩ D.N y
  if V.card ≤ S then V else ∅

theorem tiny_le (S : ℕ) (v x y : X) : (tiny D S v x y).card ≤ S := by
  unfold tiny
  dsimp only
  split
  · assumption
  · simp

def target (a : Slot) (next : Bool) (e : Edge X I) :=
  if next then e.row (!a.1) a.2 else e.z

def costs (S : ℕ) (e : Edge X I) : Prop :=
  ∀ (a : Slot) (next : Bool),
    (D.N e.v ∩ D.N (e.row a.1 a.2) ∩ D.N (target a next e)).card ≤ S

def rowCode (a : Slot) (next : Bool) (e : Edge X I) :=
  (e.wit a.2,target a (!next) e,e.wit (!a.2),e.row (!a.1) (!a.2))

theorem state_eq {e f : Edge X I} {b : Bool} (hs : state b e = state b f) :
    e.v=f.v ∧ e.base=f.base ∧ e.c=f.c ∧ e.row b=f.row b := by
  simp only [state,Prod.mk.injEq] at hs
  obtain ⟨hv,h₀,h₁,hc,hx,hy⟩ := hs
  exact ⟨hv,both (b:=false) h₀ h₁,hc,both (b:=false) hx hy⟩

theorem rowCode_inj {a : Slot} {next : Bool} {e f : Edge X I}
    (hs : state a.1 e = state a.1 f) (ht : target a next e = target a next f)
    (hr : rowCode a next e = rowCode a next f) : e=f := by
  simp only [rowCode,Prod.mk.injEq] at hr
  obtain ⟨hi,hq,hj,hy⟩ := hr
  apply code_unique (a:=a) hs hi
  cases next <;> simp [target] at ht hq <;> simp only [localCode,hj,hq,ht,hy]

variable [Fintype X]

theorem tiny_mem {e : Edge X I} {S : ℕ} (he : Legal D e) (hc : costs D S e)
    (a : Slot) (next : Bool) :
    e.wit a.2 ∈ tiny D S e.v (e.row a.1 a.2) (target a next e) := by
  unfold tiny
  dsimp only
  rw [ite_eq_left (hc a next)]
  refine mem_inter.mpr ⟨mem_inter.mpr ⟨he.wit _,(on_short D (he.through _ _)).1⟩,?_⟩
  cases next
  · exact (on_short D (he.common _)).1
  · exact (on_short D (he.through _ _)).1

def rowChoices (S : ℕ) (next : Bool) (v x x' : X) (b c : I) (w : X) :=
  choices (tiny D S v x w) fun i =>
    choices (short D i (if next then c else b)) fun r =>
      choices (tiny D S v x' (if next then r else w)) fun j => short D j b

theorem rowChoices_le (S : ℕ) (next : Bool) (v x x' : X) (b c : I) (w : X) :
    (rowChoices D S next v x x' b c w).card ≤ (S*D.p)^2 := by
  rw [show (S*D.p)^2=S*(D.p*(S*D.p)) from by ring]
  apply le_trans _ (Nat.mul_le_mul_right _ (tiny_le D S v x w))
  apply choices_le
  intro i _
  apply le_trans _ (Nat.mul_le_mul_right _ (short_le D i (if next then c else b)))
  apply choices_le
  intro r _
  apply le_trans _ (Nat.mul_le_mul_right _ (tiny_le D S v x' (if next then r else w)))
  apply choices_le
  exact fun _ _ => short_le _ _ _

theorem rowCode_mem {S : ℕ} {e : Edge X I} (he : Legal D e) (hc : costs D S e)
    (a : Slot) (next : Bool) :
    rowCode a next e ∈ rowChoices D S next e.v (e.row a.1 a.2) (e.row a.1 (!a.2))
      (e.base (!a.1)) e.c (target a next e) := by
  refine mem_choices.mpr ⟨tiny_mem D he hc a next, mem_choices.mpr
    ⟨?_,mem_choices.mpr ⟨?_,he.through _ _⟩⟩⟩
  · cases next
    · exact he.through _ _
    · exact he.common _
  · cases next <;> exact tiny_mem D he hc (a.1,!a.2) false

omit [Fintype X] in
def byRow (T : Finset (Edge X I)) (a : Slot) (next : Bool) (s : State X I) (w : X) :=
  T.filter fun e => state a.1 e=s ∧ target a next e=w

theorem row_cost {T : Finset (Edge X I)} {S : ℕ}
    (hT : ∀ e ∈ T, Legal D e ∧ costs D S e)
    (a : Slot) (next : Bool) (s : State X I) (w : X) :
    (byRow T a next s w).card ≤ (S*D.p)^2 := by
  rcases (byRow T a next s w).eq_empty_or_nonempty with h|⟨e,he⟩
  · rw [h,card_empty]; exact Nat.zero_le _
  obtain ⟨_,hs,_⟩ := mem_filter.mp he
  apply le_trans _ (rowChoices_le D S next e.v (e.row a.1 a.2) (e.row a.1 (!a.2))
    (e.base (!a.1)) e.c w)
  apply card_le_card_of_injOn (rowCode a next)
  · intro f hf
    obtain ⟨ht,h₁,h₂⟩ := mem_filter.mp hf
    obtain ⟨hv,hb,hc,hx⟩ := state_eq (b:=a.1) (h₁.trans hs.symm)
    have h := rowCode_mem D (hT f ht).1 (hT f ht).2 a next
    rw [h₂,hv,hx,hb,hc] at h
    exact h
  · intro f hf g hg hr
    obtain ⟨_,h₁,h₂⟩ := mem_filter.mp hf
    obtain ⟨_,h₃,h₄⟩ := mem_filter.mp hg
    exact rowCode_inj (a:=a) (next:=next) (h₁.trans h₃.symm) (h₂.trans h₄.symm) hr

end Turaudit.Pairing
