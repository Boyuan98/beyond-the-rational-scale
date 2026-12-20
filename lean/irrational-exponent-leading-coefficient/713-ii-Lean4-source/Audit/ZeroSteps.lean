module

public import Audit.FibreCount
public import Audit.LoopBlock

/-! §11.7. Pair at z in one fixed three-base component. Keep the
witness in each step. Only three coincidence tests are required. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Low
open Finset Pairing FinCount
open scoped Classical
variable {X I : Type*}

structure Step (X I : Type*) where
  r : Bool → X
  z : X
  w : I

def xz (b : Bool) (x z : X) (e : Step X I) := e.r b=x ∧ e.z=z
def xy (b : Bool) (x y : X) (e : Step X I) := e.r b=x ∧ e.r (!b)=y
def xw (b : Bool) (x : X) (j : I) (e : Step X I) := e.r b=x ∧ e.w=j
def zw (z : X) (j : I) (e : Step X I) := e.z=z ∧ e.w=j

structure Thin (T : Finset (Step X I)) (g d : ℕ) : Prop where
  order : g ≤ d
  xz_lim : ∀ b x z, (T.filter (xz b x z)).card ≤ g
  xy_lim : ∀ b x y, (T.filter (xy b x y)).card ≤ d
  xw_lim : ∀ b x j, (T.filter (xw b x j)).card ≤ d
  zw_lim : ∀ z j, (T.filter (zw z j)).card ≤ d

abbrev Sparse (T : Finset (Step X I)) (d : ℕ) := Thin T d d

def clean (p : Step X I × Step X I) :=
  p.1.w ≠ p.2.w ∧ ∀ b, p.1.r b ≠ p.2.r b

def live (T : Finset (Step X I)) := (twins T Step.z).filter clean

def clash (T : Finset (Step X I)) (a : Option Bool) :=
  (twins T Step.z).filter fun p =>
    match a with
    | none => p.1.w=p.2.w
    | some b => p.1.r b=p.2.r b

variable {T : Finset (Step X I)} {g d : ℕ}

theorem clash_le (h : Thin T g d) (a : Option Bool) : (clash T a).card ≤ T.card*d := by
  apply upper (f:=Prod.fst)
  · rintro ⟨x,y⟩ he
    exact (twins_mem.mp (mem_filter.mp he).1).1.1
  intro e _
  let A := match a with
    | none => T.filter (zw e.z e.w)
    | some b => T.filter (xz b (e.r b) e.z)
  have ha : A.card ≤ d := by cases a <;> first | exact h.zw_lim _ _ | exact (h.xz_lim _ _ _).trans h.order
  apply le_trans _ ha
  apply card_le_card_of_injOn Prod.snd
  · rintro ⟨x,y⟩ he
    obtain ⟨ha,hx⟩ := mem.mp he
    change x=e at hx
    subst x
    obtain ⟨ht,heq⟩ := mem_filter.mp ha
    obtain ⟨⟨_,hy⟩,hz⟩ := twins_mem.mp ht
    cases a
    · exact mem_filter.mpr ⟨hy,hz.symm,Eq.symm heq⟩
    · exact mem_filter.mpr ⟨hy,Eq.symm heq,hz.symm⟩
  · intro p hp q hq he
    exact Prod.ext ((mem.mp hp).2.trans (mem.mp hq).2.symm) he

theorem loss (h : Thin T g d) : (twins T Step.z).card ≤ (live T).card + 3*(T.card*d) := by
  have hsub : twins T Step.z \ live T ⊆ clash T none ∪ clash T (some false) ∪
      clash T (some true) := by
    intro p hp
    obtain ⟨ht,hf⟩ := mem_sdiff.mp hp
    by_cases hw : p.1.w=p.2.w
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨ht,hw⟩))
    by_cases hx : p.1.r false=p.2.r false
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨ht,hx⟩))
    by_cases hy : p.1.r true=p.2.r true
    · exact mem_union_right _ (mem_filter.mpr ⟨ht,hy⟩)
    exact False.elim (hf (mem_filter.mpr ⟨ht,hw,by rintro (_|_) <;> assumption⟩))
  have hd := three_loss hsub (clash_le h _) (clash_le h _) (clash_le h _)
  rw [card_sdiff_of_subset (show live T ⊆ twins T Step.z from filter_subset _ _)] at hd
  omega

theorem paired_size (h : Thin T g d) (Z : Finset X) (hz : ∀ e ∈ T, e.z ∈ Z) :
    T.card^2 ≤ Z.card*((live T).card + 3*(T.card*d)) :=
  (sharing (f:=Step.z) hz).trans (Nat.mul_le_mul_left _ (loss h))

end Turaudit.Low
