module

public import Audit.StepPair

/-! A dyadic cut by the number of distinct children leaves whole fibres of its projection. Cuts made later on coarser projections preserve all earlier intervals. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Steps
open Finset SimpleGraph Pairing Cubic Rect High
open scoped Classical
variable {X Y Z I : Type*} {S T : Finset X} {f : X → Y} {g : X → Z} {p : X → I}
    {d : ℕ} {x : X}

def children (S : Finset X) (f : X → Y) (g : X → Z) (y : Y) :=
  (FinCount.slice S f y).image g

def Uniform (S : Finset X) (f : X → Y) (g : X → Z) (d : ℕ) :=
  ∀ x ∈ S, (children S f g (f x)).card ≤ d ∧ d ≤ 2*(children S f g (f x)).card

structure Whole (S T : Finset X) (f : X → Y) : Prop where
  sub : T ⊆ S
  all : ∀ x ∈ T, ∀ y ∈ S, f y=f x → y ∈ T

theorem child (f : X → Y) (g : X → Z) (h : x ∈ S) : g x ∈ children S f g (f x) :=
  mem_image_of_mem _ (FinCount.mem.mpr ⟨h,rfl⟩)

theorem Whole.slice (h : Whole S T f) (hx : x ∈ T) :
    FinCount.slice T f (f x) = FinCount.slice S f (f x) := by
  ext y
  simp only [FinCount.mem]
  exact ⟨fun q => ⟨h.sub q.1,q.2⟩,fun q => ⟨h.all x hx y q.1 q.2,q.2⟩⟩

theorem Whole.refine (h : Whole S T f) (hp : ∀ x y, p x=p y → f x=f y) : Whole S T p :=
  ⟨h.sub,fun x hx y hy he => h.all x hx y hy (hp _ _ he)⟩

theorem Uniform.restrict (h : Uniform S f g d) (hw : Whole S T f) : Uniform T f g d := by
  intro x hx
  unfold children
  rw [hw.slice hx]
  exact h x (hw.sub hx)

theorem classify (S : Finset X) (f : X → Y) (g : X → Z) :
    ∃ (T : Finset X) (d : ℕ), Whole S T f ∧ 0<d ∧ Uniform T f g d ∧ S.card ≤ bins S.card*T.card := by
  let F := fun x => (children S f g (f x)).card
  have hb : ∀ x ∈ S, F x ≤ S.card := fun _ _ =>
    card_image_le.trans (card_le_card (fun _ h => (FinCount.mem.mp h).1))
  have hz : ∀ x ∈ S, F x = 0 → (1:ℕ) = 0 := fun x hx he =>
    False.elim ((card_pos.mpr ⟨g x,child f g hx⟩).ne' he)
  have hn : (range (bins S.card)).Nonempty := ⟨0,mem_range.mpr (Nat.succ_pos _)⟩
  obtain ⟨i,_,hm⟩ := exists_max_image (range (bins S.card)) (fun i => (bucket S F i).card) hn
  have hc := by_bins S F (fun _ => 1) hb hz
  simp only [sum_const,nsmul_eq_mul,mul_one] at hc
  have hw : Whole S (bucket S F i) f := by
    refine ⟨filter_subset _ _,?_⟩
    intro x hx y hy he
    refine mem_filter.mpr ⟨hy,?_⟩
    have he' : F y=F x := by unfold F; rw [he]
    rw [he']
    exact (mem_filter.mp hx).2
  refine ⟨_,2*2^i,hw,by positivity,?_,?_⟩
  · intro x hx
    unfold children
    rw [hw.slice hx]
    obtain ⟨hp,hi⟩ := (mem_filter.mp hx).2
    rw [← hi]
    have hs := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (F x)
    rw [pow_succ'] at hs
    exact ⟨hs.le,Nat.mul_le_mul_left _ (Nat.pow_log_le_self 2 hp.ne')⟩
  · exact hc.symm.trans_le (by simpa using sum_le_card_nsmul _ _ _ hm)

end Turaudit.Steps
