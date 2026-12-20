module

public import Audit.PairBoundary

/-! §14.5. Prescribing a witness in the noncritical regime. A local
degree bound is required only for the base points of pairs in T. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Pairing
open Finset
open scoped Classical
variable {X I : Type*} [Fintype X] (D : Board X I)

omit [Fintype X] in
theorem branches_le {k : Key X I} {x : X} (hx : x ∈ D.sel k.1) (H : ℕ) :
    (branches D H k x).card ≤ D.d * H := by
  have h : (candidates D H k).filter (fun j => j ∈ D.N x) ⊆ D.N k.1 ∩ D.N x := by
    intro j hj
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hj
    exact mem_inter.mpr ⟨(mem_filter.mp h₁).1,h₂⟩
  apply le_trans _ (Nat.mul_le_mul_right H ((card_le_card h).trans (D.width_sel _ _ hx)))
  apply choices_le
  intro j hj
  exact (mem_filter.mp (mem_filter.mp hj).1).2.2

theorem ordinary_cost {T : Finset (Edge X I)} {H : ℕ}
    (hT : ∀ e ∈ T, Legal D e ∧ Truncated D H e)
    (a : Slot) (s : State X I) (i : I) :
    ((fibre T a s i).card:ℝ) ≤ D.d * (H:ℝ) * (D.p:ℝ)^2 := by
  rcases (fibre T a s i).eq_empty_or_nonempty with he|⟨e,he⟩
  · rw [he,card_empty,Nat.cast_zero]; positivity
  apply le_trans (local_count D hT he)
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  unfold Q
  rw [← Nat.cast_mul,Nat.cast_le]
  apply branches_le
  exact (hT e (mem_filter.mp he).1).1.chosen _ _

omit [Fintype X] in
def localRows (v : X) (i : I) := (D.sel v).filter fun x => i ∈ D.N x

omit [Fintype X] in
def orient (g : ℕ) (e : Edge X I) : Prop :=
  ∀ b, (localRows D e.v (e.base b)).card ≤ g

omit [Fintype X] in
def fewRows (g : ℕ) (v : X) (i : I) :=
  if (localRows D v i).card ≤ g then localRows D v i else ∅

omit [Fintype X] in
theorem few_le (g : ℕ) (v : X) (i : I) : (fewRows D g v i).card ≤ g := by
  unfold fewRows
  split
  · assumption
  · simp

def states (g : ℕ) (b : Bool) : Finset (State X I) :=
  choices univ fun v => choices (D.N v) fun A => choices (D.N v) fun B =>
    choices (D.N v) fun _ =>
      let R := fewRows D g v (if b then B else A)
      R ×ˢ R

theorem states_le (g : ℕ) (b : Bool) :
    (states D g b).card ≤ Fintype.card X * D.u^3 * g^2 := by
  rw [← card_univ,show ∀ n : ℕ, n*D.u^3*g^2=n*(D.u*(D.u*(D.u*g^2))) from by intro n; ring]
  apply choices_le
  intro v _
  apply le_trans _ (Nat.mul_le_mul_right _ (D.width v))
  apply choices_le
  intro A _
  apply le_trans _ (Nat.mul_le_mul_right _ (D.width v))
  apply choices_le
  intro B _
  apply le_trans _ (Nat.mul_le_mul_right _ (D.width v))
  apply choices_le
  intro _ _
  dsimp only
  rw [card_product,sq]
  exact Nat.mul_le_mul (few_le _ _ _ _) (few_le _ _ _ _)

theorem state_mem {g : ℕ} {e : Edge X I} (he : Legal D e) (hg : orient D g e)
    (b : Bool) : state b e ∈ states D g b := by
  have hc : ∀ j, e.row b j ∈ fewRows D g e.v (if b then e.base true else e.base false) := by
    intro j
    rw [show (if b then e.base true else e.base false) = e.base b from by cases b <;> rfl]
    unfold fewRows
    rw [ite_eq_left (hg b)]
    exact mem_filter.mpr ⟨he.chosen _ _,(on_short D (he.through b j)).2.1⟩
  exact mem_choices.mpr ⟨mem_univ _,mem_choices.mpr ⟨he.base _,mem_choices.mpr
    ⟨he.base _,mem_choices.mpr ⟨he.c,mem_product.mpr ⟨hc _,hc _⟩⟩⟩⟩⟩

end Turaudit.Pairing
