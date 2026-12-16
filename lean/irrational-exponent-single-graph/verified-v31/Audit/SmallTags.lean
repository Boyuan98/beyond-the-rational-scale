module

public import Audit.SmallAngles

/-! A support estimate for a subcollection classified by its original fibre sizes. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Small
open Finset SimpleGraph Pairing Filter PowScale Real Topology
open scoped Classical
variable {W E : Type*} {S T : Finset E} {p : E → Twin W} {q Q n m : ℕ}
    {A : Option Bool → W} {v : W} {b : Bool} {s : W × W} {ρ : ℝ}
variable {L : Finset (Single W)} {U : Finset (Twin W)} {D B R H K F g : ℕ} {k : Bool}
variable {Y : Type*} {f : E → Y} {d : Fin (Rect.bins S.card)}

def indexOf (S : Finset E) (f : E → Y) (e : E) : Fin (Rect.bins S.card) :=
  ⟨Nat.log 2 (FinCount.slice S f (f e)).card, Nat.lt_succ_of_le
    (Nat.log_mono_right (card_le_card (filter_subset _ _)))⟩

def wall {n : ℕ} (d : Fin n) := 2*2^d.val

structure Level (S T : Finset E) (f : E → Y) (D : ℕ) : Prop where
  cap : Few T f D
  pos : 0<D
  size : D*(locations T f).card ≤ 2*S.card

theorem level (hs : T ⊆ S) (ht : ∀ e ∈ T, indexOf S f e=d) :
    Level S T f (wall d) := by
  have hw (e : E) (he : e ∈ T) : (FinCount.slice S f (f e)).card ≤ wall d ∧
      wall d ≤ 2*(FinCount.slice S f (f e)).card := by
    have hp : 0 < (FinCount.slice S f (f e)).card :=
      card_pos.mpr ⟨e,FinCount.mem.mpr ⟨hs he,rfl⟩⟩
    rw [← ht e he]
    unfold wall indexOf
    have hh := Nat.lt_pow_succ_log_self (by decide : 1<2) (FinCount.slice S f (f e)).card
    rw [pow_succ'] at hh
    exact ⟨hh.le,Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 hp.ne')⟩
  refine ⟨Few.of_used (fun e he => ?_),by unfold wall;positivity,?_⟩
  · apply le_trans _ (hw e he).1
    exact card_le_card (fun _ hh => FinCount.mem.mpr
      ⟨hs (FinCount.mem.mp hh).1,(FinCount.mem.mp hh).2⟩)
  · have hm : ∀ e ∈ S, f e ∈ locations S f := fun _ he => appears f he
    have hz := FinCount.split hm
    calc
      _ = ∑ _ ∈ locations T f, wall d := by simp [mul_comm]
      _ ≤ ∑ y ∈ locations T f, 2*(FinCount.slice S f y).card := by
        apply sum_le_sum
        intro y hy
        obtain ⟨e,he,rfl⟩ := occurs.mp hy
        exact (hw e he).2
      _ ≤ ∑ y ∈ locations S f, 2*(FinCount.slice S f y).card :=
        sum_le_sum_of_subset (loc_mono f hs)
      _ = 2*S.card := by rw [← mul_sum,← hz]

theorem Level.upper (h : Level S T f D) (hn : T.Nonempty) : D ≤ 2*S.card := by
  obtain ⟨e,he⟩ := hn
  have hp : 0 < (locations T f).card := card_pos.mpr ⟨_,appears f he⟩
  exact (Nat.le_mul_of_pos_right D hp).trans h.size

end Turaudit.Small
