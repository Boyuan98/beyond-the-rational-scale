module

public import Audit.Failures

/-! Charge two kinds of exclusions to the same set of ordered two-edge
paths. Including the diagonal also pays for all repeated point positions. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Low
open Finset Pairing FinCount SimpleGraph
open scoped Classical
variable {W : Type*} [Fintype W] (G : SimpleGraph W) (k : ℕ)

def broad (x y : W) := x=y ∨ k ≤ cod G x y
def paths := choices (univ : Finset (W × W)) fun p =>
  if broad G k p.1 p.2 then cn G p.1 p.2 else ∅

theorem path_mem {x y z : W} :
    ((x,y),z) ∈ paths G k ↔ broad G k x y ∧ G.Adj x z ∧ G.Adj y z := by
  rw [paths,mem_choices]
  by_cases h : broad G k x y
  · simp [h,cn_mem]
  · simp [h]

theorem diagonal (x : W) : cod G x x = G.degree x := by
  rw [← cn_count,← G.card_neighborFinset_eq_degree]
  apply congrArg Finset.card
  ext
  rw [cn_mem,G.mem_neighborFinset,and_self]

theorem path_count : (paths G k).card = heavy G k + ∑ x, G.degree x := by
  rw [paths,card_choices,Fintype.sum_prod_type]
  unfold heavy
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  rw [show G.degree x = ∑ y : W, if x=y then G.degree x else 0 by simp,
    ← sum_add_distrib]
  apply sum_congr rfl
  intro y _
  by_cases he : x=y
  · subst y
    simp [broad,cn_count,diagonal]
  · by_cases hk : k ≤ cod G x y <;> simp [broad,hk,he,cn_count]

theorem path_le {D : ℕ} (hd : ∀ w, G.degree w ≤ D) :
    (paths G k).card ≤ heavy G k + Fintype.card W*D := by
  rw [path_count]
  apply Nat.add_le_add_left
  simpa using (sum_le_card_nsmul (univ : Finset W) (fun x => G.degree x) D (fun x _ => hd x))

def fromAt (p : (W × W) × W) := (p.1.1,p.2)
def crowded (q : ℕ) :=
  (univ : Finset (W × W)).filter fun u => q ≤ (slice (paths G k) fromAt u).card

theorem crowded_count (q : ℕ) : (crowded G k q).card*q ≤ (paths G k).card := by
  have he : ∀ p ∈ paths G k, fromAt p ∈ univ := fun _ _ => mem_univ _
  rw [FinCount.split he]
  calc
    _ = ∑ _ ∈ crowded G k q, q := by simp
    _ ≤ ∑ y ∈ crowded G k q, (slice (paths G k) fromAt y).card :=
      sum_le_sum fun _ hx => (mem_filter.mp hx).2
    _ ≤ _ := sum_le_sum_of_subset (subset_univ _)

def excluded (j x : W) := (G.neighborFinset x).filter fun a => broad G k j a

theorem few_excluded {j x : W} {q : ℕ} (ha : G.Adj j x) (hu : (j,x) ∉ crowded G k q) :
    (excluded G k j x).card ≤ q := by
  have hb : (slice (paths G k) fromAt (j,x)).card < q :=
    lt_of_not_ge fun h => hu (mem_filter.mpr ⟨mem_univ _,h⟩)
  apply le_trans _ hb.le
  apply card_le_card_of_injOn (fun a => ((j,a),x))
  · intro a h
    obtain ⟨h₁,h₂⟩ := mem_filter.mp h
    exact mem.mpr ⟨(path_mem G k).mpr ⟨h₂,ha,((G.mem_neighborFinset _ _).mp h₁).symm⟩,rfl⟩
  · intro a _ b _ he
    exact (Prod.mk.inj (Prod.mk.inj he).1).2

end Turaudit.Low
