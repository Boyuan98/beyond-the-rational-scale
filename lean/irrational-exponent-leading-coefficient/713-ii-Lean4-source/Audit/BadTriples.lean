module

public import Audit.FibreCount
public import Audit.ReserveForks

/-! Conditional failure probabilities computed by exact counts in the
ordered cube of any finite space, allowing repetitions in all positions. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Glue
open Finset SimpleGraph FinCount
open scoped Classical
variable {U V W Ω : Type*} [Fintype Ω]
    (B : Block U V) (G : SimpleGraph W) (K : ℕ) (x : Ω → W)

def bad3 := (univ : Finset (Ω × Ω × Ω)).filter fun p =>
  ¬ Available B G K ![x p.1,x p.2.1,x p.2.2]

def reliable (w : W) := 4*(bad B G K x w).card ≤ Fintype.card Ω ^ 2

def rejected := univ.filter fun a => ¬reliable B G K x (x a)

theorem count_bad3 : (bad3 B G K x).card = ∑ a, (bad B G K x (x a)).card := by
  rw [FinCount.split (S:=bad3 B G K x) (f:=Prod.fst) (fun _ _ => mem_univ _)]
  apply sum_congr rfl
  intro a _
  apply card_bij (fun p _ => p.2)
  · intro p hp
    obtain ⟨ht,he⟩ := mem.mp hp
    rw [← he]
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp ht).2⟩
  · intro p hp q hq he
    exact Prod.ext ((mem.mp hp).2.trans (mem.mp hq).2.symm) he
  · intro t ht
    exact ⟨(a,t),mem.mpr ⟨mem_filter.mpr ⟨mem_univ _,(mem_filter.mp ht).2⟩,rfl⟩,rfl⟩

theorem rejected_count : (rejected B G K x).card * (Fintype.card Ω)^2 ≤
    4*(bad3 B G K x).card := by
  rw [count_bad3,mul_sum]
  calc
    _ = ∑ _ ∈ rejected B G K x, (Fintype.card Ω)^2 := by simp
    _ ≤ ∑ a ∈ rejected B G K x, 4*(bad B G K x (x a)).card :=
      sum_le_sum fun _ ha => (lt_of_not_ge (mem_filter.mp ha).2).le
    _ ≤ _ := sum_le_sum_of_subset (subset_univ _)

theorem retain (h : 16*(bad3 B G K x).card < (Fintype.card Ω)^3) :
    4*(rejected B G K x).card < Fintype.card Ω := by
  by_contra! hn
  have ht := Nat.mul_le_mul_right ((Fintype.card Ω)^2) hn
  rw [Nat.mul_assoc 4] at ht
  rw [show (Fintype.card Ω)^3=Fintype.card Ω*(Fintype.card Ω)^2 from by ring] at h
  have := rejected_count B G K x
  omega

end Turaudit.Glue
