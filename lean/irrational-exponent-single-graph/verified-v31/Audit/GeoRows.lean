module

public import Audit.GeoKernels

/-! First and second moments of incidences at a raw vector. Counting the zero vector gives a particularly simple exact formula. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.GeoMix
open SimpleGraph Finset PG Module
open scoped Classical
variable {K V P L U : Type*} [Field K] [AddCommGroup V] [Module K V] {r : Reps K V P L}

def hit (r : Reps K V P L) (v : V) (i : L) : ℝ := if r.ln i v=0 then 1 else 0

variable [Fintype K] [FiniteDimensional K V] [Fintype V]

theorem row (r : Reps K V P L) (hd : finrank K V=3) (i : L) :
    (∑ v : V, hit r v i)=(Fintype.card K:ℝ)^2 := by
  simpa [hit] using zeros (r.ln i) (LinearMap.surjective_of_ne_zero (r.ln0 i)) hd

theorem joint (r : Reps K V P L) (hd : finrank K V=3) (i j : L) :
    (∑ v : V, hit r v i*hit r v j)=(Fintype.card K:ℝ)+
       (if i=j then (Fintype.card K:ℝ)^2 - Fintype.card K else 0) := by
  by_cases he : i=j
  · subst j
    have hh : ∀ v, hit r v i*hit r v i=hit r v i := fun v => by unfold hit;split <;> simp
    simp only [hh,row r hd,ite_true]
    ring
  have hh : ∀ v, hit r v i*hit r v j =
      @ite ℝ ((r.ln i).prod (r.ln j) v=0) (Classical.propDecidable _) 1 0 := by
    intro v
    by_cases h : r.ln i v=0 <;> by_cases g : r.ln j v=0 <;>
      simp [hit,Prod.ext_iff,h,g]
  simp only [hh,ite_eq_right he,add_zero]
  have hz := zeros _ (simultaneous r he) hd
  rw [finrank_prod,finrank_self] at hz
  simpa only [show (3-(1+1):ℕ) = 1 by decide,pow_one] using hz

variable [Fintype L]

def load (r : Reps K V P L) (v : V) := ∑ i, hit r v i

theorem first (r : Reps K V P L) (hd : finrank K V=3) :
    (∑ v, load r v)=(Fintype.card L:ℝ)*(Fintype.card K:ℝ)^2 := by
  unfold load
  rw [sum_comm]
  simp [row r hd]

theorem second (r : Reps K V P L) (hd : finrank K V=3) :
    (∑ v, (load r v)^2)=(Fintype.card L:ℝ)^2*Fintype.card K +
       (Fintype.card L:ℝ)*((Fintype.card K:ℝ)^2-Fintype.card K) := by
  unfold load
  simp_rw [sq,sum_mul,mul_sum]
  rw [sum_comm]
  calc
    _ = ∑ i : L, ∑ j : L, ((Fintype.card K:ℝ) +
        (if i=j then (Fintype.card K:ℝ)^2 - Fintype.card K else 0)) := by
      apply sum_congr rfl
      intro i _
      rw [sum_comm]
      exact sum_congr rfl fun j _ => joint r hd i j
    _ = _ := by
      simp [sum_add_distrib]
      ring

end Turaudit.GeoMix
