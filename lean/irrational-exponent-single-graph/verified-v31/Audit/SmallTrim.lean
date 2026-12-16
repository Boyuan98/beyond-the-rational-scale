module

public import Audit.SmallSlices

/-! Prune a finite edge list by degree at two projections at once. The cutoff is uniform across all fibres of each projection. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Small
open Finset SimpleGraph Pairing Filter PowScale Real Topology
open scoped Classical
variable {E U V : Type*} {S T : Finset E} {x : E → U} {y : E → V} {H D K : ℕ}

theorem degree_const (S : Finset E) (x : E → U) (u : U) :
    Peel.degree x (fun _ => 1) S u = (FinCount.slice S x u).card := by
  simp only [Peel.degree,FinCount.slice,sum_const,nsmul_eq_mul,mul_one]

theorem fees_const (S : Finset E) (x : E → U) (H : ℕ) :
    Peel.fees x (fun _ => H) S = (locations S x).card*(H:ℝ) := by
  simp only [Peel.fees,locations,sum_const,nsmul_eq_mul]

theorem trim (h : 2*((locations S x).card+(locations S y).card)*H ≤ S.card)
    (hp : 0<S.card) : ∃ T ⊆ S, S.card ≤ 2*T.card ∧ Many T x H ∧ Many T y H := by
  have h₀ : (2:ℝ)*(Peel.fees x (fun _ => H) S+Peel.fees y (fun _ => H) S) ≤
      ∑ _ ∈ S, (1:ℝ) := by
    rw [fees_const,fees_const,← add_mul,← mul_assoc,sum_const,nsmul_eq_mul,mul_one]
    exact_mod_cast h
  have h₁ : 0 < ∑ _ ∈ S, (1:ℝ) := by simpa using hp
  obtain ⟨T,hs,_,ht,hx,hy⟩ := Peel.select x y (fun _ => 1) (fun _ => H) (fun _ => H) S
    (fun _ => Nat.cast_nonneg _) (fun _ => Nat.cast_nonneg _) (by linarith)
  refine ⟨T,hs,?_,?_,?_⟩
  · have hh : (S.card:ℝ) ≤ 2*T.card := by
      simp only [sum_const,nsmul_eq_mul,mul_one] at h₀ ht
      linarith
    exact_mod_cast hh
  · intro e he
    have hh := hx _ (appears _ he)
    rw [degree_const] at hh
    exact_mod_cast hh
  · intro e he
    have hh := hy _ (appears _ he)
    rw [degree_const] at hh
    exact_mod_cast hh

end Turaudit.Small
