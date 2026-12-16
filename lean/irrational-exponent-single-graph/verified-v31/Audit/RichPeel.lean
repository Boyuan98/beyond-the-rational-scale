module

public import Audit.RichLabel
public import Audit.RichCollisions

/-! Apply both deletion tests to the weighted table after eliminating repeated coordinates. The retained degree controls the original degree and the absolute label toll. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Rich
open Finset SimpleGraph Cubic
open scoped Classical
variable {W : Type*} {T : Finset (Tri W)} {S : Finset (Pair W)} {M d k R : ℕ}

def floorDeg (M R k : ℕ) : ℝ := (M:ℝ)*R/k

theorem weighted_core (h : Groups T M d) (hd : Dense T k) (hk : 4≤k)
    (ht : 0<T.card) (hc : 10*M^3*R ≤ T.card*k) :
    ∃ S : Finset (Pair W), S ⊆ clean T ∧ S.Nonempty ∧
      ∀ b, Peel.regular (loc b) (cost T) (pairs T) S (floorDeg M R k) := by
  have charge (b : Bool) (δ : DecidableEq (W × W)) :
      10*((@image _ _ δ (loc b) (pairs T)).card:ℝ)*floorDeg M R k ≤ ∑ e ∈ pairs T, cost T e := by
    have hp : (0:ℝ)<k := by exact_mod_cast (by omega : 0<k)
    change _ ≤ mass T (pairs T)
    rw [total,floorDeg,← mul_div_assoc,div_le_iff₀ hp]
    have hs := states h (Subset.refl (pairs T)) b δ
    exact_mod_cast calc
      10*(@image _ _ δ (loc b) (pairs T)).card*(M*R) ≤ 10*M^2*(M*R) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hs)
      _ = 10*M^3*R := by ring
      _ ≤ T.card*k := hc
  have h₀ : 0 ≤ floorDeg M R k := by unfold floorDeg; positivity
  have hrem : 2*mass T (pairs T) < 5*mass T (clean T) := by
    rw [total]
    linarith [retain hd hk,show (0:ℝ)<T.card from Nat.cast_pos.mpr ht]
  obtain ⟨U,hu,hn,_,h₁,h₂⟩ := Peel.two_tests (loc false) (loc true) (cost T) (filter_subset _ _)
    (fun _ _ => nonneg T _) h₀ h₀ (charge false _) (charge true _) hrem
  exact ⟨U,hu,hn,fun b => by cases b; exact h₁; exact h₂⟩

theorem degree_eq (T : Finset (Tri W)) (S : Finset (Pair W)) (b : Bool) (q : W × W) :
    Darts.total (table T) S b q = Peel.degree (loc b) (cost T) S q := by
  simp only [Darts.total,Darts.billAt,table,and_true,Peel.degree]
  congr 2

theorem paid {c D : ℝ} (hr : 0<R) (hk : 0<k) (h : c*k*R ≤ D*k) :
    c ≤ 1/(R:ℝ)*D := by
  rw [one_div,inv_mul_eq_div,le_div_iff₀ (Nat.cast_pos.mpr hr)]
  apply le_of_mul_le_mul_right _ (Nat.cast_pos.mpr hk : (0:ℝ)<k)
  rwa [mul_right_comm]

end Turaudit.Rich
