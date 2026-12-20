module

public import Exact.Conflict

/-! Sharp one-sided mixing. Only sources with the point label are charged in the main term. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Exact
open SimpleGraph Finset Matrix Vectors LeafSupply Pairing GeoMix Filter Real
open scoped Classical

set_option exponentiation.threshold 50000
variable {k B n : ℕ} {u q b a x t : ℝ} {W : Type} {G : SimpleGraph W}
    {S T : Finset W}

def arcs (G : SimpleGraph W) (S T : Finset W) := ((choices S (near G T)).card:ℝ)

theorem angle (hk : 10^40<k) (hb : 0≤b) (hq : 0<q)
    (h : b≤q^(den k (xi k)/k)) : b/q≤b^(alpha k-1) := by
  have h₁ := (alpha_bounds (show 119≤k by omega)).2
  have h₂ := (normalise (show 119≤k by omega)).2.1
  have he := (scale_exponents hk).2.2.2.2
  have hl := rpow_le_rpow hb h (by linarith : 0≤2-alpha k)
  rw [← h₂,← rpow_mul hq.le,show (1+nu k)*(2-alpha k)=1 by linarith,rpow_one] at hl
  rcases hb.eq_or_lt with h'|h'
  · subst b
    rw [zero_div]
    exact rpow_nonneg (by norm_num) _
  rw [div_le_iff₀ hq]
  apply le_trans _ (mul_le_mul_of_nonneg_left hl (rpow_nonneg h'.le _))
  rw [←rpow_add h',show alpha k-1+(2-alpha k)=1 by ring,rpow_one]

theorem deviation (hn : 0<n) (_ha : 0≤a) (ha' : a≤n) (hb : 0≤b) (hb' : b≤n)
    (hq : 0≤q) (hq' : q≤(n:ℝ)^(0.51:ℝ))
    (h : (x-a*b/q)^2 ≤ a*(q*b)) : x ≤ a*b/q+(n:ℝ)^(1.255:ℝ) := by
  have ht : a*(q*b) ≤ ((n:ℝ)^(1.255:ℝ))^2 := by
    calc
      _ ≤ (n:ℝ)*((n:ℝ)^(0.51:ℝ)*n) := by gcongr
      _ = _ := by
        have hn' : (0:ℝ)<n := by positivity
        rw [←rpow_mul_natCast hn'.le,←rpow_add_one hn'.ne',mul_comm,
          ←rpow_add_one hn'.ne']
        norm_num
  have he := (sq_le_sq₀ (abs_nonneg _) (by positivity : (0:ℝ)≤(n:ℝ)^(1.255:ℝ))).mp
    (by rw [sq_abs];exact h.trans ht : |x-a*b/q|^2 ≤ ((n:ℝ)^(1.255:ℝ))^2)
  linarith [le_abs_self (x-a*b/q)]

theorem View.bound (hk : 10^40<k) (hn : 0<n) {G : SimpleGraph (Fin n)}
    {S T L : Finset (Fin n)} (A : View k B n u G S T false) (hL : L ⊆ T) :
    arcs G S L ≤ (S.card:ℝ)*(L.card:ℝ)^(alpha k-1)+(n:ℝ)^(1.255:ℝ) := by
  let j := A.j ∘ includeSet hL
  have hj : Faithful j := faithful_restrict A.hl (incl hL)
  have hh : Realizes G S L (reps A.hp hj) := fun i l h => A.inc i (includeSet hL l) h
  have h := mixing (reps A.hp hj) (Drawing.dim A.R)
  rw [Fintype.card_coe,Fintype.card_coe] at h
  have hu (U : Finset (Fin n)) : (U.card:ℝ)≤n := Nat.cast_le.mpr ((card_le_univ U).trans_eq (Fintype.card_fin n))
  have hq : (0:ℝ)<Fintype.card A.R := by positivity
  have hl : (L.card:ℝ) ≤ (Fintype.card A.R:ℝ)^(den k (xi k)/k) := by
    have hv := (A.direct rfl).1
    rw [Fintype.card_coe] at hv
    exact (Nat.cast_le.mpr (card_le_card hL)).trans hv
  apply le_trans hh.total
  apply (deviation hn (by positivity) (hu S) (by positivity) (hu L) hq.le A.small h).trans
  rw [mul_div_assoc]
  exact add_le_add_left (mul_le_mul_of_nonneg_left (angle hk (by positivity) hq hl)
    (by positivity)) _

end Turaudit.Exact
