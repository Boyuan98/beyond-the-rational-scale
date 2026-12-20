module

public import Audit.GeoHost

/-! The error term is strictly smaller than the loss permitted by degree 3h/4 on either of the two dense pieces. Work with squares to avoid a limiting assertion. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.GeoMix
open SimpleGraph Finset PG Module
open scoped Classical
open LeafSupply Pairing Transport
variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
    {G : SimpleGraph W} {P L S : Finset W} {r : Reps K V ↥P ↥L}
    {h N : ℝ} {q : ℕ}
open Real Boards Routing

def qMax (N : ℝ) := N^((1001:ℝ)/1000)

theorem noise (hn : Large N) :
    16*(qMax N*N^2) ≤ sideMin N*(low N)^2 := by
  unfold qMax sideMin low
  rw [← rpow_two N,← rpow_add hn.pos,← rpow_mul_natCast hn.pos.le,← rpow_add hn.pos]
  exact (hn.gain (by norm_num) (by norm_num [epsilon])).le

variable [Fintype W] [Fintype K] [FiniteDimensional K V]

theorem Realizes.lower (hh : Realizes G P L r) (hd : finrank K V=3)
    (h₀ : Ambient G N h q) (hq : (Fintype.card K:ℝ) ≤ qMax N)
    (hc : sideMin N ≤ (P.card:ℝ)) (hm : Dense G h P L) :
    h*Fintype.card K/2 ≤ (L.card:ℝ) := by
  have hu := (show 0<sideMin N from rpow_pos_of_pos h₀.large.pos _).trans_le hc
  have hl : (L.card:ℝ) ≤ N^2 := (Nat.cast_le.mpr (card_le_univ _)).trans h₀.order
  have hb : 16*((Fintype.card K:ℝ)*L.card) ≤ (P.card:ℝ)*h^2 := by
    apply (mul_le_mul_of_nonneg_left
      (mul_le_mul hq hl (Nat.cast_nonneg _) (rpow_nonneg h₀.large.pos.le _))
      (by norm_num : (0:ℝ)≤16)).trans
    exact (noise h₀.large).trans (mul_le_mul hc
      (pow_le_pow_left₀ (rpow_nonneg h₀.large.pos.le _) h₀.lower 2)
      (sq_nonneg _) (Nat.cast_nonneg _))
  by_contra! hbad
  rcases hh.deviation hd hm hbad h₀.pos with hh|hh
  · linarith only [hh,mul_le_mul_of_nonneg_left hb hu.le]
  · rw [hh,card_empty,Nat.cast_zero] at hu
    exact lt_irrefl _ hu

theorem Realizes.sizes (hh : Realizes G P L r) (hd : finrank K V=3)
    (h₀ : Ambient G N h q) (hq : (Fintype.card K:ℝ) ≤ qMax N)
    (hm : Density G N h P L) :
    h*Fintype.card K/2 ≤ (P.card:ℝ) ∧ h*Fintype.card K/2 ≤ (L.card:ℝ) := by
  obtain ⟨S,hs,hc,hf⟩ := hm.strong
  have he : sideMin N ≤ (S.card:ℝ) := (show sideMin N ≤ richMin N from
    rpow_le_rpow_of_exponent_le h₀.large.one.le (by norm_num)).trans hc
  exact ⟨(hh.dual.rows hs).lower (Subspace.dual_finrank_eq.trans hd) h₀ hq he hf,
    hh.lower hd h₀ hq hm.points hm.many⟩

end Turaudit.GeoMix
