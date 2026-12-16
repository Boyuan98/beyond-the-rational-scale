module

public import Audit.GeoRich

/-! Obtain the full scale in the plane proposition, including the upper bound n^0.51 omitted from the minimal interface Recovered. -/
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
open Real
variable {n : ℕ} {R : Relation}

def Scale (R : Relation) (n : ℕ) (h : ℝ) :=
  ∃ q P L t : ℕ, R q P L t ∧ (n:ℝ)^(0.49:ℝ) ≤ q ∧ (q:ℝ) ≤ (n:ℝ)^(0.51:ℝ) ∧
    (q:ℝ) ≤ 2*n/h ∧ h*q/2 ≤ P ∧ h*q/2 ≤ L ∧ h/2 ≤ t

theorem Scale.recovered (h₁ : Scale R n h) : Recovered R n h := by
  obtain ⟨q,P,L,t,hr,hq,_,hu,hp,hl,ht⟩ := h₁
  exact ⟨q,P,L,t,hr,hq,hu,hp,hl,ht⟩

theorem reach (hn : Routing.Large (Real.sqrt n)) {z : ℝ}
    (hh : rightMin (Real.sqrt n) ≤ z) (hu : z ≤ qMax (Real.sqrt n)) :
    (n:ℝ)^(0.49:ℝ) ≤ z ∧ z ≤ (n:ℝ)^(0.51:ℝ) := by
  let N := Real.sqrt n
  have he : (n:ℝ)=N^2 := (Real.sq_sqrt (Nat.cast_nonneg _)).symm
  rw [he,LossPower.root_pow hn.pos.le,LossPower.root_pow hn.pos.le]
  exact ⟨(show N^(2*(0.49:ℝ)) ≤ rightMin N from
    rpow_le_rpow_of_exponent_le hn.one.le (by norm_num)).trans hh,
    hu.trans (rpow_le_rpow_of_exponent_le hn.one.le (by norm_num))⟩

theorem scale [Fintype W] [Fintype K] [FiniteDimensional K V]
    (h₀ : Ambient G (Real.sqrt n) h q) (hm : Density G (Real.sqrt n) h P L)
    (hh : Realizes G P L r) (hd : finrank K V=3) (hr : Marked R P L r)
    (hq : rightMin (Real.sqrt n) ≤ (Fintype.card K:ℝ))
    (hu : (Fintype.card K:ℝ) ≤ qMax (Real.sqrt n)) :
    Scale R n h := by
  obtain ⟨hp,hl⟩ := hh.sizes hd h₀ hu hm
  obtain ⟨hx,hy⟩ := reach h₀.large hq hu
  have hm' : (P.card:ℝ) ≤ n := by
    have he := (Nat.cast_le.mpr (card_le_univ P)).trans h₀.order
    rwa [Real.sq_sqrt (Nat.cast_nonneg _)] at he
  have hv : (Fintype.card K:ℝ) ≤ 2*n/h := by
    rw [le_div_iff₀ h₀.pos]
    linarith only [hp,hm']
  obtain ⟨t,ht,hr|hr⟩ := rich hh hr h₀.large.pos h₀.pos hm
  · exact ⟨_,_,_,t,hr,hx,hy,hv,hp,hl,ht⟩
  · exact ⟨_,_,_,t,hr,hx,hy,hv,hl,hp,ht⟩

end Turaudit.GeoMix
