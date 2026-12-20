module

public import Exact.View

/-! Uniform exclusion of a dense overlap in opposite geometrical roles. Only field injections are used. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Exact
open SimpleGraph Finset Matrix Vectors Boards LeafSupply Catalog Project PlaneModel Filter Real
open scoped Classical

set_option exponentiation.threshold 50000
variable {u v : ℝ} {k n B b : ℕ} {Y : Condition k}

theorem short (hk : 10^40<k) (hu : 0<u) (hv : 0<v) (B : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ a c : ℕ, 1≤a → (a:ℝ)^k ≤ fieldMax k n u →
      (c:ℝ)^k ≤ fieldMax k n u →
      ((c^(k-1)*(B*a^(k-117)+1) : ℕ):ℝ) < fraction k v*n := by
  have hk' : 0<k := by omega
  have hk'' : (0:ℝ)<k := by positivity
  obtain ⟨hξ,hξ',_⟩ := xi_bounds hk'
  have hd := hk''.trans (den_bounds (by omega : 119≤k) hξ hξ').1
  let d : ℕ := k-1+(k-117)
  let r := (d:ℝ)/k
  have hr : (2-alpha k)*r<1 := by
    rw [show 2-alpha k=(k:ℝ)/den k (xi k) by unfold alpha exponent;ring]
    unfold r
    rw [div_mul_div_comm,mul_comm (k:ℝ),mul_div_mul_right _ _ hk''.ne',
      div_lt_one hd]
    unfold d den
    rw [Nat.cast_add,Nat.cast_sub (by omega),Nat.cast_sub (by omega)]
    push_cast
    linarith
  filter_upwards [dominates (((B:ℝ)+1)*(2/u)^r) (fraction_pos k hv) hr] with n hn
  intro a c ha hx hy
  rw [rpow_one] at hn
  let M := max a c
  have hm : 1≤M := ha.trans (le_max_left _ _)
  have hM : (M:ℝ)^k ≤ fieldMax k n u := by unfold M;rcases max_choice a c with h|h <;> rwa [h]
  have hq : c^(k-1)*(B*a^(k-117)+1) ≤ (B+1)*M^d := by
    unfold d
    rw [pow_add,←mul_assoc,mul_comm (B+1),mul_assoc,add_mul,one_mul]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left (le_max_right a c) _)
      (Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (le_max_left a c) _))
        (one_le_pow₀ hm))
  have he := rpow_le_rpow (by positivity) hM (show 0≤r by unfold r;positivity)
  unfold fieldMax at he
  rw [←rpow_natCast_mul (Nat.cast_nonneg M),show (k:ℝ)*r=d by unfold r;field_simp,
    rpow_natCast,mul_rpow (by positivity) (by positivity),←rpow_mul (Nat.cast_nonneg n)] at he
  apply lt_of_le_of_lt (Nat.cast_le.mpr hq) (lt_of_le_of_lt _ hn)
  push_cast
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left he (by positivity)

namespace Shore
open Symbols Certificate
abbrev test (Y : Condition k) (b : ℕ) :=
  Core.numbered (pattern (classOf Y) (allowance b))

theorem wide (hk : 10^40<k) (hu : 0<u) (hs : Strong Y b B) :
    ∀ᶠ n : ℕ in atTop, ∀ (w : ℕ) (G : SimpleGraph (Fin w)) (Z : Fin w → Prop),
      SplitAt G Z → CleanHost (test Y b) k 2 n (u*degree k n) G →
      ∃ (S T : Finset (Fin w)) (d : Bool),
        (∀ x∈S,Z x) ∧ (∀ x∈T,¬Z x) ∧ T=lines G S (threshold (sqrt n)) ∧
        fraction k u*n ≤ S.card ∧ Nonempty (View k B n u G S T d) := by
  have ht : 40000≤allowance b := by unfold allowance;omega
  filter_upwards [min_degree hk hu,region hk (classOf Y) ht,view hk hu hs] with n hn hr hv
  intro w G Z hz hh
  obtain ⟨s,q,T,p,V,hz',⟨r⟩⟩ := hr _ hn w G Z hz hh
  obtain ⟨t,he⟩ := full r
  obtain ⟨h₁,h₂⟩ := located t hz hz'
  obtain ⟨hm,d,h⟩ := hv _ G _ _ _ T p V t
  exact ⟨t.points,t.lines,d,h₁,h₂,he,hm,h⟩

theorem exclude (hk : 10^40<k) (hu : 0<u) (hv : 0<v) (hs : Strong Y b B) :
    ∀ᶠ n : ℕ in atTop, ∀ (w : ℕ) (G : SimpleGraph (Fin w)) (Z : Fin w → Prop),
      SplitAt G Z → CleanHost (test Y b) k 2 n (v*degree k n) G →
      ∀ (R L : Type) [Field R] [Fintype R] [Field L] [Fintype L]
        (D : Drawing G R) (E : Drawing G L) (a c : ℕ), 1≤a →
        (a:ℝ)^k ≤ fieldMax k n u → (c:ℝ)^k ≤ fieldMax k n u →
        (∀ (S : Finset (Fin w)), (∀ x∈S,Z x) →
          Sparse (fun x : ↥S => D.v x.val) (B*a^(k-117)+1)) →
        (∀ (S : Finset (Fin w)), (∀ x∈S,Z x) →
          Pencils (fun x : ↥S => E.v x.val) (c^(k-1))) → False := by
  have ht : 40000≤allowance b := by unfold allowance;omega
  have hw := tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [min_degree hk hv,region hk (classOf Y) ht,view hk hv hs,short hk hu hv B,
    hw.eventually (enough (show 2000000*(2*b+1)≤allowance b from le_rfl))]
    with n hn hr hV hq hc
  intro w G Z hz hh R L _ _ _ _ D E a c ha hx hy hf hg
  obtain ⟨s,q,T,p,V,hz',⟨r⟩⟩ := hr _ hn w G Z hz hh
  have h₁ := (located r hz hz').1
  obtain ⟨φ,U,hU⟩ := D.representation r hc
  obtain ⟨ψ,U',hU'⟩ := E.representation r hc
  have hd := Transfer.overlap (by omega : 1≤B*a^(k-117)+1) (hf _ h₁) (hg _ h₁)
    (point_faithful r hc) hU hU'
  have hm := (hV _ G _ _ _ T p V r).1
  rw [Fintype.card_coe] at hd
  exact (not_lt_of_ge (hm.trans (Nat.cast_le.mpr hd))) (hq a c ha hx hy)

end Shore
end Turaudit.Exact
