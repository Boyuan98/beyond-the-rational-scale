module

public import Audit.Upper

/-! The numerical part of the three-proposition reduction. Assuming a
counterexample with e(J)>4 n^alpha makes the q and h comparisons strict. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit
open Filter Real

def eta (k : ℕ) : ℝ := 1 / Real.sqrt k
def delta (k : ℕ) : ℝ := 1 / Real.sqrt (Real.sqrt k)
def gamma (k : ℕ) : ℝ := 1 / (20*(k:ℝ)^2)
def beta (k : ℕ) : ℝ := ((k:ℝ)-117)/k - gamma k
def degreePower (k : ℕ) := (1 + eta k)/2
def minPower (k : ℕ) := (1 - eta k)/2

theorem scale_exponents {k : ℕ} (hk : 10^40 < k) :
    0 < beta k ∧ beta k < nu k ∧ minPower k < alpha k - 1 ∧
    alpha k < 1 + degreePower k ∧ (2-alpha k)*nu k = alpha k - 1 := by
  have h : 119 ≤ k := by omega
  have h₁ : (119:ℝ) ≤ k := by exact_mod_cast h
  have hk' : 0 < k := by omega
  have h₂ : (0:ℝ) < k := by exact_mod_cast hk'
  obtain ⟨hx,hx',hgap⟩ := xi_bounds hk'
  have hd := (den_bounds h hx hx').1
  have hD := h₂.trans hd
  have hs : 236 < Real.sqrt k := by
    rw [Real.lt_sqrt (by norm_num)]
    exact_mod_cast (show 236^2 < k by omega)
  have hr := Real.sq_sqrt h₂.le
  have hsmall : (117 + xi k)/den k (xi k) < eta k/2 := by
    unfold eta
    have hs' : 0 < Real.sqrt k := by positivity
    field_simp
    nlinarith
  obtain ⟨hn,_,hnorm,herr⟩ := normalise h
  refine ⟨?_,?_,?_,?_,?_⟩
  · unfold beta gamma
    field_simp
    nlinarith
  · unfold beta gamma nu
    field_simp at hgap ⊢
    linarith
  · unfold minPower; linarith [show 0 < eta k by unfold eta; positivity]
  · unfold degreePower eta
    linarith [(alpha_bounds h).2,show 0 < 1 / Real.sqrt k by positivity]
  · rw [hnorm]
    field_simp
    ring

theorem growth {k : ℕ} (hk : 10^40 < k) :
    ∀ᶠ q : ℝ in atTop, q^(beta k)+1 ≤ q^(nu k) := by
  obtain ⟨hp,hl,_⟩ := scale_exponents hk
  have h := tendsto_rpow_atTop (sub_pos.mpr hl)
  filter_upwards [h.eventually (eventually_ge_atTop 2),eventually_ge_atTop (1:ℝ)]
    with q hq h1
  have he := Real.one_le_rpow h1 hp.le
  have hm := mul_le_mul_of_nonneg_right hq (show 0 ≤ q^(beta k) by linarith)
  rw [← Real.rpow_add (by linarith : 0 < q),sub_add_cancel] at hm
  linarith

/-- Field, point set, line set, number of points on a designated line. -/
abbrev Relation := ℕ → ℕ → ℕ → ℕ → Prop

def Counting (k : ℕ) (R : Relation) : Prop :=
  ∀ᶠ q : ℕ in atTop, ∀ P L t : ℕ, R q P L t →
    (q:ℝ)^(1+beta k) ≤ P → (q:ℝ)^(1+beta k) ≤ L →
    (q:ℝ)^(beta k)+1 ≤ t → (L:ℝ) ≤ (q:ℝ)^(den k (xi k)/k)

def Recovered (R : Relation) (n : ℕ) (h : ℝ) : Prop :=
  ∃ q P L t : ℕ, R q P L t ∧ (n:ℝ)^(0.49:ℝ) ≤ q ∧ (q:ℝ) ≤ 2*n/h ∧
    h*q/2 ≤ P ∧ h*q/2 ≤ L ∧ h/2 ≤ t

theorem no_large_recovery {k : ℕ} {R : Relation} (hk : 10^40 < k)
    (hR : Counting k R) :
    ∀ᶠ n : ℕ in atTop, ∀ h : ℝ, 2*(n:ℝ)^(alpha k - 1) < h → ¬ Recovered R n h := by
  have h119 : 119 ≤ k := by omega
  obtain ⟨hβ,hβν,_,_,heq⟩ := scale_exponents hk
  obtain ⟨hν,hD,_⟩ := normalise h119
  obtain ⟨Q,hQ⟩ := eventually_atTop.mp hR
  obtain ⟨Q',hQ'⟩ := eventually_atTop.mp (growth hk)
  have ht := (tendsto_rpow_atTop (show (0:ℝ)<0.49 by norm_num)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_gt_atTop 0, ht.eventually (eventually_ge_atTop (Q:ℝ)),
    ht.eventually (eventually_ge_atTop Q')] with n hn h1 h2
  intro h hh
  rintro ⟨q,P,L,t,hr,hlo,hhi,hp,hl,ht⟩
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have hq0 : (0:ℝ) < q := lt_of_lt_of_le (by positivity) hlo
  have hq : Q ≤ q := by exact_mod_cast (le_trans h1 hlo)
  have hqa := hQ' _ (le_trans h2 hlo)
  have hh0 : 0 < h := (show 0 < 2*(n:ℝ)^(alpha k-1) by positivity).trans hh
  have hqle : (q:ℝ) ≤ (n:ℝ)^(2-alpha k) := by
    apply hhi.trans
    rw [div_le_iff₀ hh0]
    calc
      _ = (n:ℝ)^(2-alpha k) * (2*(n:ℝ)^(alpha k-1)) := by
        rw [mul_left_comm, ← rpow_add hn0,show 2-alpha k+(alpha k-1) = 1 by ring,rpow_one]
      _ ≤ _ := by gcongr
  have hnu : (q:ℝ)^(nu k) < h/2 := by
    have hb := rpow_le_rpow hq0.le hqle hν.le
    rw [← rpow_mul hn0.le,heq] at hb
    linarith
  have hlow : (q:ℝ)^(1+beta k) ≤ h*q/2 := by
    rw [Real.rpow_add hq0,rpow_one]
    nlinarith [mul_le_mul_of_nonneg_left (show (q:ℝ)^(beta k) ≤ h/2 by linarith) hq0.le]
  have hcount := hQ q hq P L t hr (hlow.trans hp) (hlow.trans hl) (by linarith)
  rw [← hD,rpow_add hq0,rpow_one] at hcount
  nlinarith [mul_lt_mul_of_pos_left hnu hq0]

end Turaudit
