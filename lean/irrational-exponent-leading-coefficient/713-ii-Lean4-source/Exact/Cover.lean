module

public import Exact.Window

/-! An all-orders, two-error cover. The precision index grows sufficiently slowly with the target logarithm. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Exact
open Real Filter Topology Aux
open scoped Classical


theorem diagonal (P : ℕ → ℕ → Prop) (h : ∀ l, 0 < l → ∀ᶠ n in atTop, P n l) :
    ∃ a : ℕ → ℕ, Tendsto a atTop atTop ∧ ∀ᶠ n in atTop, P n (a n) := by
  let a := fun n => Nat.findGreatest (P n) n
  have ha : Tendsto a atTop atTop := by
    refine tendsto_atTop.2 fun l => ?_
    filter_upwards [h (l+1) (Nat.succ_pos l),eventually_ge_atTop (l+1)] with n hn hn'
    exact (Nat.le_succ l).trans (Nat.le_findGreatest hn' hn)
  refine ⟨a,ha,?_⟩
  filter_upwards [ha.eventually (eventually_gt_atTop 0)] with n hn
  exact Nat.findGreatest_of_ne_zero (P:=P n) (n:=n) rfl hn.ne'

variable {k J p₀ : ℕ} {T X : ℝ}
def D (k : ℕ) : ℝ := 6^64/xi k

theorem cover (hk : 119 ≤ k) (hJ : 0 < J) (p₀ : ℕ) (hT : 1 ≤ T) :
    ∀ᶠ X : ℝ in atTop, ∃ j r p : ℕ, J ≤ j ∧ GoodPower k p₀ (period k j) r p ∧
      X-1/T < log (size k j (p^r):ℝ) ∧ log (size k j (p^r):ℝ) ≤ X ∧
      log (size k j (p^r):ℝ)*(alpha k - alphaJ k j) ≤ D k/T := by
  obtain ⟨L,hL⟩ := eventually_atTop.mp (precise_power hk p₀ hT)
  let J' := max J L
  have ht : 0 < T := by linarith
  have htx := (tendsto_id : Tendsto (id : ℝ → ℝ) atTop atTop).const_mul_atTop ht
  have hw := Real.tendsto_sqrt_atTop.comp htx
  filter_upwards [hw.eventually (eventually_ge_atTop (period k (32*J'):ℝ)),
    htx.eventually (eventually_ge_atTop 0)] with X h1 hx
  change 0 ≤ T*X at hx
  have hk' : 0 < k := by omega
  obtain ⟨l,hl,hlb,hub⟩ := choose_multiple hk' (hJ.trans_le (le_max_left J L)) _ h1
  let j := 32*l
  have hj : J ≤ j := by have := (le_max_left J L).trans hl;unfold j;omega
  let s := period k j
  have hxl : (s:ℝ)^2 ≤ T*X := by
    change (s:ℝ) ≤ √(T*X) at hlb
    exact (pow_le_pow_left₀ (Nat.cast_nonneg _) hlb 2).trans (sq_sqrt hx).le
  have hxu : T*X ≤ (6:ℝ)^64*(s:ℝ)^2 := by
    change √(T*X) < (6:ℝ)^32*(s:ℝ) at hub
    have hb := pow_le_pow_left₀ (sqrt_nonneg _) hub.le 2
    rw [sq_sqrt hx,mul_pow,← pow_mul] at hb
    exact hb
  obtain ⟨r,p,hp,hlo,hhi⟩ := hL l ((le_max_right _ _).trans hl) _ hxl
  rw [← block_log] at hlo hhi
  refine ⟨j,r,p,hj,hp,hlo,hhi,?_⟩
  have hz := (xi_bounds hk').1
  have hs : (0:ℝ) < s := by exact_mod_cast (hJ.trans_le hj).trans_le (period_ge hk' j)
  obtain ⟨_,_,hd,hd'⟩ := alphaJ_error hk (hJ.trans_le hj)
  rw [le_div_iff₀ ht,mul_comm _ T,← mul_assoc]
  calc
    _ ≤ (6:ℝ)^64*(s:ℝ)^2 * (alpha k - alphaJ k j) :=
      mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_left hhi ht.le).trans hxu) hd.le
    _ ≤ (6:ℝ)^64*(s:ℝ)^2 * (1/(xi k * (s:ℝ)^2)) :=
      mul_le_mul_of_nonneg_left hd' (by positivity)
    _ = _ := by unfold D;field_simp

structure Terms where
  j : ℕ
  r : ℕ
  p : ℕ
deriving Inhabited

def Terms.M (z : Terms) (k : ℕ) : ℕ := size k z.j (z.p^z.r)
def Terms.Good (z : Terms) (k p₀ : ℕ) : Prop :=
  6 ≤ z.j ∧ GoodPower k p₀ (period k z.j) z.r z.p

theorem all_logs (hk : 119 ≤ k) (p₀ : ℕ) {X : ℕ → ℝ} (hX : Tendsto X atTop atTop) :
    ∃ z : ℕ → Terms, (∀ᶠ n in atTop, (z n).Good k p₀) ∧
      Tendsto (fun n => (z n).j) atTop atTop ∧
      Tendsto (fun n => X n - log ((z n).M k : ℝ)) atTop (𝓝 0) ∧
      Tendsto (fun n => log ((z n).M k : ℝ)*(alpha k - alphaJ k (z n).j)) atTop (𝓝 0) := by
  let P := fun (n l : ℕ) (z : Terms) =>
    z.Good k p₀ ∧ l ≤ z.j ∧
    X n-1/l < log (z.M k : ℝ) ∧ log (z.M k:ℝ) ≤ X n ∧
    log (z.M k:ℝ)*(alpha k - alphaJ k z.j) ≤ D k/l
  have hu : ∀ l : ℕ, 0 < l → ∀ᶠ n in atTop, ∃ z : Terms, P n l z := by
    intro l hl
    filter_upwards [hX.eventually (cover hk (by omega : 0 < max 6 l)
      p₀ (by exact_mod_cast hl : (1:ℝ) ≤ l))] with n hn
    obtain ⟨j,r,p,hj,hp,h₁,h₂,h₃⟩ := hn
    exact ⟨⟨j,r,p⟩,⟨(max_le_iff.mp hj).1,hp⟩,(max_le_iff.mp hj).2,h₁,h₂,h₃⟩
  obtain ⟨a,ha,h₀⟩ := diagonal (fun n l => ∃ z : Terms, P n l z) hu
  let z := fun n => if h : ∃ z : Terms, P n (a n) z then h.choose else default
  have hz : ∀ᶠ n in atTop, P n (a n) (z n) := by
    filter_upwards [h₀] with n hn
    dsimp [z];rw [dite_eq_left hn];exact hn.choose_spec
  have ht := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp ha
  refine ⟨z,hz.mono (fun _ h => h.1),
    tendsto_atTop_mono' _ (hz.mono (fun _ h => h.2.1)) ha,?_,?_⟩
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (ht.const_div_atTop 1) ?_ ?_
    · exact hz.mono fun n h => sub_nonneg.mpr h.2.2.2.1
    exact hz.mono fun n h => by simp only [Function.comp_apply];linarith [h.2.2.1]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (ht.const_div_atTop (D k)) ?_ (hz.mono fun n h => h.2.2.2.2)
  filter_upwards [hz] with n hn
  have hm : 0 < (z n).M k := pow_pos (pow_pos hn.1.2.2.1.pos _) _
  exact mul_nonneg (Real.log_nonneg (by exact_mod_cast hm))
    (alphaJ_error hk (by have := hn.1.1;omega : 0 < (z n).j)).2.2.1.le

end Turaudit.Exact
