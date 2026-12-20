module

public import Exact.Cover
public import Audit.LineBudget

/-! Precise asymptotic sizes of the plane, point supply and eligible line set. No graph argument is used here. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Exact
open Real Filter Topology Aux
open scoped Classical


variable {k j : ℕ} {t : ℝ}

def Terms.a (z : Terms) : ℕ := z.p^z.r
def Terms.q (z : Terms) (k : ℕ) : ℕ := Affine.q k z.j z.a
def Terms.B (z : Terms) (k : ℕ) : ℕ := Affine.lines k z.j z.a

theorem Terms.Good.big {z : Terms} {p₀ : ℕ} (h : z.Good k p₀) (hk : 119 ≤ k) :
    2 ≤ z.a ∧ z.j ≤ z.a := by
  have hr := h.2.1
  have h₁ := Nat.le_self_pow hr.ne' z.p
  have hs := period_ge (by omega : 0 < k) z.j
  refine ⟨h.2.2.1.two_le.trans h₁,hs.trans ?_⟩
  have h₂ := (max_lt_iff.mp (max_lt_iff.mp h.2.2.2.2).2).1
  exact ((Nat.le_mul_of_pos_right _ hr).trans
    (Nat.le_self_pow (by decide : 10 ≠ 0) _)).trans (h₂.le.trans h₁)

variable {a : ℕ}
theorem B_bound (hk : 119 ≤ k) (hj : 0 < j) (ha : 2 ≤ a) :
    1-2/(a:ℝ) ≤ (Affine.lines k j a : ℝ)/size k j a ∧
      (Affine.lines k j a : ℝ)/size k j a ≤ 1 := by
  have haa : 0 < a := by omega
  have hM : (0:ℝ) < size k j a := by unfold size;positivity
  have hab : (0:ℝ) < a := by positivity
  refine ⟨?_, (div_le_one hM).mpr (by exact_mod_cast (Affine.line_count hk hj ha).1)⟩
  have hd : d j < period k j := (approx_bounds (k:=k) (by omega) hj).2.1
  let m := a^period k j
  have hp : 0 < m := pow_pos haa _
  have hm : a ≤ m := Nat.le_self_pow (by omega) _
  have hq : a*m ≤ Affine.q k j a :=
    (Nat.mul_le_mul_right _ hm).trans ((sq m).symm.le.trans
      (Nat.pow_le_pow_right hp (by omega)))
  have hi : a ≤ Affine.inputs k j a := Nat.le_self_pow (by omega) _
  have hU : m ≤ Affine.q k j a := (Nat.le_mul_of_pos_left _ haa).trans hq
  have hV : 1 ≤ Affine.inputs k j a := (by omega : 1≤a).trans hi
  rw [le_div_iff₀ hM,Affine.exact_size hk hj, Affine.lines,
    Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hU, Nat.cast_sub hV,
    Nat.cast_one]
  have hq' : (a:ℝ)*m ≤ Affine.q k j a := by exact_mod_cast hq
  have hi' : (a:ℝ) ≤ Affine.inputs k j a := by exact_mod_cast hi
  have hM' : (m:ℝ) ≤ Affine.q k j a := by exact_mod_cast hU
  generalize (Affine.q k j a:ℝ) = q at *
  generalize (Affine.inputs k j a:ℝ) = u at *
  have hu : 0 ≤ u := hab.le.trans hi'
  have hq0 : 0 ≤ q := (Nat.cast_nonneg _).trans hM'
  have h₁ : (1-2/(a:ℝ))*(q*u) ≤ (q-m)*(u-1) := by
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right hq' hu,
      mul_le_mul_of_nonneg_left hi' hq0,
      show 0 ≤ (a:ℝ)*m by positivity]
  convert mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg (α:=ℝ) (Affine.stars k j a)) using 1 <;>
    (try unfold m) <;> ring

theorem plane_power (hk : 119 ≤ k) (hj : 0 < j) (ha : 0 < a) :
    (Affine.q k j a:ℝ) = (size k j a:ℝ)^(2-alpha k) *
      exp (log (size k j a:ℝ)*(alpha k-alphaJ k j)) := by
  have hM : (0:ℝ) < size k j a := by unfold size;positivity
  have hq : (0:ℝ) < Affine.q k j a := by unfold Affine.q;positivity
  rw [Real.rpow_def_of_pos hM,←exp_add,show log (size k j a:ℝ)*(2-alpha k)+
      log (size k j a:ℝ)*(alpha k-alphaJ k j) =
    log (size k j a:ℝ)*2 - log (size k j a:ℝ)*alphaJ k j by ring,
    Real.exp_sub,←Real.rpow_def_of_pos hM,←Real.rpow_def_of_pos hM,
    Affine.exact_power hk hj ha, Real.rpow_two]
  field_simp

theorem sizes (hk : 119 ≤ k) (p₀ : ℕ) (ht : 0 < t) :
    ∃ z : ℕ → Terms, (∀ᶠ n in atTop, (z n).Good k p₀) ∧
      Tendsto (fun n => (z n).a) atTop atTop ∧
      Tendsto (fun n => ((z n).M k:ℝ)/n) atTop (𝓝 t) ∧
      Tendsto (fun n => ((z n).B k:ℝ)/n) atTop (𝓝 t) ∧
      Tendsto (fun n => ((z n).q k:ℝ)/(n:ℝ)^(2-alpha k)) atTop (𝓝 (t^(2-alpha k))) := by
  let X := fun n : ℕ => log (t*n)
  have hX : Tendsto X atTop atTop :=
    tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop ht)
  obtain ⟨z,hz,hj,hlog,herr⟩ := all_logs hk p₀ hX
  have ha : Tendsto (fun n => (z n).a) atTop atTop :=
    tendsto_atTop_mono' _ (hz.mono fun _ h => (h.big hk).2) hj
  have hm : Tendsto (fun n => ((z n).M k:ℝ)/n) atTop (𝓝 t) := by
    have h := (hlog.neg.rexp.const_mul t)
    rw [neg_zero,exp_zero,mul_one] at h
    refine h.congr' ?_
    filter_upwards [hz,eventually_gt_atTop (0:ℕ)] with n hn hn'
    have h₁ : (0:ℝ)<(z n).M k := by
      exact_mod_cast (pow_pos (pow_pos hn.2.2.1.pos (z n).r) (width k (z n).j))
    simp only [X,neg_sub,Real.exp_sub,Real.exp_log h₁,Real.exp_log (by positivity : 0<t*n)]
    field_simp
  have hb : Tendsto (fun n => ((z n).B k:ℝ)/(z n).M k) atTop (𝓝 1) := by
    have h := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp ha
    have h₁ := (tendsto_const_nhds (x:=(1:ℝ)) (f:=(atTop : Filter ℕ))).sub (h.const_div_atTop 2)
    rw [sub_zero] at h₁
    have hd := hz.mono fun n hv =>
      B_bound hk (by have := hv.1;omega : 0 < (z n).j) (hv.big hk).1
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' h₁ tendsto_const_nhds
      (hd.mono fun _ h' => h'.1) (hd.mono fun _ h' => h'.2)
  refine ⟨z,hz,ha,hm,?_,?_⟩
  · have h := hb.mul hm
    rw [one_mul] at h
    refine h.congr' ?_
    filter_upwards [hz] with n hn
    have h₁ : (0:ℝ)<(z n).M k := by
      exact_mod_cast (pow_pos (pow_pos hn.2.2.1.pos (z n).r) (width k (z n).j))
    exact div_mul_div_cancel₀ h₁.ne'
  have h := (hm.rpow_const (p:=2-alpha k) (Or.inl ht.ne')).mul herr.rexp
  rw [exp_zero,mul_one] at h
  refine h.congr' ?_
  filter_upwards [hz] with n hn
  rw [Real.div_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _), Terms.q,
    plane_power hk (by have := hn.1;omega) (by have := (hn.big hk).1;omega)]
  unfold Terms.M Terms.a
  ring

end Turaudit.Exact
