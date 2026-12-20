module

public import Exact.Opt
public import Audit.PlaneLower
public import Audit.LevelAbundance

/-! Ordinary Turán numbers of a fixed connected obstruction. No analytic, graph-theoretic or geometric premise other than point abundance. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Exact
open Real Filter Topology PlaneModel SimpleGraph Finset
open scoped Classical


variable {k p₀ n j a : ℕ} {Y : Condition k} {t : ℝ}

theorem Affine_estimate {K : Type} [Field K] [Fintype K] (P L : Finset (K × K))
    (hn : P.card + L.card = n) :
    (P.card:ℝ)*L.card/Fintype.card K - n*√(Fintype.card K:ℝ) ≤
      ((Affine.coded P L).edgeFinset.card:ℝ) := by
  have hh : (Affine.coded P L).edgeFinset.card = (Affine.G P L).edgeFinset.card := by
    unfold Affine.coded
    rw [← card_edgeFinset_map (Fintype.equivFin (P ⊕ L)).toEmbedding (Affine.G P L)]
    congr 1
    ext e
    simp only [mem_edgeFinset]
  rw [hh]
  apply le_trans _ (Affine.edge_lower P L)
  have h : (P.card:ℝ) ≤ n := by exact_mod_cast (show P.card ≤ n by omega)
  have h' : (L.card:ℝ) ≤ n := by exact_mod_cast (show L.card ≤ n by omega)
  have hsq := (Affine.mixing P L).trans
    (show (Fintype.card K:ℝ)*P.card*L.card ≤ (n*√(Fintype.card K:ℝ))^2 by
      rw [mul_pow,Real.sq_sqrt (by positivity),sq,mul_comm (_*_) (Fintype.card K:ℝ),mul_assoc]
      gcongr)
  have hf := (abs_le_of_sq_le_sq' hsq (by positivity)).1
  linarith

theorem room (hk : 119 ≤ k) (hj : 0 < j) (_ha : 2 ≤ a) :
    a*size k j a ≤ (a^period k j)^(2*k-117) := by
  have hd := (approx_bounds (k:=k) (by omega) hj).1
  have h := width_pos hk hj
  unfold width at h
  rw [size,width,←pow_mul]
  calc
    _ ≤ a^d j * a^(period k j * (2*k-117)-d j) :=
      Nat.mul_le_mul_right _ (Nat.le_self_pow hd.ne' a)
    _ = _ := by rw [←pow_add,Nat.add_sub_of_le (by omega)]

theorem actual (hy : Abundant Y p₀) (hk : Admissible k) (b : ℕ) {z : Terms}
    (hz : z.Good k p₀) (hb : z.B k ≤ n) (hroom : 2*n ≤ z.a*z.M k) :
    ((n:ℝ)-z.B k)*z.B k/(z.q k:ℝ) - n*√(z.q k:ℝ) ≤ ex (fixed hk Y b) n := by
  have hw : 240≤k := by have := hk.1;omega
  have hj : 0 < z.j := by have := hz.1;omega
  have hp := hz.2
  obtain ⟨a,hc,hl,hs⟩ := LabBuilder.laboratory_power (by omega : 0<k) hz.1 hp
  obtain ⟨T,rfl⟩ := extend hk.2.1 (by omega) hp.2.1 a
  obtain ⟨S,hr,hs'⟩ := hy T z.p hp.2.1 (max_lt_iff.mp hp.2.2.2).1 hc
  rw [hl] at hr
  have h₁ : n ≤ S.card := by
    have h₂ := hroom.trans ((room (by omega : 119 ≤ k) hj (hz.big (by omega)).1).trans hr)
    omega
  obtain ⟨P,hP,he⟩ := exists_subset_card_eq (show n-z.B k ≤ S.card by omega)
  have hL : T.lines.card = z.B k := T.numerical hl hs
  have hq : Fintype.card T.K = z.q k := T.card.trans (by rw [hl];rfl)
  have hfree := avoids hk b _ (Affine.coded P T.lines) (Y:=Y)
    ⟨T.model P,⟨T,P,hs' P hP,rfl⟩,T.embeds P⟩
  have hcard : P.card+T.lines.card=n := by omega
  have hv := pad_bound (Suitable.shape hk (classOf Y) b) hfree
    (show Fintype.card (P ⊕ T.lines) ≤ n by rw [Fintype.card_sum,Fintype.card_coe,
      Fintype.card_coe,hcard])
  have h := (Affine_estimate P T.lines hcard).trans hv
  rw [he,hL,hq,Nat.cast_sub hb] at h
  exact h

theorem lower_at (hy : Abundant Y p₀) (hk : Admissible k) (b : ℕ)
    (ht : 0 < t) (ht' : t < 1) :
    ∀ x : ℝ, x < (1-t)*t^(alpha k-1) →
      ∀ᶠ n : ℕ in atTop, x < ex (fixed hk Y b) n / (n:ℝ)^alpha k := by
  have hw : 240 ≤ k := by have := hk.1;omega
  obtain ⟨z,hz,ha,hm,hb,hq⟩ := sizes (by omega : 119≤k) p₀ ht
  have hA : Tendsto (fun n : ℕ => ((n:ℝ)-(z n).B k)/n) atTop (𝓝 (1-t)) := by
    refine (hb.const_sub 1).congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    rw [sub_div,div_self (by positivity : (n:ℝ) ≠ 0)]
  have he := mixture (alpha_large hw) ht (fun n => Nat.cast_nonneg ((z n).q k)) hA hb hq
  have ha' := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp ha
  intro x hx
  filter_upwards [hz,he.eventually (lt_mem_nhds hx),hb.eventually (gt_mem_nhds ht'),
    hm.eventually (lt_mem_nhds (show t/2<t by linarith)),
    ha'.eventually (eventually_ge_atTop (4/t)),eventually_gt_atTop (0:ℕ)]
    with n hn hne hnb hnm hna hn'
  have hnn : (0:ℝ) < n := by positivity
  have hbn : (z n).B k ≤ n := by exact_mod_cast ((div_lt_one hnn).mp hnb).le
  have hmn : 2*n ≤ (z n).a*(z n).M k := by
    have h' := mul_le_mul hna (le_of_lt hnm) (by positivity)
      (by simp only [Function.comp_apply];positivity)
    have hh : 4/t * (t/2) = 2 := by field_simp; norm_num
    rw [hh] at h'
    simp only [Function.comp_apply,← mul_div_assoc] at h'
    exact_mod_cast (le_div_iff₀ hnn).mp h'
  exact lt_of_lt_of_le hne (div_le_div_of_nonneg_right
    (actual hy hk b hn hbn hmn) (by positivity))

theorem lower (hy : Abundant Y p₀) (hk : Admissible k) (b : ℕ) :
    ∀ x : ℝ, x < coeff (alpha k) →
      ∀ᶠ n : ℕ in atTop, x < ex (fixed hk Y b) n / (n:ℝ)^alpha k := by
  have hα := (alpha_bounds (by have := hk.1;omega : 119 ≤ k)).1
  rw [←opt_val hα]
  exact lower_at hy hk b (opt_range hα).1 (opt_range hα).2

theorem level_lower (hk : Admissible k) [NeZero k] (f : Level.System k) (c b : ℕ) :
    ∀ x : ℝ, x < (alpha k-1)^(alpha k-1)/(alpha k)^alpha k →
      ∀ᶠ n : ℕ in atTop,
        x < (extremalNumber n (fixed hk (Level.same f c) b):ℝ) / (n:ℝ)^alpha k :=
  lower (Level.abundant f c) hk b

end Turaudit.Exact
