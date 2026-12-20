module

public import Exact.Cap

/-! Uniform o(n^α) removal of the degree cap in arbitrary simple hosts. The bipartite half-cut enters only the coarse estimate used on small vertex sets. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Exact
open SimpleGraph Finset Filter Real Cap
open scoped Classical

variable {a c d q t z : ℝ} {W : Type} {F : SimpleGraph W}

theorem coeff_small (ha : 1<a) : coeff a<4 := by
  rw [←opt_val ha]
  obtain ⟨h,h'⟩ := opt_range ha
  have h₀ := Real.rpow_le_one h.le h'.le (sub_nonneg.mpr ha.le)
  linarith [mul_le_mul_of_nonneg_left h₀ (sub_nonneg.mpr h'.le)]

theorem shrink (ha : 1<a) (had : a<1+d) (_ht : 0<t) :
    ∀ᶠ n : ℕ in atTop, ∀ s : ℕ, (s:ℝ)*cap n d ≤ 8*(n:ℝ)^a →
      0<s → t*(n:ℝ)*((2*s:ℕ):ℝ)^a ≤ (s:ℝ)*(n:ℝ)^a := by
  have tq := tendsto_rpow_atTop (sub_pos.mpr ha)
  obtain ⟨q,hq,hq'⟩ := ((eventually_gt_atTop (0:ℝ)).and
    (tq.eventually (eventually_ge_atTop (t*(2:ℝ)^a)))).exists
  filter_upwards [eventually_gt_atTop 0, floor_estimate (by linarith) had hq]
    with n hn hh
  intro s hs hs0
  have hsn := hh s hs
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  have hs' : (0:ℝ)<s := by exact_mod_cast hs0
  have hpow : t*(2:ℝ)^a*(s:ℝ)^(a-1) ≤ (n:ℝ)^(a-1) := by
    calc
      _ ≤ q^(a-1) * (s:ℝ)^(a-1) := by gcongr
      _ = ((s:ℝ)*q)^(a-1) := by rw [Real.mul_rpow hs'.le hq.le,mul_comm]
      _ ≤ _ := Real.rpow_le_rpow (by positivity) hsn (by linarith)
  rw [rpow_sub hs',rpow_one,rpow_sub hn',rpow_one] at hpow
  field_simp at hpow
  rw [Nat.cast_mul,Nat.cast_ofNat,Real.mul_rpow (by norm_num) hs'.le]
  linarith

def LocalUpper (F : SimpleGraph W) (a d c : ℝ) := ∀ t : ℝ, c<t →
  ∀ᶠ n : ℕ in atTop, ∀ G : SimpleGraph (Fin n), F.Free G →
    (∀ x, G.degree x ≤ cap n d) → (G.edgeFinset.card:ℝ) ≤ t*(n:ℝ)^a

theorem lift_upper (hF : Shape F) (ha : 1<a) (had : a<1+d)
    (hc : 0<c) (hc' : c<4) (hu : LocalUpper F a d c) (hz : c<z) :
    ∀ᶠ n : ℕ in atTop, ex F n ≤ z*(n:ℝ)^a := by
  have hB : ∀ᶠ n in atTop, BoundedAt F a d n :=
    (hu 4 hc').mono (fun _ h J hf _ => h J hf)
  obtain ⟨C,hC,hall⟩ := uncap hF ha had hB
  obtain ⟨r,hr,hr'⟩ := exists_between hz
  have he : 0<z-r := sub_pos.mpr hr'
  have hp : 0<C := by linarith
  have hq : 0<C/(z-r) := by positivity
  have hz' := hc.trans hz
  filter_upwards [eventually_gt_atTop 0,hu r hr,hu 4 hc',shrink ha had hq]
    with n hn hrn h4 hs
  have hiff := extremalNumber_le_iff_of_nonneg (V := Fin n) F (by positivity : 0≤z*(n:ℝ)^a)
  rw [Fintype.card_fin] at hiff
  apply hiff.mpr
  have per_host (G : SimpleGraph (Fin n)) (hg : F.Free G) : (G.edgeFinset.card:ℝ)≤z*(n:ℝ)^a := by
    obtain ⟨J,hJG,hd,hmax⟩ := truncate G (cap n d)
    have hJ : F.Free J := fun h => hg (h.trans_le hJG)
    have hj := hrn J hJ hd
    let s := (saturated J (cap n d)).card
    let e := G.edgeFinset.card - J.edgeFinset.card
    have hse := omitted hF hg hJG hmax
    rw [Fintype.card_fin] at hse
    change (s = 0 → e = 0) ∧ s * e ≤ n * extremalNumber (2*s) F at hse
    have hs' : (s:ℝ)*cap n d ≤ 8*(n:ℝ)^a := by
      have hh : (s:ℝ)*cap n d ≤ 2*J.edgeFinset.card := by exact_mod_cast saturation_size J (cap n d)
      linarith [h4 J hJ hd]
    have he' : (e:ℝ) ≤ (z-r)*(n:ℝ)^a := by
      by_cases h : s=0
      · rw [hse.1 h,Nat.cast_zero]
        positivity
      have hs0 : 0<s := Nat.pos_of_ne_zero h
      have hm := hs s hs' hs0
      have h₁ : (C/(z-r))*(z-r)=C := div_mul_cancel₀ _ he.ne'
      have h₂ := mul_le_mul_of_nonneg_left hm he.le
      rw [←mul_assoc,←mul_assoc,mul_comm (z-r) (C/(z-r)),h₁] at h₂
      have hh : (s:ℝ)*e ≤ (n:ℝ)*ex F (2*s) := by unfold ex; exact_mod_cast hse.2
      have hl := hh.trans (mul_le_mul_of_nonneg_left (hall (2*s) (by omega)) (Nat.cast_nonneg _))
      apply (mul_le_mul_iff_right₀ (by positivity : (0:ℝ)<s)).mp
      linarith only [h₂,hl]
    have hsum : (e:ℝ) + J.edgeFinset.card = G.edgeFinset.card := by
      exact_mod_cast (Nat.sub_add_cancel (card_le_card (edgeFinset_subset_edgeFinset.mpr hJG)))
    linarith only [hsum,hj,he']
  intro G inst hg
  have he : (Core.edges G:ℝ) ≤ z*(n:ℝ)^a := per_host G hg
  have hu' : G.edgeFinset.card = Core.edges G := by
    unfold Core.edges
    apply congrArg Finset.card
    ext e
    simp only [mem_edgeFinset]
  rw [hu']
  exact he

end Turaudit.Exact
