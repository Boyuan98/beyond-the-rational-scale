module

public import Audit.AuxPrime
public import Audit.Reduction

/-! The alternative all-order cover for the enlarged model class.
The graph must be fixed AFTER choosing this class. The ordinary PNT
and all substantive geometry/combinatorics are explicit hypotheses. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Aux
open Real Filter SimpleGraph
open scoped Classical

variable {m l k J p₀ : ℕ} {c : ℝ} {M : GraphClass} {R : Relation}
  {F : SimpleGraph (Fin m)} {H : SimpleGraph (Fin l)}

def ExtendedSupply (M : GraphClass) (k J p₀ : ℕ) (c : ℝ) : Prop :=
  ∀ j : ℕ, J ≤ j → ∀ r p : ℕ, GoodPower k p₀ (period k j) r p →
    ∃ m : ℕ, ∃ G : SimpleGraph (Fin m), m ≤ 4 * size k j (p^r) ∧ M m G ∧
      c * (size k j (p^r):ℝ)^alphaJ k j ≤ (G.edgeFinset.card:ℝ)

theorem close_loss {q n j : ℕ} (hk : 119 ≤ k) (hj : 0 < j)
    (hx : budget n ≤ (6:ℝ)^64*(period k j:ℝ)^2)
    (hm : budget n-1 < (width k j:ℝ)*log q) :
    log n*alpha k - log (size k j q:ℝ)*alphaJ k j ≤
      (6:ℝ)^64/xi k + log 4*alpha k + 3/2 := by
  have hk' : 0 < k := by omega
  have hz := (xi_bounds hk').1
  have hp : (0:ℝ) < period k j := by exact_mod_cast hj.trans_le (period_ge hk' j)
  obtain ⟨ha,ha',hd,hd'⟩ := alphaJ_error hk hj
  have herr : budget n * (alpha k - alphaJ k j) ≤ (6:ℝ)^64 / xi k := by
    calc
      _ ≤ (6:ℝ)^64*(period k j:ℝ)^2 * (alpha k - alphaJ k j) :=
        mul_le_mul_of_nonneg_right hx hd.le
      _ ≤ (6:ℝ)^64*(period k j:ℝ)^2 * (1/(xi k * (period k j:ℝ)^2)) :=
        mul_le_mul_of_nonneg_left hd' (by positivity)
      _ = _ := by field_simp
  rw [← block_log] at hm
  have hround : (budget n - log (size k j q:ℝ)) * alphaJ k j ≤ 3/2 := by
    calc
      _ ≤ 1*alphaJ k j :=
        mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      _ ≤ _ := by linarith
  unfold budget at herr hround
  linarith

theorem cover (hk : 119 ≤ k) (hJ : 0 < J) (p₀ : ℕ) (hPNT : OrdinaryPNT) :
    ∀ᶠ n : ℕ in atTop, ∃ j r p : ℕ, J ≤ j ∧ GoodPower k p₀ (period k j) r p ∧
      4*size k j (p^r) ≤ n ∧
      log n*alpha k-log (size k j (p^r):ℝ)*alphaJ k j ≤
        (6:ℝ)^64 / xi k + log 4*alpha k + 3/2 := by
  obtain ⟨L,hL⟩ := eventually_atTop.mp (choose_power hk p₀ (windows hPNT))
  let J' := max J L
  have ht := Real.tendsto_sqrt_atTop.comp budget_tendsto
  filter_upwards [ht.eventually (eventually_ge_atTop (period k (32*J'):ℝ)),
    budget_tendsto.eventually (eventually_ge_atTop 0),
    eventually_gt_atTop (0:ℕ)] with n h1 hx hn
  have hk' : 0 < k := by omega
  obtain ⟨j,hj,hl,hu⟩ := choose_multiple hk' (hJ.trans_le (le_max_left J L)) _ h1
  have hj' : J ≤ 32*j := by have := (le_max_left J L).trans hj;omega
  let s := period k (32*j)
  have hxl : (s:ℝ)^2 ≤ budget n := by
    change (s:ℝ) ≤ √(budget n) at hl
    exact (pow_le_pow_left₀ (Nat.cast_nonneg _) hl 2).trans (sq_sqrt hx).le
  have hxu : budget n ≤ (6:ℝ)^64*(s:ℝ)^2 := by
    change √(budget n) < (6:ℝ)^32*(s:ℝ) at hu
    have hb := pow_le_pow_left₀ (sqrt_nonneg _) hu.le 2
    rw [sq_sqrt hx,mul_pow,← pow_mul] at hb
    exact hb
  obtain ⟨r,p,hp,hlo,hhi⟩ := hL j ((le_max_right _ _).trans hj) _ hxl
  exact ⟨32*j,r,p,hj',hp,fits (pow_pos hp.2.1.pos _) hn hhi,
    close_loss hk (hJ.trans_le hj') hxu hlo⟩

theorem lower (hk : 119 ≤ k) (hJ : 0 < J) (hc : 0 < c)
    (hF : Shape F) (hM : ExtendedSupply M k J p₀ c)
    (hfree : ∀ v G, M v G → F.Free G) (hPNT : OrdinaryPNT) : Lower (ex F) (alpha k) := by
  let D := (6:ℝ)^64 / xi k + log 4*alpha k + 3/2
  refine ⟨c*exp (-D),by positivity,?_⟩
  filter_upwards [cover hk hJ p₀ hPNT,eventually_gt_atTop (0:ℕ)] with n hn hn'
  obtain ⟨j,r,p,hj,hp,hfit,hloss⟩ := hn
  obtain ⟨v,G,hv,hG,he⟩ := hM j hj r p hp
  have hm : 0 < size k j (p^r) := pow_pos (pow_pos hp.2.1.pos _) _
  apply le_trans _ (he.trans (pad_bound hF (hfree _ _ hG) (hv.trans hfit)))
  rw [Real.rpow_def_of_pos (by exact_mod_cast hn' : (0:ℝ) < n),
    Real.rpow_def_of_pos (by exact_mod_cast hm : (0:ℝ) < size k j (p^r)),
    mul_assoc,← Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by unfold D;linarith)) hc.le

theorem sharp (hk : 10^40 < k) (hJ : 0 < J) (hc : 0 < c)
    (hF : Shape F) (hM : ExtendedSupply M k J p₀ c)
    (hcount : Counting k R) (hH : ∀ v G, M v G → H.Free G)
    (hplane : Plane H k (1000*m) R)
    (hforce : ∀ v G, M v G → F ⊑ G → H ⊑ G)
    (hclean : Cleaning F H k (1000*m)) (hPNT : OrdinaryPNT) :
    Lower (ex F) (alpha k) ∧ Upper (ex F) (alpha k) := by
  have hfree : ∀ v G, M v G → F.Free G :=
    fun v G hv h => hH v G hv (hforce v G hv h)
  exact ⟨lower (by omega) hJ hc hF hM hfree hPNT,upper_of_inputs hk hF hcount hplane hclean⟩

end Turaudit.Aux
