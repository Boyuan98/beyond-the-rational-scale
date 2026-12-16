module

public import Audit.IrrationalSharp

/-! The assertions immediately following Theorem 1.1. The realised irrational exponents approach 3/2 from below, through arbitrarily large admissible primes. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Result
open SimpleGraph Filter Topology
open scoped Classical
theorem alpha_limit : Tendsto alpha atTop (𝓝 (3/2)) := by
  apply tendsto_order.mpr
  constructor
  · intro b hb
    have ht : 0 < 3-2*b := by linarith
    obtain ⟨N,hN⟩ := exists_nat_gt (118/(3-2*b))
    filter_upwards [eventually_ge_atTop N,eventually_ge_atTop (119:ℕ)] with k hnk hk
    obtain ⟨hx,hx',_⟩ := xi_bounds (k:=k) (by omega)
    have hd := (den_bounds hk hx hx').1
    have hdp := (Nat.cast_nonneg k).trans_lt hd
    have he : 118 / (3-2*b) < den k (xi k) :=
      hN.trans ((show (N:ℝ) ≤ k by exact_mod_cast hnk).trans_lt hd)
    have hf : (117+xi k) / den k (xi k) < 3-2*b :=
      (div_lt_iff₀ hdp).mpr (by linarith [(div_lt_iff₀ ht).mp he])
    rw [← (normalise hk).2.2.2] at hf
    linarith
  · intro b hb
    filter_upwards [eventually_ge_atTop (119:ℕ)] with k hk
    exact (alpha_bounds hk).2.trans hb

theorem arbitrarily_close {b : ℝ} (hb : b < 3/2) (A : ℕ) :
    ∃ (k m : ℕ) (F : SimpleGraph (Fin m)),
      A < k ∧ Admissible k ∧ Shape F ∧ Irrational (alpha k) ∧
      b < alpha k ∧ 1 < alpha k ∧ alpha k < 3/2 ∧
      Lower (ex F) (alpha k) ∧ Upper (ex F) (alpha k) ∧
      Tendsto (rate (ex F)) atTop (𝓝 (alpha k)) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    (all.and ((tendsto_order.mp alpha_limit).1 b hb))
  obtain ⟨k,hp,hk,hr⟩ := choose_k (max (max N A) (10^40))
  obtain ⟨⟨h1,h2⟩,h3⟩ := (show (N<k ∧ A<k) ∧ 10^40 < k by simpa only [max_lt_iff] using hk)
  have ha : Admissible k := ⟨h3,hp,hr⟩
  obtain ⟨ha',hb'⟩ := hN k h1.le
  obtain ⟨m,F,ho,_,hs⟩ := ha' ha
  have he := alpha_bounds (show 119≤k by omega)
  exact ⟨k,m,F,h2,ha,ho.shape,ho.irrational,hb',he.1,he.2,
    hs (Or.inr Aux.ordinary),ho.upper,ho.log_limit⟩

end Turaudit.Result
