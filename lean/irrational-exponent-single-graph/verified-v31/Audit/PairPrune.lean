module

public import Audit.PairReady

/-! Nonempty core of the ordered large-codegree pairing graph. Input
bounds are powers with arbitrarily small slack, output label sparsity
has a fixed positive exponent independent of n and the position. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Pairing
open Finset Filter Real Topology PowScale
open scoped Classical
variable {X I : ℕ → Type*} [∀ n, Fintype (X n)] (b : Base)
    (D : ∀ n, Board (X n) (I n)) (T : ∀ n, Finset (Edge (X n) (I n)))
    (K g : ℕ → ℕ) {r s κ e G : ℝ}

theorem charge_bound (h : WalkData b D T K g r s κ e G)
    {z : ℝ} (hz : 0 < z) :
    ∀ᶠ n in atTop, ∀ j, 10*((T n |>.image (state j)).card:ℝ)*
      b.N n^(Large.avg κ e G-z/2) ≤ (T n).card := by
  have hl := ((constant b 10 (by norm_num)).mul (state_scale b D T K g h)).mul
    (power b (Large.avg κ e G-z/2))
  have hcomp := hl.lt h.pairs (by unfold Large.avg Large.pairs; linarith)
  filter_upwards [hcomp,h.legal,h.bounds,b.pos] with n hc he hb hn
  intro j
  have h₁ := used_states (D n) (T n) (g n) (fun E hE => ⟨he _ hE,(hb _ hE).2⟩) j
  exact le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₁
    (show (0:ℝ) ≤ 10 by norm_num)) (rpow_nonneg hn.le _)) hc.le

theorem both_small (h : WalkData b D T K g r s κ e G) :
    ∃ z : ℝ, 0 < z ∧ ∀ᶠ n in atTop, ∃ A : Finset (Edge (X n) (I n)),
      A ⊆ T n ∧ (T n).card ≤ 2*A.card ∧
      (∀ a j i, ((fibre A a j i).card:ℝ) ≤ b.N n^(Large.avg κ e G-z)) ∧
      ((K n*(D n).p:ℕ):ℝ)^2 ≤ b.N n^(Large.avg κ e G-z) := by
  obtain ⟨ε,hε,hw⟩ := witness_saving b D T h.toLargeData
  let z := min ε (1/12)
  have hz : (0:ℝ) < z := lt_min hε (by norm_num)
  have hm := (Large.close (f:=0) h.range).2.2.1
  have hr := ((h.small.mul h.p).sq).strict (c:=Large.avg κ e G-z)
    (by linarith [show z ≤ 1/12 from min_le_right _ _])
  refine ⟨z,hz,?_⟩
  filter_upwards [hw,hr,b.one] with n hh ht hn
  obtain ⟨A,hA,hs,hc⟩ := hh
  refine ⟨A,hA,hs,fun a j i => (hc a j i).trans ?_,?_⟩
  · exact rpow_le_rpow_of_exponent_le hn (by linarith [show z ≤ ε from min_le_left _ _])
  · rw [Nat.cast_mul]
    exact ht

theorem pruned_pairs (h : WalkData b D T K g r s κ e G) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop, ∃ S : Finset (Edge (X n) (I n)),
      S ⊆ T n ∧ S.Nonempty ∧ (T n).card ≤ 10*S.card ∧
      (∀ j, ((S.image (state j)).card:ℝ) ≤ b.N n^(8:ℝ)) ∧
      LabelControl S (b.N n^(-δ)) := by
  obtain ⟨z,hz,hsmall⟩ := both_small b D T K g h
  have hu := (state_scale b D T K g h).strict (c:=8) (by linarith [h.range.g1])
  refine ⟨z/4,by linarith,?_⟩
  filter_upwards [hsmall,h.legal,h.bounds,charge_bound b D T K g h hz,
    h.pairs.pos,hu,b.pos,b.dominates (show 0<z/4 by linarith) 2]
    with n h₀ he hb hc hp hs hn h₂
  obtain ⟨A,ha,hh,hf,hr⟩ := h₀
  have hpos : 0 < (T n).card := by exact_mod_cast hp
  obtain ⟨S,hsa,hne,hnum,hmin⟩ := core ha hpos hh (rpow_nonneg hn.le _) hc
  have hsub := Subset.trans hsa ha
  refine ⟨S,hsub,hne,hnum,?_,?_⟩
  · intro j
    exact le_trans (used_states (D n) S (g n)
      (fun E hE => ⟨he _ (hsub hE),(hb _ (hsub hE)).2⟩) j) hs
  · rw [show -(z/4) = -z/4 from by ring]
    exact control (D:=D n) (K:=K n)
      (fun E hE => ⟨he _ (hsub hE),(hb _ (hsub hE)).1⟩) (costs_mono hsa hf) hr
      hmin (rpow_nonneg hn.le _) (gap_for_labels hn h₂.le)

end Turaudit.Pairing
