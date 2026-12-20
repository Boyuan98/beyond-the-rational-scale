module

public import Audit.WitnessSaving
public import Audit.PairCore

/-! Turn the witness bound and the two row bounds into a single
nonempty multigraph with simultaneous estimates for all labels. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Pairing
open Finset Filter Real Topology PowScale
open scoped Classical

def LabelControl {X I : Type*} (S : Finset (Edge X I)) (ρ : ℝ) : Prop :=
  ∀ b, ∀ s ∈ S.image (state b),
    (∀ u, ((withEdge S b s u).card:ℝ) ≤ ρ * degree S b s) ∧
    (∀ x, ((withNext S b s x).card:ℝ) ≤ ρ * degree S b s)

theorem control {X I : Type*} [Fintype X] {D : Board X I}
    {S : Finset (Edge X I)} {K : ℕ} {t ρ m : ℝ}
    (hc : ∀ e ∈ S, Legal D e ∧ costs D K e)
    (hs : ∀ a s i, ((fibre S a s i).card:ℝ) ≤ t)
    (ht : ((K*D.p:ℕ):ℝ)^2 ≤ t)
    (hm : lowerDeg S m) (hp : 0 ≤ ρ) (gap : 2*t ≤ ρ*m) : LabelControl S ρ := by
  intro b s h
  have hlim := gap.trans (mul_le_mul_of_nonneg_left (hm b s h) hp)
  refine ⟨fun u => (withEdge_le D hc hs ht b s u).trans hlim,?_⟩
  intro x
  apply le_trans (Nat.cast_le.mpr (withNext_le D hc b s x))
  rw [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow]
  exact (mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ) ≤ 2)).trans hlim

theorem costs_mono {X I : Type*} {A S : Finset (Edge X I)} {t : ℝ}
    (h : S ⊆ A) (hs : ∀ a s i, ((fibre A a s i).card:ℝ) ≤ t) :
    ∀ a s i, ((fibre S a s i).card:ℝ) ≤ t :=
  fun a s i => le_trans (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ h))) (hs a s i)

variable {X I : ℕ → Type*} [∀ n, Fintype (X n)]
    (b : Base) (D : ∀ n, Board (X n) (I n)) (T : ∀ n, Finset (Edge (X n) (I n)))
    (K g : ℕ → ℕ) {r s κ e G : ℝ}

structure WalkData (r s κ e G : ℝ) : Prop extends LargeData b D T r s κ e G where
  small : AtMost b (fun n => K n) (Large.cap r κ e)
  deg : AtMost b (fun n => g n) G
  bounds : ∀ᶠ n in atTop, ∀ E ∈ T n, costs (D n) (K n) E ∧ orient (D n) (g n) E

theorem state_scale (h : WalkData b D T K g r s κ e G) :
    AtMost b (fun n => (Fintype.card (X n):ℝ) * (D n).u^3 * (g n:ℝ)^2) (5+2*G) := by
  have hu := h.u.mul h.u.sq
  have h' := (h.x.mul hu).mul h.deg.sq
  simp only [show ∀ x : ℝ, x^3=x*x^2 from by intro x; ring]
  exact h'.relax (by norm_num)

theorem used_states {Z J : Type*} [Fintype Z] (B : Board Z J) (A : Finset (Edge Z J))
    (l : ℕ) (hA : ∀ E ∈ A, Legal B E ∧ orient B l E) (j : Bool) :
    ((A.image (state j)).card:ℝ) ≤ (Fintype.card Z:ℝ)*B.u^3*(l:ℝ)^2 := by
  have sub : A.image (state j) ⊆ states B l j := by
    intro s hs
    obtain ⟨E,hE,rfl⟩ := mem_image.mp hs
    exact state_mem B (hA _ hE).1 (hA _ hE).2 j
  exact_mod_cast ((card_le_card sub).trans (states_le B l j))

theorem gap_for_labels {N d z : ℝ} (hN : 0 < N) (hc : 2 ≤ N^(z/4)) :
    2*N^(d-z) ≤ N^(-z/4)*N^(d-z/2) := by
  apply le_trans (mul_le_mul_of_nonneg_right hc (rpow_nonneg hN.le _))
  rw [← rpow_add hN,← rpow_add hN,show z/4+(d-z) = -z/4+(d-z/2) from by ring]

end Turaudit.Pairing
