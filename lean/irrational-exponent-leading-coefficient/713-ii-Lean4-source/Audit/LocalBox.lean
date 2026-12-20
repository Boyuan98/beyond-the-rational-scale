module

public import Audit.NoMoves

/-! Fixed bases in a local subgraph. A and B may be very different:
a point pair has up to A common rows, a row pair up to B common points.
Availability, colouring and blocking are still in the original graph. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Low
open Finset Pairing SimpleGraph
open scoped Classical
variable {W : Type*} [Fintype W] {n K m D a b : ℕ} {G : SimpleGraph W} {hn : R0.Legal n}
    {F : Frame W} {T : Finset (Move W)} {r : ℝ} {P Q : W → W → Finset W}

def bill (D a b K : ℕ) (r : ℝ) :=
  (40*(D:ℝ)^3*((a:ℝ)^2*(b*a))*r + 9*(D:ℝ)^2*((a:ℝ)^2)^2)*((8:ℝ)^(K+7))^2

theorem local_bound (ht : ∀ e ∈ T, Selects P Q F e ∧ attached G F e)
    (hc : ∀ e ∈ T, Function.Injective (assign F e) ∧
      ∃ B, Stops (Glue.small hn) G K (ends e) B ∧ ∀ i, F i ∉ B)
    (hp : ∀ x y, (P x y).card ≤ b) (hq : ∀ x y, (Q x y).card ≤ a)
    {L : Option Bool → Finset W} (hin : ∀ t ∈ T, ∀ j, point t j ∈ L j)
    (hL : ∀ j, (L j).card ≤ D) (hab : b ≤ a) (hD : 1 ≤ D)
    (hl : n+1=2*(m+1)) (hr : 1 ≤ r) (hw : Ready m (1/r) ((D:ℝ)^2)) :
    (T.card:ℝ)^2 ≤ bill D a b K r := by
  obtain ⟨χ,hχ⟩ := colour_steps hn G K F T hc
  let S := T.filter fun e => shading hn G K F e χ
  have hs : S ⊆ T := filter_subset _ _
  have hcolour : ∀ e ∈ S, shading hn G K F e χ := fun _ he => (mem_filter.mp he).2
  have h₁ : (T.card:ℝ) ≤ S.card*(8:ℝ)^(K+7) := by exact_mod_cast hχ
  have h₂ := on_thin hp hq hab (A:=F) (T:=S) (fun e he => (ht e (hs he)).1)
  have ha : ∀ e ∈ S, attached G F e := fun e he => (ht e (hs he)).2
  have h₃ := asymmetric (A:=F) h₂ hD hr (Z:=L none) (R:=fun i => L (some i))
    (fun e he => hin _ (hs he) none) (fun e he i => hin _ (hs he) (some i))
    (hL none) (fun i => hL (some i)) hw (fun _ _ he => (painted hcolour he).sep) (by
      intro v
      rw [← hl]
      exact no_loop hn (panel G (fun _ he => correct hcolour he))
        (fun _ he => painted hcolour he) (fun _ he => links ha he)
        (fun _ he => (correct hcolour he).red_all) (fun _ he => guard hcolour he))
  simp only [Nat.cast_pow,Nat.cast_mul] at h₃
  apply le_trans (pow_le_pow_left₀ (Nat.cast_nonneg _) h₁ 2)
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right h₃ (sq_nonneg _)

end Turaudit.Low
