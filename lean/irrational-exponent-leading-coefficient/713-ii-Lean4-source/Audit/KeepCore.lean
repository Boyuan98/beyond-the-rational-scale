module

public import Audit.MarkCount

/-! A single potential estimate pays for the two vertex deletions
together. It would be incorrect to charge n*h twice. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Core
open SimpleGraph Finset Glue
open scoped Classical
variable {U V W : Type*} [Fintype W] (B : Block U V) {G J : SimpleGraph W} (K : ℕ)

theorem charged_potential {h : ℝ} (hh : 0 ≤ h) :
    potential h G ≤ potential h (cleared B G K) + (marks B G K).card := by
  have ha : ((active (cleared B G K)).card:ℝ) ≤ (active G).card :=
    Nat.cast_le.mpr (card_le_card (active_mono (cleared_le _ _ _)))
  have he : (edges G:ℝ) ≤ edges (cleared B G K) + ((marks B G K).card:ℝ) :=
    by exact_mod_cast edge_loss B G K
  unfold potential
  linarith [mul_le_mul_of_nonneg_right ha hh]

theorem small_loss {E h : ℝ} (hh : 0 < h) (hm : minimum h G)
    (hf : 160*(failures B G K:ℝ) ≤ E*h^2) :
    ((marks B G K).card:ℝ) ≤ E/16 := by
  apply le_of_mul_le_mul_right _ (pow_pos hh 2)
  linarith [mark_budget B G K hh.le hm]

theorem two_peels {E h : ℝ} (hh : 0 < h)
    (scale : (Fintype.card W:ℝ)*h = E/8)
    (size : E/4 ≤ (edges J:ℝ))
    (hm : minimum h G) (hp : potential h J ≤ potential h G)
    (hf : 160*(failures B G K:ℝ) ≤ E*h^2) :
    ∃ Y : SimpleGraph W, Y ≤ cleared B G K ∧ minimum h Y ∧ E/16 ≤ (edges Y:ℝ) := by
  obtain ⟨Y,hy,hmin,ht⟩ := peel (cleared B G K) hh.le
  refine ⟨Y,hy,hmin,?_⟩
  have hj : (active J).card*h ≤ E/8 :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_univ (active J))) hh.le).trans_eq scale
  have hs : 0 ≤ (active Y).card*h := mul_nonneg (Nat.cast_nonneg _) hh.le
  have hcp := charged_potential B (G:=G) K hh.le
  have hu := small_loss B K hh hm hf
  unfold potential at hp ht hcp
  linarith

/-- An order-independent core. This gives the starting graph for
the mass and failure-count arguments. -/
structure First (J G : SimpleGraph W) (h : ℝ) : Prop where
  sub : G ≤ J
  min : minimum h G
  pay : potential h J ≤ potential h G

theorem first_exists (J : SimpleGraph W) {h : ℝ} (hh : 0 ≤ h) :
    ∃ G : SimpleGraph W, First J G h := by
  obtain ⟨G,hl,hm,hp⟩ := peel J hh
  exact ⟨G,hl,hm,hp⟩

theorem first_edges {h E : ℝ} (hg : First J G h) (hh : 0 ≤ h)
    (scale : (Fintype.card W:ℝ)*h = E/8)
    (size : E/4 ≤ (edges J:ℝ)) : E/8 ≤ (edges G:ℝ) := by
  have hj : (active J).card*h ≤ E/8 :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_univ (active J))) hh).trans_eq scale
  have hs : 0 ≤ (active G).card*h := mul_nonneg (Nat.cast_nonneg _) hh
  have hp := hg.pay
  unfold potential at hp
  linarith

end Turaudit.Core
