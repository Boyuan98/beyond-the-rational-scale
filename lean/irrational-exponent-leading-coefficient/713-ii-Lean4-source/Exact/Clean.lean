module

public import Exact.Peel
public import Exact.Mass

/-! Weighted deletion of marked edges at a fixed small fraction of n^α. No regularity factor is lost at this step. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Exact
open SimpleGraph Finset Core Glue Filter Real
open scoped Classical

set_option exponentiation.threshold 50000
namespace Trim

variable {U V P L W : Type} [Fintype W] (B : Block U V) {G J : SimpleGraph W} (K : ℕ)

theorem twice {E h : ℝ} (hh : 0<h) (c : W → ℝ) (hc : ∀ x, 0≤c x)
    (scale : (Fintype.card W:ℝ)*h=E/8) (size : E/4 + ∑ x,c x ≤ (edges J:ℝ))
    (hg : First J G h) (hf : 160*(failures B G K:ℝ) ≤ E*h^2) :
    ∃ Y : SimpleGraph W, Y ≤ cleared B G K ∧ (∀ x∈active Y,h+c x≤Y.degree x) ∧
      E/16 ≤ (edges Y:ℝ) := by
  obtain ⟨Y,hy,hmin,ht⟩ := Trim.peel (cleared B G K) hh.le hc
  refine ⟨Y,hy,hmin,?_⟩
  have hj : (active J).card*h ≤ E/8 :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_univ (active J))) hh.le).trans_eq scale
  have hs : 0 ≤ (active Y).card*h := mul_nonneg (Nat.cast_nonneg _) hh.le
  have hcp := charged_potential B (G:=G) K hh.le
  have hu := small_loss B K hh hg.min hf
  have ha := hg.pay
  have h₁ : ∑ x∈active (cleared B G K),c x ≤ ∑ x,c x :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun x _ _ => hc x)
  have h₂ : 0 ≤ ∑ x∈active Y,c x := sum_nonneg (fun x _ => hc x)
  unfold value at ht
  unfold potential at ha ht hcp
  linarith

variable [Fintype U] [Fintype V] [Fintype P] [Fintype L] {I : P → L → Prop} {k n T : ℕ}

theorem to_clean (e : Edge I) {J G : SimpleGraph (Fin n)} (hn : 0 < n)
    {E h : ℝ} (c : Fin n → ℝ) (hc' : ∀ x, 0≤c x)
    (he : E/4+∑ x,c x ≤ (edges J:ℝ)) (scale : (n:ℝ)*h=E/8)
    (big : 8*(avoidSize B I:ℝ) < h)
    (hf : (final (triple B) I).Free J)
    (hb : J.IsBipartite) (hd : ∀ x, J.degree x ≤ Cap.cap n (degreePower k))
    (hg : First J G h) (mass : (heavy G T:ℝ) < (Real.sqrt n)^(4-delta k))
    (few : 160*(failures B G (4*avoidSize B I):ℝ) ≤ E*h^2) :
    ∃ (m : ℕ) (H : SimpleGraph (Fin m)) (j : H.Copy J),
      CleanHost (numbered (Inc.graph I)) k T n h H ∧ (∀ x, h+c (j x) ≤ H.degree x) := by
  have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  have hh : 0 < h := lt_of_le_of_lt (by positivity) big
  have scale' : (Fintype.card (Fin n):ℝ)*h=E/8 := by simpa using scale
  obtain ⟨Y,hy,hmin,hsize⟩ := twice B _ hh c hc' scale' he hg few
  obtain ⟨m,H,f,hm,heq,hy'⟩ := Trim.compress Y
  have hdeg' (x) : h+c (f x)≤H.degree x := by rw [(hy' x).2];exact hmin _ (hy' x).1
  have hdeg (x) : h≤H.degree x := le_trans (le_add_of_nonneg_right (hc' _)) (hdeg' x)
  have hsub := hy.trans (cleared_le B G (4*avoidSize B I))
  let g := (Copy.ofLE _ _ hsub).comp f
  let j := (Copy.ofLE _ _ hg.sub).comp g
  have hbig : ∀ x, 8*avoidSize B I < H.degree x := fun x =>
    by exact_mod_cast (big.trans_le (hdeg x))
  have hfree : (Inc.graph I).Free H := by
    apply unmarked_free B e g
    · exact fun a => hf (a.trans_le hg.sub)
    · intro x
      have ht := hbig x
      omega
    · exact fun x => (hbig x).trans_le (g.degree_le x)
    · intro x y hxy
      exact (hy (f.toHom.map_adj hxy)).2.1
  rw [Fintype.card_fin] at hm
  refine ⟨m,H,j,⟨hm,free_numbered.mpr hfree,Colorable.of_hom j.toHom hb,?_,hdeg,?_,?_⟩,
    fun x => hdeg' x⟩
  · have hc : H.edgeFinset.card = edges Y := heq
    rw [hc,scale]
    linarith only [hsize]
  · exact fun x => (j.degree_le x).trans (hd _)
  · exact lt_of_le_of_lt (Nat.cast_le.mpr (heavy_copy g T)) mass

end Trim
end Turaudit.Exact
