import KWZ.Ternary
import KWZ.AllEven

/-!
# Ternary stability after a small edge deletion, uniformly in the length
The conclusion retains the exact duality encoded by Extract.Strong.
-/
namespace KWZ
open SimpleGraph Finset Uniform Stability Equiv Codegree
noncomputable section

def testScale (L : ℕ) := 10^7 * L^3

def testTol (L : ℕ) : ℝ := 1/(testScale L:ℝ)

lemma scale_large {L : ℕ} (hL : minimumL ≤ L) : precision ≤ L ∧ L ≤ testScale L := by
  have hl : 1 ≤ L := (by decide : 1 ≤ minimumL).trans hL
  have hv := Nat.pow_le_pow_right hl (by decide : 1 ≤ 3)
  rw [pow_one] at hv
  exact ⟨(by decide : precision ≤ minimumL).trans hL,by unfold testScale;omega⟩

lemma testTol_pos {L : ℕ} (hL : minimumL ≤ L) : 0 < testTol L := by
  obtain ⟨ha,hb⟩ := scale_large hL
  have hs : 0 < testScale L := (by decide : 0 < precision).trans_le (ha.trans hb)
  unfold testTol
  positivity

lemma testTol_mul {L c : ℕ} (hL : minimumL ≤ L) (hc : c ≤ testScale L) :
    (c:ℝ) * testTol L ≤ 1 := by
  obtain ⟨ha,hb⟩ := scale_large hL
  have hs : 0 < testScale L := (by decide : 0 < precision).trans_le (ha.trans hb)
  rw [testTol,← mul_div_assoc,div_le_iff₀ (by positivity),mul_one,one_mul]
  exact_mod_cast hc

lemma testTol_small {L : ℕ} (hL : minimumL ≤ L) : testTol L ≤ 1 := by
  have hc := scale_large hL
  simpa using testTol_mul hL ((by decide : 1 ≤ precision).trans (hc.1.trans hc.2))

lemma scale_apply {L c a : ℕ} (hL : minimumL ≤ L) (h : c*a ≤ testScale L) :
    (c:ℝ) * ((a:ℝ)*testTol L) ≤ 1 := by
  rw [← mul_assoc,← Nat.cast_mul]
  exact testTol_mul hL h

namespace Short
variable {X : Type} [Fintype X] [Nonempty X] {G : SimpleGraph X} {L : ℕ}

theorem Ready.short_test (h : Ready G (testTol L)) :
    rate (fun t => ¬experiment (Extract.rows G) (Extract.rows G) t) ≤ 220000 * testTol L := by
  let e := Equiv.prodCongr (Equiv.funUnique (Fin 1) X) (Equiv.refl ((X × X) × (X × X)))
  rw [← rate_equiv e]
  have he (w : Inner X) : innerWord (Extract.rows G) w =
      Extract.rows G (Equiv.funUnique (Fin 1) X w) := by
    simp [innerWord,List.ofFn_succ]
  simpa only [experiment,e,Equiv.prodCongr_apply,Equiv.refl_apply,he] using h.test

theorem Ready.ternary (hL : minimumL ≤ L) (hn : L ≤ Fintype.card X)
    (h : Ready G (testTol L)) :
    TernaryModel G L := by
  classical
  have hl : 1 ≤ L := (by decide : 1 ≤ minimumL).trans hL
  have h₀ : 1000000 ≤ Fintype.card X :=
    (show 1000000 ≤ minimumL by decide).trans (hL.trans hn)
  have hp := (scale_large hL).1
  have ht := testTol_mul hL (hp.trans (scale_large hL).2)
  have hd : (precision:ℝ)*(26886*testTol L) ≤ 1 := by
    have ha : precision * 26886 ≤ testScale L := by
      exact (by decide : precision * 26886 ≤ 10^7*minimumL^3).trans
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hL _))
    simpa only [Nat.cast_ofNat] using scale_apply hL ha
  have hs : ((40*L^3:ℕ):ℝ)*(26886*testTol L) ≤ 1 := by
    have ha : 40*L^3*26886 ≤ testScale L := by unfold testScale;omega
    simpa only [Nat.cast_ofNat] using scale_apply hL ha
  have hr : ((40*L^3:ℕ):ℝ)*(220000*testTol L) ≤ 1 := by
    have ha : 40*L^3*220000 ≤ testScale L := by unfold testScale;omega
    simpa only [Nat.cast_ofNat] using scale_apply hL ha
  have hx := Uniform.rate_err
    (p := experiment (Extract.rows G) (Extract.rows G)) (40*L^3)
    ((mul_le_mul_of_nonneg_left h.short_test (Nat.cast_nonneg _)).trans hr)
  simp only [Fintype.card_prod] at hx
  rw [show Fintype.card X * (Fintype.card X * Fintype.card X *
    (Fintype.card X * Fintype.card X)) = (Fintype.card X)^5 by ring] at hx
  have hc := h.pairs_test (fun _ x => x) hs
  have hv := h.pairs_test (fun _ => Extract.covered_symm) hs
  obtain ⟨e,U,r⟩ := direct_rows (Extract.rows_invol G) ((by decide : 193 ≤ minimumL).trans hL) hn hv hx
  have hc' := (small_scales (a := 0) hl hn hc hx (by rw [mul_zero];omega)).1
  apply ternary_of_rows hL (Nat.mul_div_le _ _) h₀ (h.degrees ht) _ hc' r
  apply h.pairs_test _ hd
  rintro ⟨x,y⟩ ⟨z,hz⟩
  exact Extract.Strong.dual hz

end Short

namespace Family
variable {j : ℕ} {X : Type} [Fintype X] [Nonempty X] {G : SimpleGraph X} {y : ℝ} {L : ℕ}

theorem Big.ternary (h : Big j y (testTol L)) (hn : size X = y^4000)
    (hL : minimumL ≤ L) (hu : L ≤ Fintype.card X) (hg : (H j).Free G)
    (hl : 3 * (size X)^3 ≤ arcs G ^2 + testTol L/2 * (size X)^3) :
    ∃ F : SimpleGraph X, F ≤ G ∧
      arcs G ≤ arcs F + testTol L/20 * size32 (Fintype.card X) ∧ TernaryModel F L := by
  obtain ⟨F,hfg,hf,ht⟩ := trim h.odd h.long hg h.large hn
  have hr : Short.Ready F (testTol L) := by
    refine ⟨h.near hn hf ?_,Short.rare hf h.pos ?_⟩
    · linarith only [hl,h.loss hn hf ht]
    · exact h.margin.trans_le (mul_le_mul_of_nonneg_left (by nlinarith only [h.base]) h.pos.le)
  refine ⟨F,hfg,?_,hr.ternary hL hu⟩
  rw [Trim.norm_eq (zero_le_one.trans h.base) hn]
  have he := h.absorb (by decide : 5999 < 6000) (a := 640*(factor j))
    (by linarith only [factor_pos j])
  linarith only [he,ht]

end Family

/-- Retain a dense set of ternary labels and the corresponding exact local triples.
The input inequality is the squared coefficient condition, before trimming. -/
theorem uniform_ternary (L : ℕ) (hL : minimumL ≤ L) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ℓ : ℕ, Even ℓ → 58 ≤ ℓ → ∃ N : ℕ,
      ∀ {X : Type} [Fintype X] (G : SimpleGraph X) [DecidableRel G.Adj],
      N ≤ Fintype.card X → (forbidden ℓ).Free G →
      (3-δ)*(Fintype.card X:ℝ)^3 ≤ 4*(#G.edgeFinset:ℝ)^2 →
      ∃ F : SimpleGraph X, ∃ _ : DecidableRel F.Adj, F ≤ G ∧
        40*(L:ℝ)*((#G.edgeFinset:ℝ)-(#F.edgeFinset:ℝ)) ≤ size32 (Fintype.card X) ∧
        TernaryModel F L := by
  refine ⟨testTol L/2,div_pos (testTol_pos hL) (by norm_num),?_⟩
  intro ℓ he hl
  obtain ⟨ho,hm⟩ := length_params he hl
  obtain ⟨N,hN⟩ := Family.eventually_big ho hm (testTol_pos hL) (testTol_small hL)
  refine ⟨max N L,?_⟩
  intro X _ G _ hn hg hh
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hn
  haveI : Nonempty X := Fintype.card_pos_iff.mp (((by decide : 0 < minimumL).trans_le hL).trans_le h₂)
  have hv : 3*(size X)^3 ≤ arcs G^2 + testTol L/2 * (size X)^3 := by
    rw [size,arcs_edges]
    linarith only [hh]
  obtain ⟨F,hf,hcost,ht⟩ := (hN _ h₁).ternary (Trim.root_order _) hL h₂ hg hv
  classical
  refine ⟨F,inferInstance,hf,?_,ht⟩
  rw [arcs_edges,arcs_edges] at hcost
  have hcost' := mul_le_mul_of_nonneg_left hcost (Nat.cast_nonneg (α := ℝ) L)
  have hrate := mul_le_mul_of_nonneg_right (testTol_mul hL (scale_large hL).2) (size32_nonneg (Fintype.card X))
  linarith only [hcost',hrate]

end
end KWZ
