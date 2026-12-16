module

public import Audit.LeafRich

/-! Two-sided density in the root pools. These counts use the actual ordinary adjacency relation. No uniformity of the deleted incidences is assumed. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.LeafSupply
open SimpleGraph Finset Transport Boards Real Filter
open scoped Classical
open Pairing
variable {W : Type*} [Fintype W] {G : SimpleGraph W} {q K : ℕ} {s : UnitScale}
    {T : Tables s G q} {N h b₀ : ℝ} {A B P L F : Finset W} {x y z a b j : W}
variable {u v : Cell W} {e f : Leaf W} {J I : Finset (Leaf W)}
variable {r : ℝ}

def Dense (G : SimpleGraph W) (h : ℝ) (P L : Finset W) :=
  (P.card:ℝ)*(3*h/4) ≤ ((choices P (near G L)).card:ℝ)

omit [Fintype W] in
theorem to_other (G : SimpleGraph W) (P L : Finset W) :
    (choices P (near G L)).card ≤ (choices L (near G P)).card := by
  apply card_le_card_of_injOn Prod.swap _ Prod.swap_injective.injOn
  rintro ⟨x,j⟩ he
  obtain ⟨hx,hj⟩ := mem_choices.mp he
  obtain ⟨hj,ha⟩ := near_iff.mp hj
  exact mem_choices.mpr ⟨hj,near_iff.mpr ⟨hx,ha.symm⟩⟩

omit [Fintype W] in
theorem high_row (hd : Dense G h P L) (hp : P.Nonempty) :
    ∃ x∈P, 3*h/4 ≤ ((near G L x).card:ℝ) := by
  obtain ⟨x,hx,he⟩ := exists_max_image P (fun x => (near G L x).card) hp
  have hh : 0 < (P.card:ℝ) := by exact_mod_cast card_pos.mpr hp
  exact ⟨x,hx,(mul_le_mul_iff_right₀ hh).mp
    (hd.trans (choice_le fun y hy => Nat.cast_le.mpr (he y hy)))⟩

theorem Dense.bound (hd : Dense G h P L) (h₀ : Ambient G N h q) :
    (P.card:ℝ)*(3*h/4) ≤ (L.card:ℝ)*high N :=
  hd.trans ((Nat.cast_le.mpr (to_other G P L)).trans (choice_le (fun x _ =>
    (Nat.cast_le.mpr (near_upper G P x)).trans (h₀.maximum x))))

theorem Dense.lower (hd : Dense G h P L) (h₀ : Ambient G N h q)
    {s₀ : ℝ} (hp : s₀ ≤ (P.card:ℝ))
    (hs : 2*(r*high N) ≤ low N*s₀) : r ≤ (L.card:ℝ) := by
  have hf : 0≤low N := rpow_nonneg h₀.large.pos.le _
  have hn : 0<high N := rpow_pos_of_pos h₀.large.pos _
  have hh := (mul_le_mul_of_nonneg_left hp hf).trans
    (mul_le_mul_of_nonneg_right h₀.lower (Nat.cast_nonneg _))
  apply (mul_le_mul_iff_left₀ hn).mp
  linarith only [hd.bound h₀,hs,hh,mul_nonneg h₀.pos.le (Nat.cast_nonneg (α:=ℝ) P.card)]

theorem line_dense (h₀ : Ambient G N h q) (hp : sideMin N ≤ (P.card:ℝ)) :
    Dense G h P (lines G P (threshold N)) := by
  let L := lines G P (threshold N)
  let F := fun x => G.neighborFinset x \ L
  have he (x : W) : h ≤ ((near G L x).card:ℝ) + ((F x).card:ℝ) := by
    have hs : G.neighborFinset x ⊆ near G L x ∪ F x := by
      intro j hj
      by_cases h : j∈L
      · exact mem_union_left _ (near_iff.mpr ⟨h,(G.mem_neighborFinset _ _).mp hj⟩)
      · exact mem_union_right _ (mem_sdiff.mpr ⟨hj,h⟩)
    have hc := (card_le_card hs).trans (card_union_le _ _)
    rw [G.card_neighborFinset_eq_degree] at hc
    exact (h₀.minimum _).trans (by exact_mod_cast hc)
  have hl := sum_le_sum (s:=P) fun x _ => he x
  rw [sum_const,nsmul_eq_mul,sum_add_distrib,← choice_sum,← choice_sum] at hl
  have hc := line_loss G P (show 0≤threshold N from rpow_nonneg h₀.large.pos.le _)
  unfold Dense
  linarith only [hl,hc,h₀.noise hp]

end Turaudit.LeafSupply
