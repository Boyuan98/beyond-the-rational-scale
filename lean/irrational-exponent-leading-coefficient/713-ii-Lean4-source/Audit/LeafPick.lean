module

public import Audit.LeafAverage

/-! Pick an anchor after restricting the right side to any permitted set. Threshold powers are lowered only by strict inequalities independent of the particular set. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.LeafSupply
open SimpleGraph Finset Transport Boards Real Filter
open scoped Classical
variable {W : Type*} [Fintype W] {G : SimpleGraph W} {q K : ℕ} {s : UnitScale}
    {T : Tables s G q} {N h b₀ : ℝ} {A B P L F : Finset W} {x y z a b j : W}
variable {u v : Cell W} {e f : Leaf W} {J I : Finset (Leaf W)}

def rightMin (N : ℝ) := N^((999:ℝ)/1000)
def cellMin (N : ℝ) := N^((1998:ℝ)/1000)
def leafMin (N : ℝ) := N^((199:ℝ)/100)
def richMin (N : ℝ) := N^((198:ℝ)/100)
def sideMin (N : ℝ) := N^((197:ℝ)/100)
def threshold (N : ℝ) := N^((2:ℝ)/5)

theorem square_room (h : Routing.Large N) :
    high N*(high N*leafMin N+(high N)^2) < (cellMin N)^2 := by
  have hp := h.pos
  have h₁ : 2*(high N*(high N*leafMin N)) < (cellMin N)^2 := by
    unfold high leafMin cellMin
    simp only [← rpow_mul_natCast hp.le,← rpow_add hp]
    exact h.gain (by norm_num) (by norm_num [epsilon])
  have h₂ : 2*(high N*(high N)^2) < (cellMin N)^2 := by
    unfold high cellMin
    simp only [← rpow_mul_natCast hp.le,← rpow_add hp]
    exact h.gain (by norm_num) (by norm_num [epsilon])
  linarith only [h₁,h₂]

theorem pick (hn : Routing.Large N) (hb : Bounds N b₀ T)
    (ha : A ⊆ T.V) (hh : rightMin N ≤ (A.card:ℝ)) :
    ∃ a∈T.indices .A, leafMin N ≤ ((leaves T A a).card:ℝ) := by
  have hr : cellMin N ≤ rightMin N*low N := by
    unfold rightMin low
    rw [← rpow_add hn.pos]
    exact rpow_le_rpow_of_exponent_le hn.one.le (by norm_num [epsilon])
  have hl : 0≤low N := rpow_nonneg hn.pos.le _
  have he := hr.trans ((mul_le_mul_of_nonneg_right hh hl).trans (cells_count hb ha))
  have hc : 0 < cellMin N := rpow_pos_of_pos hn.pos _
  have ht : (cells T A).Nonempty := card_pos.mp (by exact_mod_cast hc.trans_le he)
  obtain ⟨a,ha',hm⟩ := average_anchor ht
  refine ⟨a,ha',?_⟩
  by_contra! h
  have hd : ((cells T A).card:ℝ)^2 ≤ (T.indices .C).card*
      ((T.indices .A).card*((leaves T A a).card:ℝ)+(cells T A).card) := by exact_mod_cast hm
  have hp : 0 ≤ high N := rpow_nonneg hn.pos.le _
  exact (square_room hn).not_ge ((pow_le_pow_left₀ hc.le he 2).trans
    (hd.trans (mul_le_mul (hb.index _) (add_le_add
      (mul_le_mul (hb.index _) h.le (Nat.cast_nonneg _) hp)
      (cells_upper hb ha)) (by positivity) hp)))

end Turaudit.LeafSupply
