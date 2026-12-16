module

public import Audit.WordBudget

/-! For any single fixed word, discard only pairs with too many failed options. The cardinal bound is uniform over both tables and every word. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Transport
open SimpleGraph Finset Boards Wire Filter Real
open scoped Classical
variable {W : Type*} [Fintype W] {G : SimpleGraph W} {q K m : ℕ}
    {s : UnitScale} {T : Tables s G q} {i : Bool} {x y z a b : W}
variable {w : Spell W} {p r : Track W}
variable {N b₀ : ℝ}

def lost (T : Tables s G q) (i : Bool) (w : Spell W) (K : ℕ) (N : ℝ) :=
  (univ : Finset (W × W)).filter fun p => pairLoss N < (rejected T i w K p.1 p.2).card

def Usable (T : Tables s G q) (K : ℕ) (N : ℝ) (i : Bool) (x y : W) (w : Spell W) :=
  w ∈ words T i x y ∧ (x,y) ∉ lost T i w K N

theorem Room.failure_limit (h : Room N K m) (hb : Bounds N b₀ T) (i : Bool) (w : Spell W) :
    ((failures T i w K).card:ℝ) ≤ totalLoss N := by
  have hd : 0<cutoff N := rpow_pos_of_pos (zero_lt_one.trans h.one) _
  exact (limit (sq_nonneg _) hd h.walk (T:=T)
    (fun a => pow_le_pow_left₀ (by positivity) (hb.index _) _) i w K).trans h.total

theorem Room.lost_bound (h : Room N K m) (hb : Bounds N b₀ T) (i : Bool) (w : Spell W) :
    ((lost T i w K N).card:ℝ) ≤ dropped N := by
  have hn : 0<N := zero_lt_one.trans h.one
  have hp : 0<pairLoss N := rpow_pos_of_pos hn _
  apply (mul_le_mul_iff_left₀ hp).mp
  have he : dropped N * pairLoss N=totalLoss N := by
    unfold dropped pairLoss totalLoss
    rw [← rpow_add hn,show (1:ℝ)/5+19/10=21/10 by norm_num]
  rw [he]
  apply le_trans _ (h.failure_limit hb i w)
  let S := lost T i w K N
  let A := failures T i w K
  have ha := FinCount.split (S:=A) (T:=univ) (f:=edgePair) (fun _ _ => mem_univ _)
  calc
    _ = ∑ _ ∈ S, pairLoss N := by simp [S]
    _ ≤ ∑ p ∈ S, ((FinCount.slice A edgePair p).card:ℝ) :=
      sum_le_sum fun p he => (mem_filter.mp he).2.le
    _ ≤ ∑ p, ((FinCount.slice A edgePair p).card:ℝ) :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => by positivity)
    _ = _ := by exact_mod_cast ha.symm

theorem Usable.low (hu : Usable T K N i x y w) :
    ((rejected T i w K x y).card:ℝ) ≤ pairLoss N :=
  le_of_not_gt fun h => hu.2 (mem_filter.mpr ⟨mem_univ _,h⟩)

theorem Usable.ends (hu : Usable T K N i x y w) : x∈T.V ∧ y∈T.V ∧ x≠y := by
  obtain ⟨p,h,rfl,rfl⟩ := word_mem.mp hu.1
  exact ⟨h.left,h.right,h.off⟩

end Turaudit.Transport
