module

public import Audit.WordTotals

/-! A single exceptional set of starts from the global count. Every excluded start is charged more than N^(7/2), even if all losses at a start are highly correlated. -/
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
open Pairing
variable {E : Finset (W × W)} {V S : Finset W}

def startLoss (N : ℝ) := N^((7:ℝ)/2)
def fewStarts (N : ℝ) := N^((4:ℝ)/5)
def pathCount (N : ℝ) := N^(3-epsilon)

def atStart (T : Tables s G q) (K : ℕ) (N : ℝ) (x : W) :=
  choices T.V (fun y => discard T K N true (x,y))

def starts (T : Tables s G q) (K : ℕ) (N : ℝ) :=
  T.V.filter fun x => ((atStart T K N x).card:ℝ) ≤ startLoss N

theorem sub_starts : starts T K N ⊆ T.V := filter_subset _ _

theorem Room.removed (h : Room N K m) (hb : Bounds N b₀ T) :
    ((T.V \ starts T K N).card : ℝ) ≤ fewStarts N := by
  let R := T.V \ starts T K N
  have he (x) (hx : x ∈ R) : startLoss N ≤ ((atStart T K N x).card:ℝ) := by
    obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hx
    exact le_of_not_gt (fun h => h₂ (on_filter.mpr ⟨h₁,h.le⟩))
  have hc : (choices R (atStart T K N)).card ≤
      (choices (R ×ˢ T.V) (discard T K N true)).card := by
    apply card_le_card_of_injOn (fun u => ((u.1,u.2.1),u.2.2))
    · rintro ⟨x,y,w⟩ hw
      obtain ⟨hx,hy⟩ := mem_choices.mp hw
      obtain ⟨hy,hz⟩ := mem_choices.mp hy
      exact mem_choices.mpr ⟨mem_product.mpr ⟨hx,hy⟩,hz⟩
    · rintro ⟨x,y,w⟩ _ ⟨x',y',w'⟩ _ hh
      simpa only [Prod.mk.injEq,and_assoc] using hh
  have hn := zero_lt_one.trans h.one
  apply (mul_le_mul_iff_left₀ (show 0 < startLoss N from rpow_pos_of_pos hn _)).mp
  apply le_trans (choice_ge he)
  apply le_trans (Nat.cast_le.mpr hc)
  apply le_trans (h.total_discard hb true _)
  unfold high dropped fewStarts startLoss
  rw [← rpow_mul_natCast hn.le,← rpow_add hn,← rpow_add hn]
  exact rpow_le_rpow_of_exponent_le h.one.le (by norm_num [epsilon])

end Turaudit.Transport
