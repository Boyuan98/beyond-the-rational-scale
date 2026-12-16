module

public import Audit.RichCover

/-! Discard rare positions and count unblocked choices of two distinct base rows for each remaining triple. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Rich
open Finset SimpleGraph Cubic
open scoped Classical
variable {W : Type*} {T : Finset (Tri W)} {P d r s M : ℕ} {G : SimpleGraph W}

def high (T : Finset (Tri W)) (s : ℕ) :=
  T.filter fun u => ∀ b, s ≤ (atPoint T b (pt b u)).card
def low (T : Finset (Tri W)) (s : ℕ) (b : Bool) :=
  T.filter fun u => (atPoint T b (pt b u)).card < s

theorem low_size (h : Groups T P d) (b : Bool) : (low T s b).card ≤ P*s := by
  apply le_trans _ (Nat.mul_le_mul_right _ (h.size b))
  apply FinCount.upper (f:=pt b) (fun _ hu => mem_image_of_mem _ (mem_filter.mp hu).1)
  intro x _
  by_cases hl : (atPoint T b x).card < s
  · apply le_trans _ hl.le
    exact card_le_card (fun _ hu => FinCount.mem.mpr
      ⟨(mem_filter.mp (FinCount.mem.mp hu).1).1,(FinCount.mem.mp hu).2⟩)
  · have hn : FinCount.slice (low T s b) (pt b) x = ∅ := by
      apply eq_empty_of_forall_notMem
      intro u hu
      obtain ⟨hu,hx⟩ := FinCount.mem.mp hu
      exact hl (hx ▸ (mem_filter.mp hu).2)
    exact ((congrArg Finset.card hn).trans card_empty).trans_le (Nat.zero_le _)

theorem high_size (h : Groups T P d) (hs : 4*P*s ≤ T.card) :
    T.card ≤ 2*(high T s).card := by
  have hh : T ⊆ high T s ∪ low T s false ∪ low T s true := by
    intro u hu
    by_cases hv : ∀ b, s ≤ (atPoint T b (pt b u)).card
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hu,hv⟩))
    push Not at hv
    obtain ⟨b,hb⟩ := hv
    cases b
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hu,hb⟩))
    · exact mem_union_right _ (mem_filter.mpr ⟨hu,hb⟩)
  have he := ((card_le_card hh).trans (card_union_le _ _)).trans
    (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add_left (low_size h false) _))
      (low_size h true))
  rw [mul_assoc] at hs
  omega

def fresh {b : Bool} (A : Cover G T b P M s (2*r)) (x : W) (S : Finset W) :=
  (A.atPt x).filter fun a => base a ∉ S

theorem fresh_size {b : Bool} (A : Cover G T b P M s (2*r)) {S : Finset W}
    (hS : S.card ≤ r) {u : Tri W} (hu : u ∈ high T s) :
    s*r ≤ (fresh A (pt b u) S).card := by
  let x := pt b u
  obtain ⟨hh,h₁⟩ := mem_filter.mp hu
  have hx := A.localSize x (mem_image_of_mem _ hh) (h₁ b)
  have hl := (Pairs.touch_fee (A.atPt x) base S (A.single x)).trans (Nat.mul_le_mul_right _ hS)
  have ht := card_filter_add_card_filter_not (s:=A.atPt x) (fun a => base a ∈ S)
  rw [hx,show s*(2*r)=2*(r*s) by ring] at ht
  rw [mul_comm]
  change r*s ≤ ((A.atPt x).filter fun a => base a ∉ S).card
  omega

end Turaudit.Rich
