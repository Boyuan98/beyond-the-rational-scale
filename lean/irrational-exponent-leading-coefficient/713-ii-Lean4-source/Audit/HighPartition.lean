module

public import Audit.HighRatios
public import Audit.HighBlocked

/-! Partition the actual surviving pairs. The loss estimate is uniform for every prescribed fixed integer multiplier. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.High
open Finset SimpleGraph Pairing Cubic Rect
open scoped Classical
variable {W : Type*} {D : Board W W} {G : SimpleGraph W} {n m P d w j K H : ℕ}
    {T Y : Finset (Edge W W)} {hn : R0.Legal n}
    {x : Scale} {t r a s f : ℝ}

def bad (D : Board W W) (T : Finset (Edge W W)) (H : ℕ) := T.filter (busy D H)
def obstruct (hn : R0.Legal n) (G : SimpleGraph W) (K : ℕ) (D : Board W W)
    (T : Finset (Edge W W)) (H : ℕ) := (bad D T H).filter (stopped hn G K)

theorem split_count {U A B C : Finset (Edge W W)} (h : U ⊆ A ∪ B ∪ C)
    (ha : 8*j*A.card ≤ T.card) (hb : 32*j*B.card ≤ Y.card)
    (hc : 32*j*C.card ≤ Y.card) (hy : Y.card ≤ 2*T.card) :
    4*j*U.card ≤ T.card := by
  have hh := (card_le_card h).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) _))
  have hm := Nat.mul_le_mul_left (32*j) hh
  linarith only [ha,hb,hc,hy,hm]

variable {A B : Type*} [Fintype W] [Fintype A] [Fintype B] {I : A → B → Prop}

theorem few (e : Glue.Edge I) (hf : (Glue.final (Glue.triple (Glue.small hn)) I).Free G)
    (hg : Inside G (tableOf D)) (hl : ∀ E ∈ T, Legal D E)
    (hi : ∀ v, ∀ a ∈ D.N v, ∀ b ∈ D.N v, ¬G.Adj a b)
    (ht : ∀ E ∈ T, distinct (revTrip E))
    (hm : Rich.Margins x t r a s f) (hs : Rich.Setup x n (4*Glue.avoidSize (Glue.small hn) I) m)
    (h : Survey D T Y P d w) (hz : Sizes x D j P d t r a s)
    (hb : 8*j*(obstruct hn G (4*Glue.avoidSize (Glue.small hn) I) D T (Rich.cut x f)).card ≤ T.card) :
    4*j*(bad D T (Rich.cut x f)).card ≤ T.card := by
  let K := 4*Glue.avoidSize (Glue.small hn) I
  let U := bad D T (Rich.cut x f)
  let V (b : Bool) := U.filter (classOf hn G K b)
  have ha (b : Bool) : 32*j*(V b).card ≤ Y.card := by
    apply counted (b:=b) e hf hg hl hm hs h hz
    · exact (filter_subset _ _).trans (filter_subset _ _)
    · exact fun _ he => ⟨(mem_filter.mp (mem_filter.mp he).1).2,(mem_filter.mp he).2⟩
  apply split_count _ hb (ha true) (ha false) h.half
  intro E he
  have hT := (mem_filter.mp he).1
  rcases all_cases (hn:=hn) (K:=K) (hl _ hT) hg hi (ht _ hT) with hu|hu|hu
  · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨he,hu⟩))
  · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨he,hu⟩))
  · exact mem_union_right _ (mem_filter.mpr ⟨he,hu⟩)

theorem bounded (hl : ∀ e ∈ T, Legal D e) (hh : D.p ≤ H) : (bad D T H).card=0 := by
  rw [card_eq_zero]
  apply eq_empty_iff_forall_notMem.mpr
  intro e he
  obtain ⟨he,hb⟩ := mem_filter.mp he
  apply hb
  apply le_trans _ (((on_short D ((hl _ he).common false)).2.2).trans hh)
  apply card_le_card
  intro z hz
  obtain ⟨_,hx,_,hc⟩ := mem_filter.mp hz
  exact mem_filter.mpr ⟨mem_univ _,hx,hc⟩

end Turaudit.High
