module

public import Audit.RectTable

/-! Select whole rows, using either their degrees or their squared degrees as weights. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Rect
open Finset SimpleGraph
open scoped Classical
variable {W : Type*} [Fintype W] {s : Scale} {J I : Reln W} {d : ℕ} {a : ℝ}

def cutRows (J : Reln W) (T : Finset W) : Reln W := fun x y => x ∈ T ∧ J x y

omit [Fintype W] in
theorem cut_le (J : Reln W) (T : Finset W) : Sub (cutRows J T) J := fun _ _ h => h.2

theorem cut_deg (J : Reln W) (T : Finset W) (x : W) :
    deg (cutRows J T) x = if x ∈ T then deg J x else 0 := by
  by_cases hx : x ∈ T
  · rw [ite_eq_left hx,deg,deg]
    congr 1
    ext y
    simp only [in_nb,cutRows,hx,true_and]
  · simp [deg,nb,cutRows,hx]

structure Band (J : Reln W) (d : ℕ) : Prop where
  pos : 0 < d
  cap : ∀ x, deg J x ≤ d
  cover : ∀ x ∈ rows J, d ≤ 2*deg J x

theorem Band.size (h : Band J d) : d*order J ≤ 2*edges J := by
  rw [edges_rows,mul_sum,order,mul_comm d]
  exact (le_of_eq (by simp : (rows J).card*d = ∑ _ ∈ rows J,d)).trans
    (sum_le_sum h.cover)

theorem Band.max (h : Band J d) (hp : 0 < edges J) : ∃ x, d ≤ 2*deg J x := by
  have hr : (rows J).Nonempty := by
    by_contra hh
    rw [edges_rows,not_nonempty_iff_eq_empty.mp hh,sum_empty] at hp
    omega
  obtain ⟨x,hx⟩ := hr
  exact ⟨x,h.cover x hx⟩

theorem degree_le_card (J : Reln W) (x : W) : deg J x ≤ Fintype.card W := card_le_univ _

theorem choose_band (J : Reln W) (f : ℕ → ℕ) (hz : f 0 = 0)
    (hb : Up s (bins (Fintype.card W)) s.ε)
    (hw : Down s (∑ x, f (deg J x)) a) :
    ∃ (I : Reln W) (d : ℕ), Sub I J ∧ Band I d ∧ Down s (∑ x,f (deg I x)) (a-s.ε) := by
  obtain ⟨T,D,_,_,hd,ht,hl⟩ := dyadic univ (deg J) (fun x => f (deg J x))
    (fun x _ => degree_le_card _ x) (fun _ _ h => by rw [h,hz]) hb hw
  refine ⟨cutRows J T,D,cut_le _ _,⟨hd,?_,?_⟩,?_⟩
  · intro x
    rw [cut_deg]
    split
    · exact (ht _ ‹_›).1
    · exact Nat.zero_le _
  · intro x hx
    rw [in_rows,cut_deg] at hx
    rw [cut_deg]
    split
    · exact (ht _ ‹_›).2
    · simp_all
  · apply hl.sub
    apply le_trans _ (sum_le_sum_of_subset (subset_univ T))
    exact sum_le_sum fun x hx => le_of_eq (by rw [cut_deg,ite_eq_left hx])

theorem band_edges (J : Reln W) (hb : Up s (bins (Fintype.card W)) s.ε)
    (hp : 0 < edges J) :
    ∃ (I : Reln W) (d : ℕ), Sub I J ∧ Band I d ∧ 0 < edges I ∧
      ∀ e, Exact s (edges I) e → Up s (edges J) (e+s.ε) := by
  obtain ⟨a,ha⟩ := s.exponent hp
  obtain ⟨I,D,hi,hd,hl⟩ := choose_band J id rfl hb ha.lo
  refine ⟨I,D,hi,hd,hl.pos,?_⟩
  intro e he
  exact ha.hi.relax (by linarith [hl.compare he.hi])

theorem order_le (hs : Sub I J) : order I ≤ order J := card_le_card (rows_mono hs)

theorem edges_le (hs : Sub I J) : edges I ≤ edges J :=
  sum_le_sum fun x _ => deg_mono hs x

end Turaudit.Rect
