module

public import Audit.OrbitWords

/-! Interpolate directly on a multiset of evaluation points. Vanishing moments force the sum of coefficients at each distinct point to vanish. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.OrbitRows
open Finset Level Freedom
open scoped Classical
variable {I H K : Type} {n : ℕ} [Field K] [Fintype H] {x : H → I → K} {a : H → K}

theorem isolate (h : Moments x a n) (z : I → K) (s : Finset H)
    (hs : ∀ i, x i≠z → a i≠0 → i∈s) (hc : s.card≤n) :
    (∑ i, if x i=z then a i else 0)=0 := by
  induction n generalizing a s with
  | zero =>
    have hh := h (fun _ => none)
    simp only [blank,mul_one] at hh
    apply Eq.trans _ hh
    refine sum_congr rfl fun i _ => ?_
    split
    · rfl
    · rename_i hn
      by_contra hq
      exact (card_pos.mpr ⟨i,hs i hn (Ne.symm hq)⟩).not_ge hc
  | succ n ih =>
    by_cases he : ∃ i, x i≠z ∧ a i≠0
    · obtain ⟨i,hi,ha⟩ := he
      obtain ⟨j,hj⟩ := Function.ne_iff.mp hi
      have h' := cut h j (x i j)
      have hu : ∀ t, x t≠z → a t*(x t j-x i j)≠0 → t∈s.erase i := by
        intro t ht hh
        rw [mul_ne_zero_iff] at hh
        exact mem_erase.mpr ⟨fun et => hh.2 (by rw [et,sub_self]), hs _ ht hh.1⟩
      have hb := ih h' _ hu (by rw [card_erase_of_mem (hs _ hi ha)];omega)
      apply (mul_eq_zero.mp (show (∑ i, if x i=z then a i else 0)*(z j-x i j)=0 from ?_)).resolve_right
        (sub_ne_zero.mpr hj.symm)
      rw [sum_mul]
      apply Eq.trans _ hb
      apply sum_congr rfl
      intro t _
      by_cases ht : x t=z <;> simp [ht]
    push Not at he
    have hh := h (fun _ => none)
    simp only [blank,mul_one] at hh
    apply Eq.trans _ hh
    exact sum_congr rfl fun i _ => by
      by_cases hi : x i=z
      · simp [hi]
      simp [hi,he i hi]

end Turaudit.OrbitRows
