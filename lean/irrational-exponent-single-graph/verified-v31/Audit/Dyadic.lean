module

public import Audit.PowerTable

/-! A weighted dyadic choice with an explicit logarithmic loss and a two-sided bound on every retained fibre. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Rect
open Finset SimpleGraph
open scoped Classical
variable {X : Type*} {S : Finset X} {B : ℕ} {s : Scale} {a : ℝ}

def bins (B : ℕ) := Nat.log 2 B + 1
def bucket (S : Finset X) (f : X → ℕ) (i : ℕ) :=
  S.filter fun x => 0 < f x ∧ Nat.log 2 (f x) = i

theorem by_bins (S : Finset X) (f w : X → ℕ) (hb : ∀ x ∈ S, f x ≤ B)
    (hz : ∀ x ∈ S, f x = 0 → w x = 0) :
    ∑ i ∈ range (bins B), ∑ x ∈ bucket S f i, w x = ∑ x ∈ S, w x := by
  let T := S.filter fun x => 0 < f x
  have h : ∀ x ∈ T, Nat.log 2 (f x) ∈ range (bins B) := by
    intro x hx
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (hb x (mem_filter.mp hx).1)))
  have he : ∀ i, bucket S f i = T.filter fun x => Nat.log 2 (f x)=i := by
    intro i
    ext x
    simp [bucket,T,and_assoc]
  simp_rw [he]
  rw [sum_fiberwise_of_maps_to h w]
  apply sum_subset (filter_subset _ _)
  intro x hx hn
  exact hz x hx (Nat.eq_zero_of_not_pos fun hp => hn (mem_filter.mpr ⟨hx,hp⟩))

theorem dyadic (S : Finset X) (f w : X → ℕ) (hb : ∀ x ∈ S, f x ≤ B)
    (hz : ∀ x ∈ S, f x = 0 → w x = 0)
    (hbin : Up s (bins B) s.ε) (hl : Down s (∑ x ∈ S, w x) a) :
    ∃ (T : Finset X) (d : ℕ), T ⊆ S ∧ T.Nonempty ∧ 0<d ∧
      (∀ x ∈ T, f x ≤ d ∧ d ≤ 2*f x) ∧ Down s (∑ x ∈ T,w x) (a-s.ε) := by
  have hr : (range (bins B)).Nonempty := ⟨0,mem_range.mpr (Nat.succ_pos _)⟩
  obtain ⟨i,_,hm⟩ := exists_max_image (range (bins B)) (fun i => ∑ x ∈ bucket S f i, w x) hr
  have hc : (∑ x ∈ S,w x) ≤ bins B * (∑ x ∈ bucket S f i,w x) := by
    rw [← by_bins S f w hb hz]
    simpa using sum_le_card_nsmul _ _ _ hm
  have ht := hl.div hc hbin (c:=a-s.ε) (by linarith)
  have hn : (bucket S f i).Nonempty := by
    by_contra hh
    have hv := ht.pos
    simp [not_nonempty_iff_eq_empty.mp hh] at hv
  refine ⟨_,2*2^i,filter_subset _ _,hn,by positivity,?_,ht⟩
  intro x hx
  obtain ⟨hp,he⟩ := (mem_filter.mp hx).2
  rw [← he]
  have hs := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (f x)
  rw [pow_succ'] at hs
  exact ⟨hs.le,Nat.mul_le_mul_left _ (Nat.pow_log_le_self 2 hp.ne')⟩

end Turaudit.Rect
