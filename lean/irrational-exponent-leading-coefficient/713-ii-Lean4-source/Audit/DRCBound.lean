module

public import Audit.DRCSample

/-! A finite dependent random choice inequality for arbitrary sets of allowed right vertices. Neither sampling step needs an asymptotic distribution. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Pairs
open Finset SimpleGraph Cubic Glue
open scoped Classical
variable {X Y : Type*} {S : Finset X} {Q : Finset Y} {R : X → Y → Prop}
    {P : Tri X → Prop} {d r M : ℕ} {T : Finset (X × Y)}

theorem sample_bound (hh : ∀ p ∈ fails S P, (Q.filter (right R p)).card ≤ d)
    (hs : ∀ q ∈ Q, ∀ Z ⊆ S, (∀ x ∈ Z, R x q) → (∀ p ∈ full Z, P p) → Z.card*r ≤ M) :
    (count S Q R)^3*r ≤ S.card^2*(Q.card^3*M+S.card^3*d^3*r) := by
  have hm : (count S Q R)^3 ≤ S.card^2*(∑ u ∈ full Q,(common S R u).card) := by
    rw [sum_common]
    exact pow_sum_le_card_mul_sum_pow (f:=fun x => (Q.filter (R x)).card)
      (fun _ _ => Nat.zero_le _) 2
  have ht : ∀ u ∈ full Q, (trim S R P u).card * r ≤ M := by
    intro u hu
    exact hs u.1 ((in_full _).mp hu).1 (trim S R P u)
      (fun _ h => (mem_filter.mp (mem_sdiff.mp h).1).1)
      (fun _ h => (mem_filter.mp (mem_sdiff.mp h).1).2.1) (trim_good S R P u)
  have hb : (∑ u ∈ full Q,(fails (common S R u) P).card) ≤ S.card^3*d^3 := by
    rw [sum_fails]
    have hl : (fails S P).card ≤ S.card^3 :=
      (card_le_card (show fails S P ⊆ full S from filter_subset _ _)).trans (full_card _).le
    apply le_trans _ (Nat.mul_le_mul_right _ hl)
    exact sum_le_card_nsmul _ _ _ (fun p hp => Nat.pow_le_pow_left (hh p hp) _)
  apply (Nat.mul_le_mul_right r hm).trans
  rw [mul_assoc]
  apply Nat.mul_le_mul_left
  apply le_trans (Nat.mul_le_mul_right r (sum_le_sum (s:=full Q) (fun u _ => trim_le S R P u)))
  rw [sum_add_distrib,add_mul,sum_mul,← full_card Q]
  exact Nat.add_le_add (sum_le_card_nsmul _ _ _ ht) (Nat.mul_le_mul_right _ hb)

theorem count_set (ht : ∀ t ∈ T, t.1 ∈ S ∧ t.2 ∈ Q ∧ R t.1 t.2) :
    T.card ≤ count S Q R := by
  apply FinCount.varying (f:=Prod.fst) (fun _ h => (ht _ h).1)
  intro x _
  apply card_le_card_of_injOn Prod.snd
  · intro t hh
    obtain ⟨he,hx⟩ := FinCount.mem.mp hh
    rw [← hx]
    exact mem_filter.mpr (ht _ he).2
  · exact fun _ hu _ hv h => Prod.ext ((FinCount.mem.mp hu).2.trans (FinCount.mem.mp hv).2.symm) h

end Turaudit.Pairs
