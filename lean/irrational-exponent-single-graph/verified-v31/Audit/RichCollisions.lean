module

public import Audit.RichSwitch

/-! Coordinated deletions retain at least half the original mass. Both bounds refer to the original pairs even after arbitrary further deletions. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Rich
open Finset SimpleGraph Cubic
open scoped Classical
variable {W : Type*} {T : Finset (Tri W)} {S : Finset (Pair W)} {k : ℕ}

theorem retain (hd : Dense T k) (hk : 4 ≤ k) : (T.card:ℝ) ≤ 2*mass T (clean T) := by
  let B := fun b => (pairs T).filter fun e => pt b e.1 = pt b e.2
  have hb (b : Bool) : 4*mass T (B b) ≤ T.card := by
    have h := prescribed hd (filter_subset (fun e => pt b e.1 = pt b e.2) (pairs T))
      false (!b) (pt b) (fun e he => by
        unfold demandAt
        rw [Bool.not_not]
        exact (mem_filter.mp he).2) (fun _ => True) (fun _ _ => trivial)
    have hh (p : Pair W → Prop) (δ : DecidablePred p) :
        mass T (@filter _ p δ (pairs T)) ≤ T.card := by
      exact (mono T (filter_subset _ _)).trans_eq (total T)
    have h' := h.trans (hh _ _)
    exact le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hk : (4:ℝ) ≤ k)
      (show 0 ≤ mass T (B b) from sum_nonneg fun a _ => nonneg T a)) h'
  have hh : pairs T ⊆ clean T ∪ (B false ∪ B true) := by
    intro e he
    by_cases hs : separate e
    · exact mem_union_left _ (mem_filter.mpr ⟨he,hs⟩)
    unfold separate at hs
    push Not at hs
    obtain ⟨b,hb'⟩ := hs
    apply mem_union_right
    cases b
    · exact mem_union_left _ (mem_filter.mpr ⟨he,hb'⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨he,hb'⟩)
  have ha := mass_cover T hh
  rw [total] at ha
  have hc := mass_cover T (Subset.refl (B false ∪ B true) : B false ∪ B true ⊆ B false ∪ B true)
  linarith [hb false,hb true]

theorem next_bound (hd : Dense T k) (hs : S ⊆ pairs T) (b : Bool) (q : W × W) (x : W) :
    (k:ℝ)*Darts.billAt (table T) S b q
      (fun j e => x ∈ (table T).tag ((table T).loc (!j) e)) ≤
        2*Peel.degree (loc b) (cost T) (pairs T) q := by
  let A (a : Bool) := S.filter fun e => loc b e = q ∧ pt (!b) (arm e a)=x
  have ha (a : Bool) : (k:ℝ)*mass T (A a) ≤ Peel.degree (loc b) (cost T) (pairs T) q := by
    apply prescribed (S:=A a) hd ((filter_subset _ _).trans hs) a b (fun _ => x)
      (fun _ h => (mem_filter.mp h).2.2) (fun y => y=q) (fun _ h => (mem_filter.mp h).2.1)
  let B := S.filter fun e => loc b e = q ∧ x ∈ tags (loc (!b) e)
  have hsub : B ⊆ A false ∪ A true := by
    intro e he
    obtain ⟨hy,hl,ht⟩ := mem_filter.mp he
    obtain ⟨a,he⟩ := of_tag ht
    cases a
    · exact mem_union_left _ (mem_filter.mpr ⟨hy,hl,he.symm⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hy,hl,he.symm⟩)
  have hu : (k:ℝ)*mass T B ≤ 2*Peel.degree (loc b) (cost T) (pairs T) q := by
    apply (mul_le_mul_of_nonneg_left (mass_cover T hsub) (Nat.cast_nonneg k : (0:ℝ) ≤ k)).trans
    rw [mul_add,two_mul]
    exact add_le_add (ha false) (ha true)
  refine le_trans (le_of_eq ?_) hu
  unfold Darts.billAt B mass
  simp only [table]
  congr 3

end Turaudit.Rich
