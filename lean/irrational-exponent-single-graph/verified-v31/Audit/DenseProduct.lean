module

public import Audit.DenseRows

/-! Construct a complete rectangle with a prescribed number of rows and a positive proportion of columns. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Cubic
open Finset
open scoped Classical
variable {X Y : Type*} {A : Finset X} {B : Finset Y} {R : X → Y → Prop} {c r : ℕ}

theorem build_rows (hc : 0 < c) (h : ∀ y ∈ B, A.card ≤ 2*c*colDeg A R y)
    (ha : 4*c*r ≤ A.card) :
    ∃ P Q, P ⊆ A ∧ Q ⊆ B ∧ P.card = r ∧ B.card ≤ (4*c)^r*Q.card ∧
      ∀ x ∈ P, ∀ y ∈ Q, R x y := by
  induction r with
  | zero => exact ⟨∅,B,by simp⟩
  | succ r ih =>
    have hh : 4*c*r < A.card := by rw [Nat.mul_succ] at ha; omega
    obtain ⟨P,Q,hp,hq,he,hn,hr⟩ := ih hh.le
    obtain ⟨x,hx,hw⟩ := more_row A Q R c hc (P:=P) (he.symm ▸ hh) (fun y hy => h _ (hq hy))
    obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hx
    refine ⟨insert x P,Q.filter (R x),insert_subset h₁ hp,(filter_subset _ _).trans hq,
      by rw [card_insert_of_notMem h₂,he],?_,?_⟩
    · rw [pow_succ,mul_assoc]
      exact hn.trans (Nat.mul_le_mul_left _ hw)
    · intro z hz y hy
      rcases mem_insert.mp hz with rfl|hz
      · exact (mem_filter.mp hy).2
      · exact hr _ hz y (mem_filter.mp hy).1

def cost (c r : ℕ) := 2*c*(4*c)^r

theorem cost_pos (r : ℕ) (hc : 0<c) : 0 < cost c r := by unfold cost;positivity

theorem col_member (R : X → Y → Prop) {x : X} {y : Y} (ha : x ∈ A) (hh : R x y) :
    x ∈ A.filter (fun z => R z y) := mem_filter.mpr ⟨ha,hh⟩

theorem rectangle (hc : 0<c) (hr : 0<r) (ha : 4*c*r ≤ A.card)
    {T : Finset (X × Y)} (ht : T ⊆ A ×ˢ B) (he : A.card*B.card ≤ c*T.card) :
    ∃ P Q, P ⊆ A ∧ Q ⊆ B ∧ P.card = r ∧ B.card ≤ cost c r*Q.card ∧ P ×ˢ Q ⊆ T := by
  let R := fun x y => (x,y) ∈ T
  have hh : T.card ≤ ∑ y ∈ B,colDeg A R y := by
    apply FinCount.varying (f:=Prod.snd) (fun _ h => (mem_product.mp (ht h)).2)
    intro y _
    apply card_le_card_of_injOn Prod.fst
    · rintro ⟨x,t⟩ h
      obtain ⟨hh,ht'⟩ := FinCount.mem.mp h
      apply col_member R (mem_product.mp (ht hh)).1
      subst y
      exact hh
    · exact fun _ hu _ hv he => Prod.ext he ((FinCount.mem.mp hu).2.trans (FinCount.mem.mp hv).2.symm)
  have hu := keep_dense A B R c ((by positivity : 0 < 4*c*r).trans_le ha)
    (he.trans (Nat.mul_le_mul_left _ hh))
  obtain ⟨P,Q,hp,hq,he,hn,hx⟩ := build_rows (R:=R) (B:=denseCols A B R c) hc
    (fun _ h => (mem_filter.mp h).2) ha
  refine ⟨P,Q,hp,hq.trans (filter_subset _ _),he,?_,?_⟩
  · rw [cost,mul_assoc]
    exact hu.trans (Nat.mul_le_mul_left _ hn)
  · rintro ⟨x,y⟩ h
    exact hx _ (mem_product.mp h).1 _ (mem_product.mp h).2

end Turaudit.Cubic
