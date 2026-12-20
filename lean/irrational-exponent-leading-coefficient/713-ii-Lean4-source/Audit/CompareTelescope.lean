module

public import Audit.CompareChain

/-! Equality of the two link records yields one certified equality using two representatives per term and one comparison per link. Reverse signs are treated term by term. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Compare
open Finset Catalog
open scoped Classical
variable {U Z I : Type} {f : Labels U Z} {b : Bool} {p q : U × U} {x y : U}
    {S : Finset (Atom U)} {n m k : ℕ} {w : World U} {P Q R : World U → Prop}
variable {o : U} {B : Finset U} {j : ℕ} {Λ : ℝ}
variable {r s : Chain U j} {u v : SumInput B j}

theorem telescope (w : World U) (o : U) (r : Chain U j) :
    (∑ i, w.diff (link o r i)) = -(∑ i, w.diff (r i)) := by
  unfold World.diff link
  simp only [sum_sub_distrib]
  rw [Fin.sum_univ_succ (fun i => w.X (src o r i)),Fin.sum_univ_castSucc (fun i => w.X (dst o r i))]
  simp only [src,dst,Fin.cons_zero,Fin.cons_succ,Fin.snoc_last,Fin.snoc_castSucc]
  ring

theorem cost_terms (h : ∀ i, usePair f o (u i) (r i)) :
    Cost f j (fun w => (∑ i, w.diff (r i))=w.sum o u) := by
  have hh := Cost.each (A:=fun i (w : World U) => w.diff (r i)=w.term o (u i))
    (fun i => value (h i))
  rw [Fintype.card_fin,mul_one] at hh
  exact hh.map fun _ he => sum_congr rfl fun i _ => he i

theorem cost_links (h : record f o r=record f o s) :
    Cost f (j+1) (fun w => (∑ i, w.diff (r i))=∑ i, w.diff (s i)) := by
  have hh := Cost.each (f:=f) (A:=fun i (w : World U) =>
      w.diff (link o r i)=w.diff (link o s i)) (fun i => Cost.diff (congrFun h i))
  rw [Fintype.card_fin,mul_one] at hh
  apply hh.map
  intro w he
  have hz : (∑ i, w.diff (link o r i))=∑ i, w.diff (link o s i) :=
    sum_congr rfl fun i _ => he i
  rw [telescope,telescope] at hz
  exact neg_injective hz

theorem cost_common [Fintype U]
    (h : ∃ z∈codes f o u, z∈codes f o v) :
    Cost f (3*j+1) (fun w => w.sum o u=w.sum o v) := by
  obtain ⟨z,h₁,h₂⟩ := h
  obtain ⟨r,hr,rfl⟩ := Transport.on_image.mp h₁
  obtain ⟨s,hs,he⟩ := Transport.on_image.mp h₂
  have hc := ((cost_terms (choice_iff.mp hr)).both
    (cost_terms (choice_iff.mp hs))).both (cost_links he)
  apply (hc.weaken (m:=3*j+1) (by omega)).map
  exact fun _ hh => hh.1.1.symm.trans (hh.2.symm.trans hh.1.2)

end Turaudit.Compare
