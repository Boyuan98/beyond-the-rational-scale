module

public import Audit.CompareTerm

/-! The j+1 linking labels determine a choice of representatives for a fixed input. The boundary cases are included by using Fin (j+1), with the common origin at both ends. -/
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

def src (o : U) (r : Chain U j) : Fin (j+1) → U := Fin.cons (α:=fun _ => U) o (fun i => (r i).2)

def dst (o : U) (r : Chain U j) : Fin (j+1) → U := Fin.snoc (α:=fun _ => U) (fun i => (r i).1) o

def link (o : U) (r : Chain U j) (i : Fin (j+1)) := (src o r i,dst o r i)

def record (f : Labels U Z) (o : U) (r : Chain U j) (i : Fin (j+1)) :=
  f false (link o r i)

theorem trace_step (hf : Proper f) (he : record f o r=record f o s) (i : Fin j)
    (hh : src o r i.castSucc=src o s i.castSucc) : (r i).1=(s i).1 := by
  have h : f false (src o r i.castSucc,dst o r i.castSucc)=
      f false (src o s i.castSucc,dst o s i.castSucc) := congrFun he i.castSucc
  rw [hh] at h
  simpa only [dst,Fin.snoc_castSucc] using hf.left _ _ _ _ h

theorem trace_inj (hf : Proper f) (hr : ∀ i, usePair f o (u i) (r i))
    (hs : ∀ i, usePair f o (u i) (s i)) (he : record f o r=record f o s) : r=s := by
  have hh : ∀ i, src o r i=src o s i := by
    intro i
    induction i using Fin.induction with
    | zero => simp only [src,Fin.cons_zero]
    | succ k ih =>
      simp only [src,Fin.cons_succ]
      exact deterministic hf (hr k) (hs k) (trace_step hf he k ih)
  funext i
  refine Prod.ext (trace_step hf he i (hh i.castSucc)) ?_
  simpa only [src,Fin.cons_succ] using hh i.succ

variable [Fintype U]

def choices (f : Labels U Z) (o : U) (u : SumInput B j) :=
  Fintype.piFinset (fun i => options f o (u i))

def codes (f : Labels U Z) (o : U) (u : SumInput B j) :=
  (choices f o u).image (record f o)

theorem choice_iff : r∈choices f o u ↔ ∀ i, usePair f o (u i) (r i) := by
  simp only [choices,Fintype.mem_piFinset,options,mem_filter,mem_univ,true_and]

theorem code_count [Fintype Z] (hc : Scale f Λ) (hb : Base f Λ o B)
    (u : SumInput B j) : (many U Λ)^j ≤ ((codes f o u).card:ℝ) := by
  have hi : Set.InjOn (record f o) (choices f o u : Set (Chain U j)) :=
    fun _ hr _ hs he => trace_inj hc.proper (choice_iff.mp hr) (choice_iff.mp hs) he
  rw [codes,card_image_iff.mpr hi,choices,Fintype.card_piFinset,Nat.cast_prod]
  have hh := prod_le_prod₀ (s:=univ) (f:=fun _ : Fin j => many U Λ)
    (fun _ _ => hc.many_pos.le) (fun i _ => option_count hb (u i))
  simpa only [prod_const,card_univ,Fintype.card_fin] using hh

end Turaudit.Compare
