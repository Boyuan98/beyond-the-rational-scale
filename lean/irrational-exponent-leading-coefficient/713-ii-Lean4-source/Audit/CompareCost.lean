module

public import Audit.CompareBase

/-! A union of k collections of at most n comparisons costs at most kn. The witness is selected before a world is evaluated and works in every model and orientation. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Compare
open Finset Catalog
open scoped Classical
variable {U Z I : Type} {f : Labels U Z} {b : Bool} {p q : U × U} {x y : U}
    {S : Finset (Atom U)} {n m k : ℕ} {w : World U} {P Q R : World U → Prop}

theorem Cost.group {A : I → World U → Prop} {s : Finset I}
    (h : ∀ i∈s, Cost f n (A i)) :
    Cost f (s.card*n) (fun w => ∀ i∈s, A i w) := by
  have hs : ∀ i, ∃ S : Finset (Atom U), S.card ≤ n ∧
      (i∈s → ∀ w, Meets f w S → A i w) := by
    intro i
    by_cases hi : i∈s
    · obtain ⟨S,hS,hq⟩ := h i hi
      exact ⟨S,hS,fun _ => hq⟩
    exact ⟨∅,by simp,fun hh => (hi hh).elim⟩
  choose S hS hq using hs
  refine ⟨s.biUnion S,card_biUnion_le.trans ?_,?_⟩
  · simpa using (sum_le_sum (s:=s) (f:=fun i => (S i).card) (g:=fun _ => n) (fun i _ => hS i))
  intro w hw i hi
  exact hq i hi w fun a ha => hw a (mem_biUnion.mpr ⟨i,hi,ha⟩)

theorem Cost.each [Fintype I] {A : I → World U → Prop} (h : ∀ i, Cost f n (A i)) :
    Cost f (Fintype.card I*n) (fun w => ∀ i, A i w) := by
  have he := Cost.group (s:=univ) (A:=A) (fun i _ => h i)
  simpa only [card_univ,mem_univ,forall_const] using he

theorem Cost.diff (h : f false p=f false q) :
    Cost f 1 (fun w => w.diff p=w.diff q) := Cost.pair h

theorem Cost.ratio (h : f true p=f true q) :
    Cost f 1 (fun w => w.ratio p=w.ratio q) := Cost.pair h

theorem Cons.lower (h : Cons f m) (hn : n≤m) : Cons f n :=
  fun s hs => h s (hs.trans hn)

theorem Cons.distinct (hc : Cons f m) (h : Cost f n (fun w => w.X x=w.X y))
    (hn : n+1≤m) : x=y := by
  by_contra hne
  obtain ⟨w,he,hh⟩ := (h.both (Cost.ne hne)).realize hc hn
  exact hh he

structure Proper (f : Labels U Z) : Prop where
  left : ∀ b x y z, f b (x,y)=f b (x,z) → y=z
  right : ∀ b x y z, f b (y,x)=f b (z,x) → y=z

theorem Cons.proper (hc : Cons f m) (hm : 2≤m) : Proper f := by
  constructor
  · intro b x y z he
    refine hc.distinct ((Cost.pair he).map ?_) hm
    intro w h
    cases b
    · change w.X x-w.X y=w.X x-w.X z at h
      exact sub_right_injective h
    · change w.X x/w.X y=w.X x/w.X z at h
      exact (mul_left_cancel₀ (w.nz x) ((div_eq_div_iff (w.nz y) (w.nz z)).mp h)).symm
  · intro b x y z he
    refine hc.distinct ((Cost.pair he).map ?_) hm
    intro w h
    cases b
    · change w.X y-w.X x=w.X z-w.X x at h
      simpa only [sub_add_cancel] using congrArg (fun v => v+w.X x) h
    · change w.X y/w.X x=w.X z/w.X x at h
      exact mul_right_cancel₀ (w.nz x) ((div_eq_div_iff (w.nz x) (w.nz x)).mp h)

end Turaudit.Compare
