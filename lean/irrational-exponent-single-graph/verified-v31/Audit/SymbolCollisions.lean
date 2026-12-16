module

public import Audit.SymbolSize

/-! Count all ordered non-diagonal collisions. Twice the codomain must be smaller than the input set, and the collision sets for distinct classes must be disjoint. No finite-field estimates are invoked. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Symbols
open Finset Compare
open scoped Classical
open FinCount Transport
variable {I A Y : Type} [Fintype I] [Fintype A] [Fintype Y]

def hits (g : I → Y) := (twins univ g).filter fun z => z.1≠z.2

omit [Fintype Y] in
theorem hit_iff {g : I → Y} {x y : I} : (x,y)∈hits g ↔ g x=g y ∧ x≠y := by
  simp only [hits,mem_filter,twins_mem,mem_univ,true_and]

theorem count (g : I → Y) (hg : 2*Fintype.card Y < Fintype.card I) :
    (Fintype.card I)^2 ≤ 2*Fintype.card Y*(hits g).card := by
  let D := (univ : Finset I).image fun x => (x,x)
  have hs : twins univ g ⊆ hits g ∪ D := by
    rintro ⟨x,y⟩ he
    by_cases h : x=y
    · subst y
      exact mem_union_right _ (on_image.mpr ⟨x,mem_univ _,rfl⟩)
    exact mem_union_left _ (on_filter.mpr ⟨he,h⟩)
  have he := (sharing (S:=univ) (f:=g) (fun i _ => mem_univ _)).trans
    (Nat.mul_le_mul_left _ ((card_le_card hs).trans
      ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))))
  rw [card_univ,card_univ] at he
  nlinarith only [he,Nat.mul_le_mul_right (Fintype.card I) hg.le]

theorem pack (g : A → I → Y) (hg : 2*Fintype.card Y < Fintype.card I)
    (hh : ∀ a b i j, g a i=g a j → g b i=g b j → i≠j → a=b) :
    Fintype.card A ≤ 2*Fintype.card Y := by
  have hd : ((univ : Finset A) : Set A).PairwiseDisjoint (fun a => hits (g a)) := by
    intro a _ b _ hn
    apply disjoint_left.mpr
    rintro ⟨i,j⟩ ha hb
    exact hn (hh a b i j (hit_iff.mp ha).1 (hit_iff.mp hb).1 (hit_iff.mp ha).2)
  have hu := card_le_univ ((univ : Finset A).biUnion fun a => hits (g a))
  rw [card_biUnion hd,Fintype.card_prod,←sq] at hu
  have hc := sum_le_sum (s:=univ) (fun a _ => count (g a) hg)
  rw [sum_const,smul_eq_mul,card_univ,←mul_sum] at hc
  exact Nat.le_of_mul_le_mul_right (hc.trans (Nat.mul_le_mul_left _ hu))
    (pow_pos (by omega : 0<Fintype.card I) 2)

variable {U Z : Type} {f : Compare.Labels U Z} {V : Finset U}

theorem upper (D : Data f V Y) : Fintype.card (Carrier D) ≤ 2*Fintype.card Y :=
  pack (color D) D.code.gap (fun _ _ _ _ => one_class D)

end Turaudit.Symbols
