module

public import Audit.CompareQuadratic

/-! The three blocks of four monomials are flattened to one length-48 signed sum, with twelve separate triples of translator labels. The sign pattern is fixed for the two inputs being compared. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Compare
open Finset Catalog
open scoped Classical
variable {U Z I : Type} {f : Labels U Z} {b : Bool} {p q : U × U} {x y : U}
    {S : Finset (Atom U)} {n m k : ℕ} {w : World U} {P Q R : World U → Prop}
variable {o : U} {B : Finset U} {j : ℕ} {Λ : ℝ}
variable {V : Finset U} {c d : U}

abbrev Slots := Fin 3 × Fin 4
abbrev ArrayOf {U : Type} (V : Finset U) := Slots → Mono V
abbrev Inputs {U : Type} (B : Finset U) := Slots → ↥B

theorem slots_card : Fintype.card Slots=12 := by
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]

def enum : Fin 48 ≃ Slots × Fin 4 :=
  (Fintype.equivFinOfCardEq (by rw [Fintype.card_prod,slots_card,Fintype.card_fin])).symm

variable (D : Shifts f Λ B c V)

def flat (a : ArrayOf V) (x : Inputs B) : SumInput B 48 :=
  fun i => residual D (a (enum i).1) (x (enum i).1) (enum i).2

def labels (a : ArrayOf V) (x : Inputs B) : Slots → Tag Λ :=
  fun i => tag D (a i) (x i)

def World.total (w : World U) (c : U) (a : ArrayOf V) (x : Inputs B) :=
  ∑ i, w.mono c (a i) (x i).val

def totalOffset (w : World U) (a : ArrayOf V) (x : Inputs B) :=
  ∑ i, offset D w (a i) (x i)

theorem flat_sum (w : World U) (a : ArrayOf V) (x : Inputs B) (o : U) :
    w.sum o (flat D a x) = ∑ i, w.sum o (residual D (a i) (x i)) := by
  let g := fun p : Slots × Fin 4 => w.term o (residual D (a p.1) (x p.1) p.2)
  exact (enum.sum_comp g).trans (Fintype.sum_prod_type g)

theorem expansion (o : U) (a : ArrayOf V) (x : Inputs B) :
    Cost f 108 (fun w => w.total c a x=totalOffset D w a x+w.sum o (flat D a x)) := by
  have he := Cost.each (f:=f) (n:=9) (A:=fun i (w : World U) =>
    w.mono c (a i) (x i).val=offset D w (a i) (x i)+w.sum o (residual D (a i) (x i)))
    (fun i => monomial D o (a i) (x i))
  rw [slots_card] at he
  apply he.map
  intro w hw
  simp only [flat_sum,World.total,totalOffset,hw,sum_add_distrib]

theorem fixed_total {a : ArrayOf V} {x y : Inputs B} (h : labels D a x=labels D a y)
    (w : World U) : totalOffset D w a x=totalOffset D w a y :=
  sum_congr rfl fun i _ => fixed_offset D (congrFun h i) w

variable [Fintype U]
abbrev Bundle (U : Type) [Fintype U] (Λ : ℝ) := (Slots → Tag Λ) × Keys (sumBound U Λ 48)

def bundle (s : Sums f Λ o B 48) (a : ArrayOf V) (x : Inputs B) : Bundle U Λ :=
  (labels D a x,s.label (flat D a x))

theorem collision (s : Sums f Λ o B 48) {a : ArrayOf V} {x y : Inputs B}
    (h : bundle D s a x=bundle D s a y) :
    Cost f 506 (fun w => w.total c a x=w.total c a y) := by
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
  apply (((expansion D o a x).both (expansion D o a y)).both (s.equality _ _ h₂)).map
  intro w hw
  rw [hw.1.1,hw.1.2,hw.2,fixed_total D h₁]

end Turaudit.Compare
