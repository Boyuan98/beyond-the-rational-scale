module

public import Audit.CompareTranslate

/-! One signed quadratic monomial uses three translator labels and four signed variables. For any anchor the four anchored differences have the same sum as the residual, since their signs cancel. -/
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
variable {i t : ↥V} {z z' : ↥B}

abbrev Shifts (f : Labels U Z) (Λ : ℝ) (B : Finset U) (c : U) (V : Finset U) :=
  ∀ i : ↥V, Translation f Λ B c i.val

abbrev Mono {U : Type} (V : Finset U) := Bool × ↥V × ↥V
abbrev Tag (Λ : ℝ) := Keys (stepBound Λ) × Keys (stepBound Λ) × Keys (stepBound Λ)

def sign {K : Type} [Field K] (b : Bool) (x : K) := if b then -x else x

def World.mono (w : World U) (c : U) (v : Mono V) (x : U) :=
  sign v.1 (w.g c v.2.1.val*(w.g c v.2.2.val*w.X x))

variable (D : Shifts f Λ B c V)

def tag (v : Mono V) (z : ↥B) : Tag Λ :=
  let i := D v.2.1
  let j := D v.2.2
  (j.label z,i.label (j.pos z),i.label (j.neg z))

def offset (w : World U) (v : Mono V) (z : ↥B) :=
  let i := D v.2.1
  let j := D v.2.2
  sign v.1 (w.g c v.2.1.val*(w.g c v.2.2.val*w.X (j.rep z).val)+
    w.g c v.2.1.val*w.X (i.rep (j.pos z)).val-w.g c v.2.1.val*w.X (i.rep (j.neg z)).val)

def residual (v : Mono V) (z : ↥B) : SumInput B 4 :=
  let i := D v.2.1
  let j := D v.2.2
  ![(v.1,i.pos (j.pos z)),(!v.1,i.neg (j.pos z)),(!v.1,i.pos (j.neg z)),(v.1,i.neg (j.neg z))]

theorem fixed_offset {v : Mono V} (hh : tag D v z=tag D v z') (w : World U) :
    offset D w v z=offset D w v z' := by
  obtain ⟨h₁,h₂,h₃⟩ := show
      (D v.2.2).label z=(D v.2.2).label z' ∧
      (D v.2.1).label ((D v.2.2).pos z)=(D v.2.1).label ((D v.2.2).pos z') ∧
      (D v.2.1).label ((D v.2.2).neg z)=(D v.2.1).label ((D v.2.2).neg z')
      from by simpa only [tag,Prod.mk.injEq] using hh
  simp only [offset,(D v.2.2).fixed _ _ h₁,(D v.2.1).fixed _ _ h₂,(D v.2.1).fixed _ _ h₃]

theorem residual_sum (w : World U) (o : U) (v : Mono V) (z : ↥B) :
    w.sum o (residual D v z)=
      sign v.1 ((w.X ((D v.2.1).pos ((D v.2.2).pos z)).val-
        w.X ((D v.2.1).neg ((D v.2.2).pos z)).val)-
        (w.X ((D v.2.1).pos ((D v.2.2).neg z)).val-
        w.X ((D v.2.1).neg ((D v.2.2).neg z)).val)) := by
  rcases v with ⟨_|_,i,j⟩ <;>
    simp [World.sum,Fin.sum_univ_four,residual,World.term,World.diff,turn,sign] <;> ring

theorem monomial (o : U) (v : Mono V) (z : ↥B) :
    Cost f 9 (fun w => w.mono c v z.val=offset D w v z+w.sum o (residual D v z)) := by
  let i := D v.2.1
  let j := D v.2.2
  apply ((j.formula z).both ((i.formula (j.pos z)).both (i.formula (j.neg z)))).map
  intro w he
  rw [residual_sum,World.mono,he.1,mul_add,mul_sub,he.2.1,he.2.2]
  simp only [offset,sign,i,j]
  split <;> ring

end Turaudit.Compare
