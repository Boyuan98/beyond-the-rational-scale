module

public import Audit.SymbolLaws

/-! The symbol quotient carries a genuine field structure. Operations are checked through their bounded witnesses. Only a small collection of individual equations is guaranteed to hold in any one realization. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Symbols
open Finset Compare
open scoped Classical
variable {U Z Y : Type} {f : Compare.Labels U Z} {V : Finset U}
    {w : World U} {c : U} {p q : Pair V} {m n : ℕ}
variable {r s t : Sym V} {a : Form V}
variable [Fintype Y] {b : Op}
variable (D : Data f V Y)

theorem inverse (x : Carrier D) (hx : x≠origin D) : times D x (recip D x)=unit D := by
  have hn := ((apart D hx).both (origin_val D)).map
    (Q:=fun w => val D w x≠0) (fun _ he => he.2 ▸ he.1)
  refine equal D ((((mul_val D x (recip D x)).both (recip_val D x)).both
    ((unit_val D).both hn)).map ?_) (by decide)
  intro w he
  rw [he.1.1,he.1.2,he.2.1,mul_inv_cancel₀ he.2.2]

theorem inverse_zero : recip D (origin D)=origin D := by
  refine equal D (((recip_val D (origin D)).both (origin_val D)).map ?_) (by decide)
  intro w he
  rw [he.1,he.2,inv_zero]

theorem unit_ne : unit D≠origin D := by
  intro he
  obtain ⟨w,hu,hz⟩ := ((unit_val D).both (origin_val D)).realize D.ok (by decide)
  rw [he,hz] at hu
  exact zero_ne_one hu

abbrev field : Field (Carrier D) :=
  letI : Add (Carrier D) := ⟨plus D⟩
  letI : Mul (Carrier D) := ⟨times D⟩
  letI : Neg (Carrier D) := ⟨opposite D⟩
  letI : Inv (Carrier D) := ⟨recip D⟩
  letI : Zero (Carrier D) := ⟨origin D⟩
  letI : One (Carrier D) := ⟨unit D⟩
  Field.ofMinimalAxioms (Carrier D)
    (associative D .plus (.inl rfl)) (zero_plus D) (cancel D)
    (associative D .times (.inr rfl)) (commute D) (one_times D) (inverse D)
    (inverse_zero D) (distrib D) ⟨_,_,unit_ne D⟩

attribute [instance] field

theorem zero_fact : Cost f 1021 (fun w => val D w 0=0) :=
  (origin_val D).weaken (by decide)

theorem one_fact : Cost f 1021 (fun w => val D w 1=1) :=
  (unit_val D).weaken (by decide)

theorem add_fact (x y : Carrier D) :
    Cost f 1021 (fun w => val D w (x+y)=val D w x+val D w y) :=
  add_val D x y

theorem mul_fact (x y : Carrier D) :
    Cost f 1021 (fun w => val D w (x*y)=val D w x*val D w y) :=
  mul_val D x y

theorem ne_fact {x y : Carrier D} (h : x≠y) :
    Cost f 1021 (fun w => val D w x≠val D w y) :=
  (apart D h).weaken (by decide)

end Turaudit.Symbols
