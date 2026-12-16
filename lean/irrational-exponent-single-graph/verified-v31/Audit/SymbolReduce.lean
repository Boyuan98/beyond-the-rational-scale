module

public import Audit.SymbolForms

/-! Every nontrivial collision gives a valid reduction. To exclude equal second indices use one more local comparison, rather than assuming all named values are simultaneously distinct in an arbitrary assignment. -/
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

structure Data (f : Compare.Labels U Z) (V : Finset U) (Y : Type) [Fintype Y] where
  code : Code f V Y
  ok : Cons f 10000

variable (D : Data f V Y)

theorem different (hh : D.code.tag (form b r s) p=D.code.tag (form b r s) q)
    (hne : p≠q) : p.2≠q.2 := by
  intro he
  apply hne
  refine Prod.ext (Subtype.ext ?_) he
  apply D.ok.distinct (n:=506+2) _ (by decide)
  apply ((D.code.detect _ _ _ hh).both (nonzero f D.code.ref b r s)).map
  intro w hw
  have h := hw.1
  unfold World.linear at h
  rw [he] at h
  exact mul_left_cancel₀ hw.2.1 (add_right_cancel h)

theorem collapse (hh : D.code.tag (form b r s) p=D.code.tag (form b r s) q)
    (hne : p≠q) : Cost f 509 (fun w =>
    eval w (out p q (different D hh hne))=calcOp b (eval w r) (eval w s)) := by
  have hd : (delta p q).1≠(delta p q).2 := different D (p:=p) (q:=q) hh hne
  apply (((D.code.detect _ _ _ hh).both (nonzero f D.code.ref b r s)).both
    (nz f hd)).map
  intro w hw
  rw [←hw.1.2.2]
  change diff w (change p q)/diff w (delta p q)=_
  rw [div_eq_div_iff hw.2 hw.1.2.1,mul_comm (diff w (change p q))]
  exact reduction w _ _ hw.1.1

theorem clash (a : Form V) : ∃ p q, D.code.tag a p=D.code.tag a q ∧ p≠q := by
  by_contra! he
  have hi : Function.Injective (D.code.tag a) := fun _ _ h => he _ _ h
  have hu := Fintype.card_le_of_injective _ hi
  have hg := D.code.gap
  omega

include D in
theorem reduce (b : Op) (r s : Sym V) : ∃ t : Sym V,
    Cost f 509 (fun w => eval w t=calcOp b (eval w r) (eval w s)) := by
  obtain ⟨p,q,hh,hne⟩ := clash D (form b r s)
  exact ⟨_,collapse D hh hne⟩

end Turaudit.Symbols
