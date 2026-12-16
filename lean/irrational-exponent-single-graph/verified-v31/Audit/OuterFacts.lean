module

public import Audit.OuterName

/-! Transport each of the five kinds of field fact to inner names. Four conditions suffice regardless of characteristic or either extension degree. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Outer
open Finset Module PlaneField PlaneModel Local
open scoped Classical
variable {k : ℕ} {R : Type} [Field R] {τ : R ≃+* R} 
    {Ω : Type*} {Γ : Set (Ω → Prop)} {T : Ω → Tower k} {ψ : ∀ ω, R → (T ω).K}
variable (g : Phase Γ T ψ τ)
include g

theorem Phase.fact (f : Symbols.Fact ↥(fix τ)) :
    Witness Γ 4 (fun ω => f.holds (name T ψ τ ω)) := by
  cases f with
  | zero =>
    apply ((g.name_eq 0).both g.fields.zero).weaken (v:=4) (by decide) |>.map
    intro ω h
    apply (algebraMap (T ω).a.L (T ω).K).injective
    exact h.1.trans (h.2.trans (map_zero _).symm)
  | one =>
    apply ((g.name_eq 1).both g.fields.one).weaken (v:=4) (by decide) |>.map
    intro ω h
    apply (algebraMap (T ω).a.L (T ω).K).injective
    exact h.1.trans (h.2.trans (map_one _).symm)
  | add x y =>
    apply (((g.name_eq x).both (g.name_eq y)).both
      ((g.name_eq (x+y)).both (g.fields.add x.val y.val))).map
    intro ω h
    change name T ψ τ ω (x+y)=name T ψ τ ω x+name T ψ τ ω y
    apply (algebraMap (T ω).a.L (T ω).K).injective
    rw [map_add,h.1.1,h.1.2,h.2.1]
    exact h.2.2
  | mul x y =>
    apply (((g.name_eq x).both (g.name_eq y)).both
      ((g.name_eq (x*y)).both (g.fields.mul x.val y.val))).map
    intro ω h
    change name T ψ τ ω (x*y)=name T ψ τ ω x*name T ψ τ ω y
    apply (algebraMap (T ω).a.L (T ω).K).injective
    rw [map_mul,h.1.1,h.1.2,h.2.1]
    exact h.2.2
  | ne x y hn =>
    apply (((g.name_eq x).both (g.name_eq y)).both (g.fields.ne
      (Subtype.val_injective.ne hn))).weaken (v:=4) (by decide) |>.map
    intro ω h he
    apply h.2
    rw [←h.1.1,←h.1.2,he]

end Turaudit.Outer
