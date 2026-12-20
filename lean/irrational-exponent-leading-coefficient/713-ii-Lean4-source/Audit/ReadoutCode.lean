module

public import Audit.ReadoutTags
public import Audit.ReadoutMissing

/-! The actual tag columns supply the separated code required by the rank argument. This is the bridge from local row tests to the lower bound on the number of trace evaluation points. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Readout
open Finset Local Module
open scoped Classical
variable {L : Type} [Field L] {k b n : ℕ} {σ : L ≃+* L} {g z x y u v : L}
variable {t : Table L}
variable (hc : Accepts k t b) (hb : 1000≤b)
open PlaneField
variable [Fintype L]

def labels (t : Table L) (i : Fin 3) := t.S.image fun x => (t.row x).tag i

include hc hb in
theorem separated : Trace.SeparatedCode (Trace.meanTrace (fix t.σ)) t.S := by
  let f : ↥t.S → ((i : Fin 3) → ↥(labels t i)) := fun x i =>
    ⟨(t.row x.val).tag i,Transport.on_image.mpr ⟨x.val,x.property,rfl⟩⟩
  have hi : Function.Injective f := by
    intro x y he
    exact Subtype.ext (tag_inj hc hb x.property y.property
      (funext fun i => congrArg Subtype.val (congrFun he i)))
  refine ⟨labels t,?_,⟨⟨f,hi⟩⟩⟩
  intro i x hx y hy hn ht
  obtain ⟨a,ha,rfl⟩ := Transport.on_image.mp hx
  obtain ⟨c,hl,rfl⟩ := Transport.on_image.mp hy
  apply tag_separate hc hb ha hl hn
  have h₁ := average_proj (regular hc hb) (((t.row c).tag i-(t.row a).tag i)^2)
  unfold average at h₁
  rw [ht,map_zero] at h₁
  exact h₁

include hc hb in
theorem avg_eval (u : L) : Proves k t 7 (fun p =>
    Proj p.lab.t.σ 1 (p.v u) (p.v (average t.σ u))) := by
  apply ((proj k (average_proj (regular hc hb) u)).both (fields k t).one).map
  intro a he
  rw [←he.2]
  exact he.1

end Turaudit.Readout
