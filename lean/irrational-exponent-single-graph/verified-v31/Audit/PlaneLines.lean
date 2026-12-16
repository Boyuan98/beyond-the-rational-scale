module

public import Audit.PlaneLabels

/-! The exact size of the line set and its inverse description. Equal slope, argument and tail determine a line among the selected lines. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.PlaneModel
open Finset Module Readout
open scoped Classical
variable {k : ℕ} (T : Tower k)
def Tower.lines := univ.image T.line

theorem Tower.count :
    T.lines.card=(Fintype.card T.K-Fintype.card T.a.L)*
      (Fintype.card T.a.L)^(k-118)*T.a.t.S.card := by
  rw [lines,card_image_of_injective _ T.injective,card_univ]
  unfold Label
  rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,
    Fintype.card_coe,Fintype.card_coe,T.slopes_count]
  ring

theorem Tower.numerical {j q : ℕ} (hl : Fintype.card T.a.L=q^period k j)
    (hs : T.a.t.S.card=q^(period k j-d j)-1) : T.lines.card=Affine.lines k j q := by
  rw [T.count,T.card,hl,hs]
  unfold Affine.lines Affine.q Affine.stars Affine.inputs
  rw [Nat.sub_sub]

theorem Tower.exists_label {l : T.K × T.K} (hl : l ∈ T.lines) :
    ∃ u : T.Label, T.line u=l := by
  obtain ⟨u,_,hu⟩ := Transport.on_image.mp hl
  exact ⟨u,hu⟩

def Tower.read (l : T.K × T.K) := unpack T.wide (vector T.a.L k l.1 l.2)

theorem Tower.decode {l : T.K × T.K} (hl : l ∈ T.lines) :
    Off T.a.L l.1 ∧ (T.read l).head=T.a.t.h ∧
    (T.read l).arg∈T.a.t.S ∧ (T.read l).ent=T.a.t.row (T.read l).arg := by
  obtain ⟨u,rfl⟩ := T.exists_label hl
  rw [read,T.unpacked]
  exact ⟨T.off _,rfl,u.2.1.property,rfl⟩

theorem Tower.identify {l m : T.K × T.K} (hl : l ∈ T.lines) (hm : m ∈ T.lines)
    (hx : l.1=m.1) (hi : (T.read l).arg=(T.read m).arg)
    (ht : (T.read l).tail=(T.read m).tail) : l=m := by
  obtain ⟨u,rfl⟩ := T.exists_label hl
  obtain ⟨v,rfl⟩ := T.exists_label hm
  unfold read at hi ht
  rw [T.unpacked,T.unpacked] at hi ht
  exact congrArg T.line (Prod.ext (Subtype.ext hx) (Prod.ext (Subtype.ext hi) ht))

end Turaudit.PlaneModel
