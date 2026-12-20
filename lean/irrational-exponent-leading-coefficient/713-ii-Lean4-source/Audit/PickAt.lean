module

public import Audit.PickMenu
public import Audit.PickInject

/-! Three independent choices at one active incidence give a constant proportion of safe steps after exclusions. No minimum number of C choices per selected row is assumed. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Pick
open Finset SimpleGraph Cubic Rect Steps High Pairing
open scoped Classical
variable {W : Type*} [Fintype W] {D : Board W W} {G : SimpleGraph W} {A : Finset (W × W)}
    {Γ : Finset (Square W)} {L : W → W → Finset (W × W)}
    {B g q K n : ℕ} {v i : W} {hn : R0.Legal n}

def form (v i : W) {S : Finset (W × W)} (p : Tri ↥S) : Step W :=
  ⟨⟨v,x S p.2.2,y S p.1,y S p.2.1⟩,i,y S p.2.2,x S p.1,x S p.2.1⟩

omit [Fintype W] in
theorem form_inj (v i : W) (S : Finset (W × W)) :
    Function.Injective (form v i (S:=S)) := by
  rintro ⟨⟨⟨a,x⟩,_⟩,⟨⟨b,y⟩,_⟩,⟨⟨c,z⟩,_⟩⟩ ⟨⟨⟨a',x'⟩,_⟩,⟨⟨b',y'⟩,_⟩,⟨⟨c',z'⟩,_⟩⟩ he
  simp only [form,Pick.x,Pick.y,Step.mk.injEq,Colour.Tuple.mk.injEq,true_and] at he
  obtain ⟨⟨rfl,rfl,rfl⟩,rfl,rfl,rfl⟩ := he
  rfl

omit [Fintype W] in
theorem form_ok (p : Tri ↥(L v i)) : Action L (form v i p) := by
  rintro (_|(_|_))
  · exact p.2.2.property
  · exact p.1.property
  · exact p.2.1.property

def batch (hn : R0.Legal n) (G : SimpleGraph W) (K : ℕ)
    (L : W → W → Finset (W × W)) (a : W × W) :=
  ((Glue.bad3 (Glue.small hn) G K (x (L a.1 a.2))).filter
    (clean (x (L a.1 a.2)) (y (L a.1 a.2)) (block hn G K))).image (form a.1 a.2)

omit [Fintype W] in
theorem made {a : W × W} {u : Step W} (h : u ∈ batch hn G K L a) :
    Action L u ∧ Safe hn G K u ∧ (u.q.v,u.i)=a := by
  obtain ⟨p,hp,rfl⟩ := mem_image.mp h
  obtain ⟨hv,hd,hb,ht⟩ := mem_filter.mp hp
  exact ⟨form_ok _,⟨hd,hb,(mem_filter.mp hv).2,ht⟩,rfl⟩

structure Budget (D : Board W W) (b g q : ℕ) : Prop where
  few : 2*D.u ≤ q
  atoms : 8*b*(D.d+D.p) < q
  loss : 96*fee (D.d+D.p) g (4*b) ≤ q

variable {P Z : Type*} [Fintype P] [Fintype Z] {I : P → Z → Prop}

theorem batch_count (e : Glue.Edge I) (hf : (Glue.final (Glue.triple (Glue.small hn)) I).Free G)
    (h : Menus D Γ L B g A q) (hg : Inside G (tableOf D))
    (hb : Budget D (Glue.avoidSize (Glue.small hn) I) g q) (hi : (v,i) ∈ A) :
    q^3 ≤ 32*(batch hn G (4*Glue.avoidSize (Glue.small hn) I) L (v,i)).card := by
  let b := Glue.avoidSize (Glue.small hn) I
  let S := L v i
  have hq : q ≤ Fintype.card ↥S := (h.many _ _ hi).trans_eq (Fintype.card_coe _).symm
  have hd := distribution h hi hg hb.few
  have hv := Glue.neighbour_rule e hd hf (hb.atoms.trans_le hq)
  have hk (p : Tri W) : (block hn G (4*b) p).card ≤ 4*b := Rect.stops_small _
  rw [batch,card_image_of_injective _ (form_inj _ _ _)]
  exact (Nat.pow_le_pow_left hq _).trans
    (good hd (fraction h hi) hk (hb.loss.trans hq) _ hv)

end Turaudit.Pick
