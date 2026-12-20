module

public import Audit.R0Shape
public import Audit.Orientation

/-! Gluing a labelled three-terminal incidence structure along many
triples of old points, with new interior points and new lines in each
copy. Repeated use of pairs of old points is allowed. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Glue
open SimpleGraph
open scoped Classical
variable {P L U V E : Type*}

structure Block (U V : Type*) where
  inc : U → V → Prop
  tag : Fin 3 → U
  distinct : Function.Injective tag
  linear : Inc.Linear inc
  one : ∀ {i j l}, inc (tag i) l → inc (tag j) l → i=j
  conn : (Inc.graph inc).Connected
  hex : Inc.HasHex inc

abbrev Inside (B : Block U V) := {u : U // ¬ ∃ i, B.tag i=u}
abbrev Point (P E : Type*) (B : Block U V) := P ⊕ E × Inside B
abbrev Line (L E V : Type*) := L ⊕ E × V

variable (B : Block U V) (J : P → L → Prop) (a : E → Fin 3 → P)

def put (e : E) (u : U) : Point P E B :=
  if h : ∃ i, B.tag i=u then .inl (a e h.choose) else .inr (e,⟨u,h⟩)

def inc : Point P E B → Line L E V → Prop
  | x, .inr (e,j) => ∃ u, put B a e u = x ∧ B.inc u j
  | .inl x, .inl j => J x j
  | .inr _, .inl _ => False

theorem put_tag (e : E) (i : Fin 3) : put B a e (B.tag i) = .inl (a e i) := by
  have h : ∃ j, B.tag j=B.tag i := ⟨i,rfl⟩
  rw [put,dite_eq_left h,B.distinct h.choose_spec]

theorem put_inside (e : E) (x : Inside B) : put B a e x.val = .inr (e,x) := by
  rw [put,dite_eq_right x.property]

theorem put_inj (ha : ∀ e, Function.Injective (a e)) (e : E) :
    Function.Injective (put B a e) := by
  intro u v h
  unfold put at h
  split at h <;> split at h
  · next hu hv =>
    exact hu.choose_spec.symm.trans ((congrArg B.tag (ha e (Sum.inl.inj h))).trans hv.choose_spec)
  · cases h
  · cases h
  · exact congrArg Subtype.val (congrArg Prod.snd (Sum.inr.inj h))

theorem inl_origin {e : E} {x : P} {u : U} (h : put B a e u = .inl x) :
    ∃ i, B.tag i=u ∧ a e i=x := by
  unfold put at h
  split at h
  · next he => exact ⟨he.choose,he.choose_spec,Sum.inl.inj h⟩
  cases h

theorem origin {e : E} {x : E × Inside B} {j : V}
    (h : inc B J a (.inr x) (.inr (e,j))) : x.1=e := by
  obtain ⟨u,he,_⟩ := h
  unfold put at he
  split at he
  · cases he
  exact congrArg Prod.fst (Sum.inr.inj he).symm

theorem only_base {e : E} {j : V} {x y : P}
    (hx : inc B J a (.inl x) (.inr (e,j))) (hy : inc B J a (.inl y) (.inr (e,j))) :
    x=y := by
  obtain ⟨u,h₁,h₂⟩ := hx
  obtain ⟨v,h₃,h₄⟩ := hy
  obtain ⟨i,rfl,rfl⟩ := inl_origin B a h₁
  obtain ⟨k,rfl,rfl⟩ := inl_origin B a h₃
  exact congrArg (a e) (B.one h₂ h₄)

theorem shared_base {e f : E} {i j : V} {x : Point P E B} (hne : e ≠ f)
    (hx : inc B J a x (.inr (e,i))) (hy : inc B J a x (.inr (f,j))) :
    ∃ p, x=.inl p := by
  cases x
  · exact ⟨_,rfl⟩
  exact False.elim (hne ((origin B J a hx).symm.trans (origin B J a hy)))

theorem in_patch (ha : ∀ e, Function.Injective (a e)) (e : E)
    {x : Point P E B} {i j : V}
    (h₁ : inc B J a x (.inr (e,i))) (h₂ : inc B J a x (.inr (e,j))) :
    ∃ u, put B a e u=x ∧ B.inc u i ∧ B.inc u j := by
  obtain ⟨u,hu,hi⟩ := h₁
  obtain ⟨v,hv,hj⟩ := h₂
  obtain rfl := put_inj B a ha e (hu.trans hv.symm)
  exact ⟨u,hu,hi,hj⟩

theorem linear (hJ : Inc.Linear J) (ha : ∀ e, Function.Injective (a e)) :
    Inc.Linear (inc B J a) := by
  apply Inc.linear_dual (I:=fun j x => inc B J a x j)
  rintro (i|⟨e,i⟩) (j|⟨f,j⟩) x y ne h₁ h₂ h₃ h₄
  · cases x <;> cases y
    · exact congrArg Sum.inl (Inc.linear_dual hJ (fun h => ne (congrArg Sum.inl h)) h₁ h₂ h₃ h₄)
    · exact False.elim h₃
    all_goals exact False.elim h₁
  · cases x <;> cases y
    · exact congrArg Sum.inl (only_base B J a h₂ h₄)
    · exact False.elim h₃
    all_goals exact False.elim h₁
  · cases x <;> cases y
    · exact congrArg Sum.inl (only_base B J a h₁ h₃)
    · exact False.elim h₄
    all_goals exact False.elim h₂
  by_cases h : e=f
  · subst f
    obtain ⟨u,rfl,hi,hj⟩ := in_patch B J a ha e h₁ h₂
    obtain ⟨v,rfl,hi',hj'⟩ := in_patch B J a ha e h₃ h₄
    have nij : i ≠ j := fun h => ne (h ▸ rfl)
    exact congrArg _ (Inc.linear_dual B.linear nij hi hj hi' hj')
  obtain ⟨u,rfl⟩ := shared_base B J a h h₁ h₂
  obtain ⟨v,rfl⟩ := shared_base B J a h h₃ h₄
  exact congrArg Sum.inl (only_base B J a h₁ h₃)

def line (e : E) (j : V) : Line L E V := .inr (e,j)

theorem line_inj (e : E) : Function.Injective (line (L:=L) (V:=V) e) :=
  fun _ _ h => congrArg Prod.snd (Sum.inr.inj h)

theorem hit (e : E) (u : U) (j : V) (h : B.inc u j) :
    inc B J a (put B a e u) (line e j) := ⟨u,rfl,h⟩

def copy (ha : ∀ e, Function.Injective (a e)) (e : E) :
    (Inc.graph B.inc).Copy (Inc.graph (inc B J a)) :=
  Inc.incidenceCopy (put B a e) (line e) (put_inj B a ha e) (line_inj e) (hit B J a e)

theorem hex (ha : ∀ e, Function.Injective (a e)) (e : E) : Inc.HasHex (inc B J a) :=
  B.hex.image _ _ (put_inj B a ha e) (line_inj e) (hit B J a e)

end Turaudit.Glue
