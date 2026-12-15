import KWZ.Select
import Mathlib.Logic.Equiv.Fintype

/-!
# Finite, quantitative partial-table stability
Version of the group-recovery interface of Wang–Zhao, Lemma 4.1.
All errors count ordered inputs on the original finite set.
-/
namespace KWZ.Stability.PartialTable
open Equiv Finset
open scoped Classical
noncomputable section
universe w
variable {X : Type w} [Fintype X]

abbrev Table (X : Type w) := X → X → Option X

def RowInjective (op : Table X) : Prop :=
  ∀ a x y z, op a x = some z → op a y = some z → x = y

def Defined (op : Table X) (p : X × X) : Prop :=
  ∃ u, op p.1 p.2 = some u

def Assoc (op : Table X) (p : (X × X) × X) : Prop :=
  ∃ u v w, op p.1.1 p.1.2 = some u ∧ op p.1.2 p.2 = some v ∧
    op u p.2 = some w ∧ op p.1.1 v = some w

def Extends (op : Table X) (A : X → Perm X) : Prop :=
  ∀ a x y, op a x = some y → A a x = y

def AddLaw {K : Type*} [AddCommGroup K] (op : Table X) (U : X → Prop)
    (φ : X → K) (p : X × X) : Prop :=
  ∃ u, op p.1 p.2 = some u ∧ U p.1 ∧ U p.2 ∧ U u ∧ φ u = φ p.1 + φ p.2

variable {op : Table X} {A : X → Perm X} {t : ℕ}

theorem complete (hi : RowInjective op) : ∃ A, Extends op A := by
  suffices ∀ a : X, ∃ P : Perm X, ∀ x y, op a x = some y → P x = y by
    choose A h using this
    exact ⟨A,h⟩
  intro a
  let d := fun x => ∃ y, op a x = some y
  let r := fun y => ∃ x, op a x = some y
  let f := fun x : {x // d x} => Classical.choose x.property
  have hf (x : {x // d x}) : op a x.val = some (f x) := Classical.choose_spec x.property
  let g := fun x : {x // d x} => (⟨f x,x.val,hf x⟩ : {y // r y})
  have hg : Function.Bijective g := by
    constructor
    · intro x y h
      have he : f x = f y := congrArg Subtype.val h
      exact Subtype.ext (hi a _ _ _ ((hf x).trans (congrArg some he)) (hf y))
    · rintro ⟨y,x,hx⟩
      let x' : {x // d x} := ⟨x,y,hx⟩
      exact ⟨x',Subtype.ext (Option.some.inj ((hf x').symm.trans hx))⟩
  let e := Equiv.ofBijective g hg
  refine ⟨e.extendSubtype,?_⟩
  intro x y h
  have hx : d x := ⟨y,h⟩
  rw [Equiv.extendSubtype_apply_of_mem e x hx]
  exact Option.some.inj ((hf ⟨x,hx⟩).symm.trans h)

lemma symmetry (h : Extends op A) (hs : ∀ a b, op a b = op b a) :
    symmetryErrors A ≤ err (Defined op) := by
  apply err_mono
  rintro ⟨a,b⟩ ⟨z,hz⟩
  exact (h a b z hz).trans (h b a z ((hs b a).trans hz)).symm

lemma associativity (h : Extends op A) : assocErrors A ≤ err (Assoc op) := by
  rw [assocErrors,err_prod]
  apply sum_le_sum
  intro z _
  apply err_mono
  rintro x ⟨u,v,w,hu,hv,hw,hw'⟩
  change A z.1 (A z.2 x) = A (A z.1 z.2) x
  rw [h _ _ _ hu,h _ _ _ hv,h _ _ _ hw,h _ _ _ hw']

theorem partial_recovery (hi : RowInjective op) (hs : ∀ a b, op a b = op b a)
    (hn : 192*t < Fintype.card X) (hd : err (Defined op) ≤ t^2) (ha : err (Assoc op) ≤ t^3) :
    ∃ (K : Type w) (_ : AddCommGroup K) (_ : Finite K)
      (U : X → Prop) (φ : X → K), err U ≤ 3*t ∧ Set.InjOn φ {x | U x} ∧
      Fintype.card X ≤ Nat.card K + 3*t ∧
      Nat.card K * Fintype.card X ≤ Fintype.card X * Fintype.card X + Nat.card K * (6*t) ∧
      err (AddLaw op U φ) ≤ 12*t*Fintype.card X + t^2 := by
  obtain ⟨A,h⟩ := complete hi
  obtain ⟨U,r⟩ := select_rows hn ((symmetry h hs).trans hd) ((associativity h).trans ha)
  refine ⟨r.K,inferInstance,inferInstance,U,r.embed,r.many,r.injective_on,r.lower,?_,?_⟩
  · rw [show 6*t = 2*(3*t) by omega]
    exact r.upper
  · have hv : err r.valid ≤ 12*t*Fintype.card X := by
      rw [show 12*t = 4*(3*t) by omega]
      exact r.additive
    apply le_trans (err_mono ?_) ((err_and r.valid (Defined op)).trans (Nat.add_le_add hv hd))
    rintro p ⟨hp,u,hu⟩
    refine ⟨u,hu,?_⟩
    rw [← h _ _ _ hu]
    exact hp

end
end KWZ.Stability.PartialTable
