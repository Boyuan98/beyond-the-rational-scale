module

public import Audit.LiftRepresent

/-! A predicate on algebraically closed specializations is determined by finitely many zero tests. The same finite family works in every characteristic, and the two target fields can differ. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.QE
open Finset Polynomial
open scoped Classical
structure Env (R : Type) [CommRing R] where
  K : Type
  [field : Field K]
  [closed : IsAlgClosed K]
  φ : R →+* K

attribute [instance] Env.field Env.closed

variable {R : Type} [CommRing R]

def Agrees (S : Finset R) (x y : Env R) :=
  ∀ r∈S, x.φ r=0 ↔ y.φ r=0

def Visible (P : Env R → Prop) :=
  ∃ S : Finset R, ∀ x y, Agrees S x y → (P x ↔ P y)

variable {P Q : Env R → Prop}

theorem Visible.iff (h : Visible P) (he : ∀ x, P x ↔ Q x) : Visible Q := by
  obtain ⟨S,hs⟩ := h
  exact ⟨S,fun x y hxy => (he x).symm.trans ((hs x y hxy).trans (he y))⟩

theorem atom (r : R) : Visible (fun x : Env R => x.φ r=0) :=
  ⟨{r},fun _ _ h => h r (mem_singleton_self _)⟩

theorem fixed (p : Prop) : Visible (fun _ : Env R => p) :=
  ⟨∅,fun _ _ _ => Iff.rfl⟩

theorem Visible.not (h : Visible P) : Visible (fun x => ¬P x) := by
  obtain ⟨S,hs⟩ := h
  exact ⟨S,fun x y he => not_congr (hs x y he)⟩

theorem Visible.and (h : Visible P) (k : Visible Q) :
    Visible (fun x => P x ∧ Q x) := by
  obtain ⟨S,hs⟩ := h
  obtain ⟨T,ht⟩ := k
  exact ⟨S∪T,fun x y he => and_congr
    (hs x y fun _ hr => he _ (mem_union_left _ hr))
    (ht x y fun _ hr => he _ (mem_union_right _ hr))⟩

theorem Visible.or (h : Visible P) (k : Visible Q) :
    Visible (fun x => P x ∨ Q x) :=
  (h.not.and k.not).not.iff fun _ => by tauto

theorem all {I : Type*} [Fintype I] {A : I → Env R → Prop}
    (h : ∀ i, Visible (A i)) : Visible (fun x => ∀ i, A i x) := by
  choose S hs using h
  exact ⟨univ.biUnion S,fun x y he => forall_congr' fun i =>
    hs i x y fun r hr => he r (mem_biUnion.mpr ⟨i,mem_univ _,hr⟩)⟩

theorem any {I : Type*} [Fintype I] {A : I → Env R → Prop}
    (h : ∀ i, Visible (A i)) : Visible (fun x => ∃ i, A i x) :=
  (all (fun i => (h i).not)).not.iff fun _ => by simp

end Turaudit.QE
