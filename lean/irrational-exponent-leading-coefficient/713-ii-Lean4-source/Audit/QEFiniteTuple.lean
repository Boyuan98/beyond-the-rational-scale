module

public import Audit.QECoordinate

/-! Uniform definability of finite fibres for arbitrary tuples, and algebraicity of every coordinate of an actual solution in such a fibre. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.QE
open Finset Polynomial
open scoped Classical
variable {I A K : Type} [Finite I] [Field K] [IsAlgClosed K] {Q : Relation A I}

theorem finite_tuple (Q : Relation A I) (a : A → K) :
    {y | Q K a y}.Finite ↔ ∀ i, {z | output Q i K a z}.Finite := by
  constructor
  · intro h i
    exact h.image (fun y => y i)
  intro h
  exact (Set.Finite.pi' (t:=fun i => {z | output Q i K a z}) h).subset
    (fun y hy i => ⟨y,hy,rfl⟩)

theorem Parametric.finite (h : Parametric Q) :
    Uniform (I:=A) (fun K _ _ a => {x | Q K a x}.Finite) := by
  let : Fintype I := Fintype.ofFinite _
  intro R _ a
  apply (all fun i => (h.coordinate i a).finite).iff
  intro w
  change _ ↔ {x | Q w.K (w.φ ∘ a) x}.Finite
  rw [finite_tuple]
  apply forall_congr'
  intro i
  unfold finiteAt
  rw [show {x : w.K | QE.coordinate Q i a (w.adjoin x)}=
    {z | output Q i w.K (w.φ ∘ a) z} from Set.ext fun _ => over ..]

theorem Parametric.algebraic (h : Parametric Q) {E : Type} [Field E] [Algebra E K]
    (a : A → E) (hf : {x | Q K (algebraMap E K ∘ a) x}.Finite)
    (x : I → K) (hx : Q K (algebraMap E K ∘ a) x) (i : I) :
    IsAlgebraic E (x i) := by
  let w : Env E := ⟨K,algebraMap E K⟩
  obtain ⟨S,hs⟩ := (h.coordinate i a).fibre
  have hfin : finiteAt (QE.coordinate Q i a) w :=
    ((finite_tuple Q _).mp hf i).subset (fun z hz => (over Q i a w z).mp hz)
  obtain ⟨p,_,hp,he⟩ := hs w hfin (x i) ((over Q i a w _).mpr ⟨x,hx,rfl⟩)
  refine ⟨p,fun hz => hp (by rw [hz,Polynomial.map_zero]),?_⟩
  rw [aeval_def,←eval_map]
  exact he

theorem Parametric.in_span (h : Parametric Q) {F : Type} [Field F] [Algebra F K]
    (s : Finset K) (a : A → K) (ha : ∀ j, a j ∈ Freedom.span F s)
    (hf : {x | Q K a x}.Finite) (x : I → K) (hx : Q K a x) :
    ∀ i, x i ∈ Freedom.span F s := fun i =>
  Freedom.closed_mem (s:=(s : Set K)) (h.algebraic
    (fun j => (⟨a j,ha j⟩ : Freedom.span F s)) hf x hx i)

end Turaudit.QE
