module

public import Audit.QEFiniteTuple

/-! An infinite definable set in a field of unbounded transcendence degree has a point with a coordinate outside any given finite parameter closure. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.QE
open Finset Polynomial
open scoped Classical
open Freedom
variable {R I A : Type} [CommRing R]

theorem outside_pair (S : Finset R[X]) (w : Env R) {x y : w.K}
    (hx : x∉exception S w) (hy : y∉exception S w) :
    Agrees S (w.adjoin x) (w.adjoin y) := by
  intro p hp
  rw [Env.adjoin_eq,Env.adjoin_eq]
  by_cases he : p.map w.φ=0
  · rw [he,eval_zero,eval_zero];exact Iff.rfl
  exact iff_of_false (fun e => hx ((in_exception S w _).mpr ⟨p,hp,he,e⟩))
    (fun e => hy ((in_exception S w _).mpr ⟨p,hp,he,e⟩))

theorem cofinite {P : Env R[X] → Prop} (h : Visible P) (w : Env R)
    (hi : ¬finiteAt P w) : ∃ S : Finset w.K, ∀ y∉S, P (w.adjoin y) := by
  obtain ⟨s,hs⟩ := h
  unfold finiteAt at hi
  obtain ⟨x,hx,he⟩ := Set.Infinite.exists_notMem_finset hi (exception s w)
  exact ⟨_,fun y hy => (hs _ _ (outside_pair s w he hy)).mp hx⟩

theorem Parametric.fresh {Q : Relation A I} [Finite I] (h : Parametric Q)
    {F K : Type} [Field F] [Field K] [Algebra F K] [IsAlgClosed K]
    (hr : Room F K) (a : A → K) (hi : {x | Q K a x}.Infinite) (s : Finset K) :
    ∃ x, Q K a x ∧ ∃ i, x i ∉ span F s := by
  change ¬{x | Q K a x}.Finite at hi
  rw [finite_tuple] at hi
  obtain ⟨i,hi⟩ := not_forall.mp hi
  let w : Env K := ⟨K,RingHom.id K⟩
  have ht : ¬finiteAt (QE.coordinate Q i a) w :=
    fun h => hi (Set.Finite.subset h (fun _ hz => (over _ _ _ w _).mpr hz))
  obtain ⟨T,hT⟩ := cofinite (h.coordinate i a) w ht
  let U : Finset K := T
  obtain ⟨z,hz⟩ := outside hr (s∪U)
  have hn : z∉U := fun hh => hz (mem F (mem_union_right _ hh))
  obtain ⟨x,hx,rfl⟩ := (over Q i a w z).mp (hT z hn)
  exact ⟨x,hx,i,fun he => hz (mono F subset_union_left he)⟩

end Turaudit.QE
