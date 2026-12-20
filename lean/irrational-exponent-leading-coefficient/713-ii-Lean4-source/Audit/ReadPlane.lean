module

public import Audit.WireChart

/-! Any realization in a projective plane yields all assertions of one
test. Their common field values use the original variable vertices.
The only positivity assumption is that the list is nonempty. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Wire
open PG Selector Module
open scoped Classical
variable {n : ℕ} {A X E P L K V : Type*}
  [Field K] [AddCommGroup V] [Module K V]
  {D : Specs n A X} {t : Forest X E P L}
  {R : Lift K V D t} {S : Axes K V}

theorem Aligned.nza (s : Aligned R S) {x : Index n A X E} (ne : x ≠ .v)
    (h : mainFrame D x=.B) : S.a (R.p x) ≠ 0 :=
  fun e => R.off ne (by simp) R.vB R.vA (R.primary h) ((s.a _).mp e)

theorem Aligned.third (s : Aligned R S) (o : Obs n A X E) :
    S.a (R.p (triple D t o).2.2) ≠ 0 := by
  obtain ⟨ha,_,hc⟩ := triple_frame D t o
  have ne : (triple D t o).1 ≠ (triple D t o).2.2 := by
    intro h
    rw [h,hc] at ha
    split at ha <;> contradiction
  intro e
  exact R.unique (i:=.inr (.inl o)) (j:=.inl .A) ne (by simp) (R.observed o (.inl rfl))
    (R.observed o (.inr (.inr rfl))) (R.primary ha) ((s.a _).mp e)

theorem Aligned.abs_nonzero (s : Aligned R S) (p : Base n A X) :
    read R S (.right p) ≠ 0 := by
  change S.d (R.p (.right p))/S.a (R.p (.right p)) ≠ 0
  rw [s.d]
  exact div_ne_zero (R.right_ne (by simp) (R.primary rfl)) (s.nza (by simp) rfl)

theorem Aligned.ratio_nonzero (s : Aligned R S) (w : Word n A X) (hw : kind D w=true)
    (j : Fin 4) : read R S (.colour w j) ≠ 0 := by
  have hd : mainFrame D (Index.colour (E:=E) w j) = .D := by simp [mainFrame,hw]
  have e : R.f .B (R.p (.colour w j)) ≠ 0 :=
    fun h => R.right_ne (by simp) h (R.primary hd)
  have hu : ∃ u, word u = w := by
    rcases w with ⟨a,i⟩|p
    · exact ⟨.inl (a,i,false),rfl⟩
    · exact ⟨.inr p,rfl⟩
  obtain ⟨u,hu⟩ := hu
  have a : S.a (R.p (.colour w j)) ≠ 0 := by
    rw [← hu]
    exact s.third (.step u 0 j)
  rw [read,hd]
  exact div_ne_zero (neg_ne_zero.mpr (fun h => e ((s.b _).mp h))) a

variable [FiniteDimensional K V]

theorem Aligned.injective (s : Aligned R S) :
    Function.Injective (fun p => read R S (.right p)) := by
  intro p q h
  have bp : S.b (R.p (.right p))=0 := (s.b _).mpr (R.primary rfl)
  have bq : S.b (R.p (.right q))=0 := (s.b _).mpr (R.primary rfl)
  have he := right_unique S R.dim bp bq (s.nza (by simp) rfl) (s.nza (by simp) rfl) h
  have e : (Sum.inl (Index.right p) : Point n A X E P) = Sum.inl (Index.right q) :=
    R.r.pt_inj _ _ _ he
  exact Index.right.inj (Sum.inl.inj e)

theorem Aligned.equation (s : Aligned R S) (o : Obs n A X E) :
    read R S (triple D t o).2.1 =
      act (mode D o) (read R S (triple D t o).2.2) (read R S (triple D t o).1) := by
  obtain ⟨ha,hb,hc⟩ := triple_frame D t o
  obtain ⟨na,nb,_,_⟩ := Lift.frames (D:=D) (t:=t) o
  have lv : R.l o S.v ≠ 0 := by
    rw [s.v]
    exact R.unique (i:=.inl .B) (j:=.inr (.inl o)) nb (by simp) (R.primary hb) R.vB
      (R.observed o (.inr (.inl rfl)))
  have bx : S.b (R.p (triple D t o).1) ≠ 0 :=
    fun h => R.off na (by simp) R.vA R.vB (R.primary ha) ((s.b _).mp h)
  have h := observer S R.dim (R.l o)
    ((s.a _).mpr (R.primary ha)) bx ((s.b _).mpr (R.primary hb)) (s.nza nb hb)
    lv (R.observed o (.inl rfl)) (R.observed o (.inr (.inl rfl)))
    _ (R.observed o (.inr (.inr rfl)))
  simp only [read,ha,hb,hc,act]
  split
  · next hm =>
    rw [ite_eq_left hm] at hc
    exact multiplication S (s.third o) (by rw [s.d]; exact R.primary hc) h
  · next hm =>
    rw [ite_eq_right hm] at hc
    exact addition S (s.third o) (by rw [← s.c]; exact R.primary hc) h

theorem Aligned.reading (s : Aligned R S) : Reading D t (read R S) :=
  ⟨s.equation,s.abs_nonzero,s.injective,s.ratio_nonzero⟩

def Lift.realizes (R : Lift K V D t) (i : Fin n) :=
  ∃ S : Axes K V, Aligned R S ∧ ∀ a, D.test a=i →
    let x := fun j => PG.right S (R.p (.right (.inl (.var (D.arg a j)))))
    if D.kind a then x 1 / x 0 = x 3 / x 2 else x 1 - x 0 = x 3 - x 2

theorem Lift.some_test (R : Lift K V D t) (hn : 0<n) :
    ∃ i : Fin n, R.realizes i := by
  obtain ⟨S,s⟩ := R.chart
  obtain ⟨i,hi⟩ := s.reading.sound hn
  exact ⟨i,S,s,fun a ha => hi a ha⟩

end Turaudit.Wire
