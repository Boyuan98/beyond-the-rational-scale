module

public import Audit.Chart
public import Audit.WireInjective
public import Audit.ReadWire

/-! What is forced by any ordinary realization of H in a projective
plane (possibly after duality). Non-edges of H are not hypotheses. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Wire
open PG Selector Module
open scoped Classical

variable {n : ℕ} {A X E P L K V : Type*}
  [Field K] [AddCommGroup V] [Module K V]
  {D : Specs n A X} {t : Forest X E P L}

structure Lift (K V : Type*) [Field K] [AddCommGroup V] [Module K V]
    (D : Specs n A X) (t : Forest X E P L) where
  r : Reps K V (Point n A X E P) (Line n A X E L)
  dim : finrank K V = 3
  hit : ∀ x j, incidence D t x j → onLine r x j

variable (R : Lift K V D t)

def Lift.p (x : Index n A X E) := R.r.pt (.inl x)
def Lift.f (a : Frame) := R.r.ln (.inl a)
def Lift.l (o : Obs n A X E) := R.r.ln (.inr (.inl o))

theorem Lift.unique {x y : Index n A X E} (ne : x ≠ y) {i j : Line n A X E L}
    (hji : i ≠ j) (ix : R.r.ln i (R.p x) = 0)
    (iy : R.r.ln i (R.p y) = 0) (jx : R.r.ln j (R.p x) =0) :
    R.r.ln j (R.p y) ≠ 0 :=
  fun jy => hji (linear R.r R.dim (show Sum.inl x ≠ Sum.inl y from
    fun h => ne (Sum.inl.inj h)) ix iy jx jy)

theorem Lift.has_frame {x : Index n A X E} {a : Frame} (h : takes D x a) :
    R.f a (R.p x)=0 := R.hit _ _ h

theorem Lift.primary {x : Index n A X E} {a : Frame} (h : mainFrame D x = a) :
    R.f a (R.p x)=0 := R.has_frame (.inl h)

theorem Lift.observed (o : Obs n A X E) {x : Index n A X E} (h : member x (triple D t o)) :
    R.l o (R.p x)=0 := R.hit _ _ h

theorem Lift.vA : R.f .A (R.p .v)=0 := R.primary rfl
theorem Lift.vB : R.f .B (R.p .v)=0 := R.has_frame (.inr (.inl ⟨rfl,.inl rfl⟩))
theorem Lift.vC : R.f .C (R.p .v)=0 := R.has_frame (.inr (.inl ⟨rfl,.inr rfl⟩))
theorem Lift.oB : R.f .B (R.p .o)=0 := R.primary rfl
theorem Lift.oD : R.f .D (R.p .o)=0 := R.has_frame (.inr (.inr ⟨rfl,rfl⟩))

theorem Lift.vD : R.f .D (R.p .v) ≠ 0 :=
  R.unique (x:=.o) (i:=.inl .B) (j:=.inl .D) (by simp) (by simp) R.oB R.vB R.oD

theorem Lift.off {x : Index n A X E} {a b : Frame} (ne : x ≠ .v)
    (na : a ≠ b) (va : R.f a (R.p .v)=0) (vb : R.f b (R.p .v)=0)
    (ha : R.f a (R.p x)=0) : R.f b (R.p x) ≠ 0 :=
  R.unique (x:=.v) (i:=.inl a) (j:=.inl b) (Ne.symm ne)
    (fun e => na (Sum.inl.inj e)) va ha vb

theorem Lift.right_ne {x : Index n A X E} (h : x ≠ .o)
    (hx : R.f .B (R.p x)=0) : R.f .D (R.p x) ≠ 0 :=
  R.unique (x:=.o) (i:=.inl .B) (j:=.inl .D) (Ne.symm h) (by simp) R.oB hx R.oD

structure Aligned (S : Axes K V) : Prop where
  v : S.v = R.p .v
  d : S.d = R.f .D
  a : ∀ x, S.a x = 0 ↔ R.f .A x = 0
  b : ∀ x, S.b x = 0 ↔ R.f .B x = 0
  c : ∀ x, R.f .C x = S.a x + S.b x

variable [FiniteDimensional K V]

theorem Lift.chart : ∃ S : Axes K V, Aligned R S := by
  have ha : R.f .A (R.p .o) ≠ 0 :=
    R.off (by simp) (by simp) R.vB R.vA R.oB
  have hw : R.f .A (R.p .anchor)=0 := R.primary rfl
  have hb : R.f .B (R.p .anchor) ≠ 0 :=
    R.off (by simp) (by simp) R.vA R.vB hw
  let T : Axes K V := ⟨R.f .A,R.f .B,R.f .D,R.p .v,R.p .o,R.p .anchor,R.vA,
    R.vB,R.vD,ha,R.oB,R.oD,hw,hb⟩
  have hc : R.f .C (R.p .o) ≠ 0 := R.off (by simp) (by simp) R.vB R.vC R.oB
  have hc' : R.f .C (R.p .anchor) ≠ 0 := R.off (by simp) (by simp) R.vA R.vC hw
  obtain ⟨S,hv,hd,a,b,c⟩ := normalize T R.dim (R.f .C) R.vC hc hc'
  exact ⟨S,hv,hd,a,b,c⟩

def read (S : Axes K V) (x : Index n A X E) : K :=
  match mainFrame D x with
  | .A => PG.left S (R.p x)
  | .B | .C => PG.right S (R.p x)
  | .D => PG.ratio S (R.p x)

omit [FiniteDimensional K V] in
theorem Lift.frames (o : Obs n A X E) :
    let z := triple D t o
    z.1 ≠ .v ∧ z.2.1 ≠ .v ∧ z.2.2 ≠ .v ∧ z.2.2 ≠ .o := by
  have h := triple_frame D t o
  have nv : (triple D t o).2.1 ≠ .v := by
    intro e
    simpa [e,mainFrame] using h.2.1
  have nc : (triple D t o).2.2 ≠ .v := by
    intro e
    have eq := h.2.2
    rw [e] at eq
    split at eq <;> cases eq
  have no : (triple D t o).2.2 ≠ .o := by
    intro e
    have eq := h.2.2
    rw [e] at eq
    split at eq <;> cases eq
  refine ⟨?_,nv,nc,no⟩
  rcases o with ⟨e,b⟩|p|⟨u,i,b⟩|⟨u,i,j⟩
  · cases b <;> simp [triple]
  · simp [triple]
  · simp only [triple]
    unfold left
    split <;> unfold state <;> split <;> first | solve | simp | split <;> simp
  · simp [triple]

end Turaudit.Wire
