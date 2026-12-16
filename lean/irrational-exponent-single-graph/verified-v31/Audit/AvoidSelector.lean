module

public import Audit.ReadPlane
public import Audit.WireShape
public import Audit.Orientation

/-! Model-side implication for a family marked by ownership. The original
test omits its dummy assertion and variable. Its witness uses injections
only on the frame, the variables of the test, its leaves and its roots.
The host may include extra incidences. No unique extension of
the witness to the other tests is imposed. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Wire
open PG Selector Module
open scoped Classical
variable {n : ℕ} {A X E P L K V Q M : Type*}
  [Field K] [AddCommGroup V] [Module K V]
  {D : Specs n A X} {t : Forest X E P L}

structure Family (D : Specs n A X) (t : Forest X E P L) where
  var : X → Fin n
  leaf : E → Fin n
  point : P → Fin n
  line : L → Fin n
  dummy : Fin n → X
  extra : Fin n → A
  var_test : ∀ a j, var (D.arg a j)=D.test a
  new_var : ∀ i, var (dummy i) = i
  extra_test : ∀ i, D.test (extra i)=i
  extra_kind : ∀ i, D.kind (extra i)=false
  extra_arg : ∀ i j, D.arg (extra i) j=dummy i
  old_arg : ∀ a j, a ≠ extra (D.test a) → D.arg a j ≠ dummy (D.test a)
  leaf_vars : ∀ e, var (t.first e) = leaf e ∧ var (t.second e) = leaf e ∧
    t.first e ≠ dummy (leaf e) ∧ t.second e ≠ dummy (leaf e)
  leaf_unique : Function.Injective (fun z : E × Bool => if z.2 then t.second z.1 else t.first z.1)
  leaf_owner : ∀ e p, t.root e = some p → leaf e = point p
  point_owner : ∀ p l, t.parent p = some l → point p = line l
  rooted : Rooted t

variable (B : Family D t)

def keepPt (i : Fin n) : Set (Point n A X E P) := {z | match z with
  | .inl .v | .inl .o | .inl .anchor => True
  | .inl (.right (.inl (.var x))) => B.var x = i ∧ x ≠ B.dummy i
  | .inl (.leaf e _) => B.leaf e = i
  | .inr p => B.point p = i
  | _ => False}

def keepLn (i : Fin n) : Set (Line n A X E L) := {z | match z with
  | .inl _ => True
  | .inr (.inl (.leaf e _)) => B.leaf e = i
  | .inr (.inr l) => B.line l = i
  | _ => False}

theorem old_variable (a : A) (i : Fin n) (ha : D.test a=i) (hne : a ≠ B.extra i)
    (j : Fin 4) :
    Sum.inl (Index.right (.inl (.var (D.arg a j)))) ∈ keepPt B i := by
  subst i
  exact ⟨B.var_test _ _,B.old_arg _ _ hne⟩

/-- Feasibility in a specified orientation of one model, with no
occurrences, equations, observations or injections imposed outside
the original test. The maps off those subsets are immaterial. -/
def Feasible (J : Q → M → Prop) (r : Reps K V Q M) (i : Fin n) :=
  ∃ (p : Point n A X E P → Q) (l : Line n A X E L → M) (S : Axes K V),
    Set.InjOn p (keepPt B i) ∧ Set.InjOn l (keepLn B i) ∧
    (∀ x ∈ keepPt B i, ∀ j ∈ keepLn B i, incidence D t x j → J (p x) (l j)) ∧
    S.v=r.pt (p (.inl .v)) ∧ S.d=r.ln (l (.inl .D)) ∧
    (∀ x, S.a x = 0 ↔ r.ln (l (.inl .A)) x = 0) ∧
    (∀ x, S.b x = 0 ↔ r.ln (l (.inl .B)) x = 0) ∧
    (∀ x, r.ln (l (.inl .C)) x = S.a x + S.b x) ∧
    ∀ a, D.test a=i → a ≠ B.extra i →
      let x := fun j => PG.right S (r.pt (p (.inl (.right (.inl (.var (D.arg a j)))))))
      (∀ j, x j ≠ 0) ∧
        if D.kind a then x 1 / x 0 = x 3 / x 2 else x 1 - x 0 = x 3 - x 2

variable [FiniteDimensional K V]
  {J : Q → M → Prop} (r : Reps K V Q M)

theorem extract (hn : 0<n) (dim : finrank K V=3) (hon : ∀ x j, J x j → onLine r x j)
    (emb : Inc.Embeds (incidence D t) J) :
    ∃ i, Feasible B J r i := by
  obtain ⟨p,l,hp,hl,h⟩ := emb
  let R : Lift K V D t := ⟨r.restrict p l hp hl,dim,fun x j e => hon _ _ (h x j e)⟩
  obtain ⟨i,S,hs,ha⟩ := R.some_test hn
  exact ⟨i,p,l,S,hp.injOn,hl.injOn,fun x _ j _ => h x j,hs.v,hs.d,hs.a,hs.b,hs.c,
    fun a he _ => ⟨fun j => hs.abs_nonzero (.inl (.var (D.arg a j))),ha a he⟩⟩

theorem free (hn : 0<n) (dim : finrank K V=3) (hon : ∀ x j, J x j → onLine r x j)
    (bad : ∀ i, ¬ Feasible B J r i)
    (badDual : ∀ i, ¬ Feasible B (fun j x => J x j) r.dual i) :
    (H D t).Free (Inc.graph J) := by
  rintro ⟨g⟩
  rcases Inc.split (connected D t B.rooted) g with h|h
  · obtain ⟨i,hf⟩ := extract B r hn dim hon h
    exact bad i hf
  · have d : finrank K (Dual K V)=3 := Subspace.dual_finrank_eq.trans dim
    have ho : ∀ j x, J x j → onLine r.dual j x := fun _ _ e => hon _ _ e
    obtain ⟨i,hf⟩ := extract B r.dual hn d ho h
    exact badDual i hf

end Turaudit.Wire
