module

public import Audit.CatalogForms

/-! Models have their own finite fields and spaces. A test uses only the displayed local incidence constraints. Extra projective incidences do not obstruct a test. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Catalog
open SimpleGraph Finset PG Module Selector
open scoped Classical
variable {A X E P L : Type} {n m : ℕ}

structure Model where
  K : Type
  V : Type
  Pt : Type
  Ln : Type
  [field : Field K]
  [finite : Fintype K]
  [add : AddCommGroup V]
  [mod : Module K V]
  [fd : FiniteDimensional K V]
  r : Reps K V Pt Ln
  dim : finrank K V=3

attribute [instance] Model.field Model.finite Model.add Model.mod Model.fd

def Model.dual (M : Model) : Model where
  K := M.K
  V := Dual M.K M.V
  Pt := M.Ln
  Ln := M.Pt
  r := M.r.dual
  dim := Subspace.dual_finrank_eq.trans M.dim

def Model.orient (M : Model) (b : Bool) : Model := if b then M.dual else M

inductive Dot (X E P : Type) where
  | v | o | anchor
  | name (x : X)
  | leaf (e : E) (b : Bool)
  | root (p : P)
  deriving Fintype

inductive Bar (E L : Type) where
  | frame (a : Wire.Frame)
  | leaf (e : E) (b : Bool)
  | root (l : L)
  deriving Fintype

def fromFrame : Dot X E P → Wire.Frame → Prop
  | .v, f => f=.A ∨ f=.B ∨ f=.C
  | .o, f => f=.B ∨ f=.D
  | .anchor, f => f=.A
  | .name _, f => f=.B
  | .leaf _ b, f => f=if b then .C else .A
  | .root _, _ => False

def endpoints (u : Script A X E P L) (e : E) (b : Bool) : Wire.Triple (Dot X E P) :=
  if b then (.anchor,.name (u.tree.second e),.leaf e true)
  else (.leaf e false,.name (u.tree.first e),.leaf e true)

def needs (u : Script A X E P L) : Dot X E P → Bar E L → Prop
  | x,.frame d => fromFrame x d
  | .root p,.leaf e false => u.tree.root e=some p
  | x,.leaf e b => Wire.member x (endpoints u e b)
  | .root p,.root l => u.tree.parent p=some l
  | _,_ => False

def equation {K : Type} [Field K] (b : Bool) (v : Fin 4 → K) : Prop :=
  if b then v 1/v 0=v 3/v 2 else v 1-v 0=v 3-v 2

structure Diagram (M : Model) (u : Script A X E P L) where
  pt : Dot X E P → M.Pt
  ln : Bar E L → M.Ln
  chart : Axes M.K M.V
  pi : Function.Injective pt
  li : Function.Injective ln
  inc : ∀ x l, needs u x l → onLine M.r (pt x) (ln l)
  v : chart.v=M.r.pt (pt .v)
  d : chart.d=M.r.ln (ln (.frame .D))
  a : ∀ x, chart.a x=0 ↔ M.r.ln (ln (.frame .A)) x=0
  b : ∀ x, chart.b x=0 ↔ M.r.ln (ln (.frame .B)) x=0
  c : ∀ x, M.r.ln (ln (.frame .C)) x=chart.a x+chart.b x
  check : ∀ j, equation (u.kind j)
    (fun d => PG.right chart (M.r.pt (pt (.name (u.arg j d)))))

def Pass (C : Set Model) (u : Script A X E P L) :=
  ∃ M∈C, Nonempty (Diagram M u) ∨ Nonempty (Diagram M.dual u)

end Turaudit.Catalog
