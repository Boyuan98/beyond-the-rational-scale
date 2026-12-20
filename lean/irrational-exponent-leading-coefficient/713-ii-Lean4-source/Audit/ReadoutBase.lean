module

public import Audit.LocalFields
public import Audit.Recovery
public import Audit.Visible
public import Audit.Reading

/-! Data for the arithmetic test of §3. All tests are expressed in the large field with its automorphism. The fixed field will enter only in proving consequences of these tests. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Readout
open Finset Local Module
open scoped Classical
variable {L : Type} [Field L] {k b n : ℕ} {σ : L ≃+* L} {g z x y u v : L}

structure Header (L : Type) where
  g : L
  z : L
  a : L
  w : L
  target : L

structure Entry (L : Type) where
  next : L
  u : L
  v : L
  tag : Fin 3 → L

def Header.map {F : Type} (φ : L → F) (h : Header L) : Header F :=
  ⟨φ h.g,φ h.z,φ h.a,φ h.w,φ h.target⟩

def Entry.map {F : Type} (φ : L → F) (r : Entry L) : Entry F :=
  ⟨φ r.next,φ r.u,φ r.v,φ ∘ r.tag⟩

structure Table (L : Type) [Field L] where
  h : Header L
  S : Finset L
  row : L → Entry L
  σ : L ≃+* L

def Eigen (σ : L ≃+* L) (g : L) :=
  σ g=g ∧ ∃ z : L, z≠0 ∧ σ z=g*z

def Proj (σ : L ≃+* L) (g x v : L) :=
  σ v=g*v ∧ ∃ y, x-v=σ y-g*y

def Index (σ : L ≃+* L) (h : Header L) (g t : L) :=
  ∃ a w, Proj σ g h.a a ∧ Proj σ g h.w w ∧ a≠0 ∧ w=a*t

def bound (k : ℕ) := 10*(C k)^2+10

def digit (f : L → L) (g x y : L) (j : ℕ) :=
  f x+(f g⁻¹+1)*f y+(j:L)*(f g⁻¹+1)^2

def pellEq (k : ℕ) (r t : L) :=
  (C k:L)^2*r^2=2*t^2+(C k:L)^2

structure OrderLaw (k : ℕ) (t : Table L) (f : L → L) : Prop where
  regular : ¬ ∃ y, t.σ y-y=1
  gfix : t.σ t.h.g=t.h.g
  gne : t.h.g≠1
  zne : t.h.z≠0
  eigen : t.σ t.h.z=t.h.g*t.h.z
  target : Eigen t.σ t.h.target
  tne : t.h.target≠1
  active : ∀ y, Eigen t.σ y → ¬Proj t.σ y t.h.a 0
  value : ∀ y i, Eigen t.σ y → Index t.σ t.h y i → i=f y
  start : f 1=0
  step : ∀ y, Eigen t.σ y → y≠t.h.g⁻¹ → f (t.h.g*y)=f y+1
  encode : ∀ x y x' y' (i j : Fin (bound k)), Eigen t.σ x → Eigen t.σ y →
    Eigen t.σ x' → Eigen t.σ y' → digit f t.h.g x y i=digit f t.h.g x' y' j →
      x=x' ∧ y=y' ∧ i=j
  pell : pellEq k (f t.h.target) (f t.h.g⁻¹+1)

structure RowLaw (t : Table L) (f : L → L) : Prop where
  next : ∀ x∈t.S, (t.row x).next=t.σ x
  outside : ∀ x∈t.S, t.σ x≠x
  labels : ∀ x∈t.S, ∀ y∈t.S, (t.row x).tag=(t.row y).tag → x=y
  separate : ∀ x∈t.S, ∀ y∈t.S, ∀ i, (t.row x).tag i≠(t.row y).tag i →
    ¬Proj t.σ 1 (((t.row y).tag i-(t.row x).tag i)^2) 0
  traces : ∀ x∈t.S, ∀ b, t.σ b=b → ∀ i j l, Proj t.σ 1 (b-x)⁻¹ i →
    Proj t.σ 1 ((t.row x).v/(b-t.h.z)) j →
    Proj t.σ 1 ((t.row x).u/(b-t.h.z)) l → i*(1+j)=l
  missing : ∀ x∈t.S, ∀ y, Eigen t.σ y → y≠t.h.target →
    f y+f (t.h.target/y)=f t.h.target → Proj t.σ y x 0

structure Lab (k : ℕ) where
  L : Type
  [field : Field L]
  [finite : Fintype L]
  t : Table L
  f : L → L
  order : OrderLaw k t f
  rows : RowLaw t f

attribute [instance] Lab.field Lab.finite

end Turaudit.Readout
