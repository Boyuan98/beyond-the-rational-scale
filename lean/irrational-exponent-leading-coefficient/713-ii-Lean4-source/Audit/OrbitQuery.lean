module

public import Audit.PerturbReady
public import Audit.ProjectFormula

/-! One fixed finite-output query. Only the two lists of rich inputs are allowed to vary with the element being read. Every line and polynomial parameter is shared. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.OrbitRead
open Finset Fibre Slice OrbitRows Perturb Local
open scoped Classical
variable {k n b m c : ℕ} [NeZero k] {R K : Type} [CommRing R] [Field K]

abbrev Input (c : ℕ) := Fin c × Bool
abbrev Common (k n b m c : ℕ) := (Setup k n ⊕ Coef k b m) ⊕ Fin c
abbrev Vars (k c : ℕ) := Input c × Fin k
abbrev Data (k n b m c : ℕ) (R : Type) := Common k n b m c → R

def part (v : Common k n b m c → R) := v ∘ Sum.inl
def coef (v : Common k n b m c → R) := part v ∘ Sum.inr
def params (v : Common k n b m c → R) := part v ∘ Sum.inl
def factors (v : Common k n b m c → R) := v ∘ Sum.inr

def combine (w : Fin c → R) (x : Input c → R) := ∑ i, w i*(x (i,false)-x (i,true))

def value (v : Data k n b m c R) (x : Vars k c → R) :=
  combine (factors v) (fun i => x (i,1))

def member (v : Data k n b m c K) (a : Input c → K) (x : Vars k c → K) :=
  ∀ i : Input c, works (params v) (coef v) (fun j => x (i,j)) ∧ x (i,0)=a i

def query (k n b m c : ℕ) [NeZero k] : QE.Query (Common k n b m c) (Input c) :=
  fun _ _ _ v a z => ∃ x, member v a x ∧ value v x=z

theorem value_map {S : Type} [CommRing S] (g : R →+* S) (v : Data k n b m c R)
    (x : Vars k c → R) : g (value v x)=value (g ∘ v) (g ∘ x) := by
  simp [value,combine,factors]

theorem regular (k n b m c : ℕ) [NeZero k] : QE.Regular (query k n b m c) := by
  intro R _ v a z
  let P : QE.Family R (Vars k c) := fun _ _ _ g x =>
    member (g ∘ v) (g ∘ a) x ∧ value (g ∘ v) x=g z
  have hp : QE.Definable P := by
    intro S _ g x
    let u := params (g ∘ v)
    have hh := QE.all fun i : Input c =>
      (fits_visible (u ∘ Sum.inl) (u ∘ Sum.inr ∘ Sum.inl) (u ∘ Sum.inr ∘ Sum.inr)
        (coef (g ∘ v)) (fun j => x (i,j))).and (QE.atom (x (i,0)-g (a i)))
    apply (hh.and (QE.atom (value (g ∘ v) x-g z))).iff
    intro w
    simp only [P,member,works,map_sub,sub_eq_zero,value_map]
    exact Iff.rfl
  exact hp.some

end Turaudit.OrbitRead
