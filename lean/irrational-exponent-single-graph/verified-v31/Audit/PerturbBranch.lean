module

public import Audit.PerturbAccess

/-! A single trial can be chosen before individual input tests. The family of candidate expressions is indexed by the entire grid even if some values coincide. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Perturb
open Finset Matrix Fibre Slice OrbitRows
open scoped Classical
open Local
variable {Ω : Type*} {Γ : Set (Ω → Prop)} {k n b m D u l : ℕ} {R : Type} [Field R]
    {K : Ω → Type} [∀ ω, Field (K ω)] {θ : ∀ ω, R → K ω}
    {A : ∀ ω, Gate k n (K ω)} {V : Finset R}
variable [NeZero k]

def Search (k n b m D : ℕ) [NeZero k] :=
  ∀ (K : Type) [Field K] (A : Gate k n K) (p : Rows b m K) (ζ : K),
    D<ringChar K → Proper A.d → A.σ ζ≠ζ →
      ∃ u : Attempt k b m D, A.fibre (tweak p ζ u)

def batch (k b m D u : ℕ) :=
  u+1+Fintype.card (Attempt k b m D)*(b*(m*itemCost k D))

def accepted (A : ∀ ω, Gate k n (K ω)) (θ : ∀ ω, R → K ω)
    (p : Rows b m R) (ω : Ω) := (A ω).fibre (named (θ ω) p)

theorem Access.try_all (h : Access Γ θ A V u) (hs : Search k n b m D)
    (hp : ∀ ω, D<ringChar (K ω)) (p : Rows b m R) (ζ : R)
    (hz : Witness Γ 1 (fun ω => (A ω).σ (θ ω ζ)≠θ ω ζ)) :
    Witness Γ (batch k b m D u) (fun ω =>
      ∃ v : Attempt k b m D, accepted A θ (tweak p ζ v) ω) := by
  have hn := Witness.each fun v : Attempt k b m D => named_tweak h.fields p ζ v
  apply ((h.proper.both hz).both hn).map
  intro ω e
  obtain ⟨v,hv⟩ := hs _ (A ω) (named (θ ω) p) (θ ω ζ) (hp ω) e.1.1 e.1.2
  exact ⟨v,by rw [accepted,e.2 v];exact hv⟩

def budget (k b m D u l : ℕ) := batch k b m D u+Fintype.card (Attempt k b m D)*l

theorem Access.choose (h : Access Γ θ A V u) (hs : Search k n b m D)
    (hp : ∀ ω, D<ringChar (K ω)) (p : Rows b m R) (ζ : R)
    (hz : Witness Γ 1 (fun ω => (A ω).σ (θ ω ζ)≠θ ω ζ))
    (hc : Cons Γ (budget k b m D u l)) :
    ∃ v : Attempt k b m D, Cons (insert (accepted A θ (tweak p ζ v)) Γ) l :=
  choose_branch (fun v => accepted A θ (tweak p ζ v)) (h.try_all hs hp p ζ hz) hc

end Turaudit.Perturb
