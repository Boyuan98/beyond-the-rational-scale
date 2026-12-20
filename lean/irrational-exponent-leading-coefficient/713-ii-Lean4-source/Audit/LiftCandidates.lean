module

public import Audit.LiftPick

/-! Combine all root tests for the same argument. The polynomial pool was fixed before passing to the auxiliary field. Its size is independent of the target consistency level. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.LiftSelect
open Finset Local Polynomial
open scoped Classical
variable {Ω : Type*} {Γ : Set (Ω → Prop)} {u v b d : ℕ}
    {R : Type} [Field R] {K : Ω → Type} [∀ ω, Field (K ω)]
    {θ : ∀ ω, R → K ω} {σ : ∀ ω, K ω ≃+* K ω}
variable {E : Type} [Field E] {χ : ∀ ω, E → K ω} {ι : R →+* E}
variable {ψ : ∀ ω, R → K ω} {S : R → Finset E}
variable {p : ℕ} {ps : R → Finset R[X]}

def expense (d u : ℕ) := 1+u+d*PolyName.rootsCost d

theorem candidates (h : PolyName.Across Γ ι θ χ)
    (hc : ∀ x, (ps x).card≤d)
    (hd : ∀ x, ∀ q∈ps x, q.natDegree≤d)
    (hn : ∀ x, ∀ q∈ps x, q≠0)
    (hs : ∀ q : R[X], q.natDegree≤d → (q.map ι).Splits)
    (hr : ∀ x, Witness Γ u (fun ω => PolyName.Root (θ ω) (ψ ω x) (ps x))) :
    Select.Lists (stage Γ (expense d u)) (fun x => PolyName.pool ι (ps x)) (equal ψ χ) := by
  intro x
  have hw := h.pool (hc x) (hd x) (hn x) (fun q hq => hs q (hd x q hq))
  apply ((hr x).both hw).weaken (v:=expense d u) (by unfold expense;omega) |>.map
  intro ω hh
  obtain ⟨z,hz,he⟩ := hh.2 _ hh.1
  exact ⟨⟨z,hz⟩,he⟩

theorem from_pool [Fintype R] [CharP E p] (h : PolyName.Across Γ ι θ χ)
    (g : Fields Γ ψ) (hc : ∀ x, (ps x).card≤d)
    (hd : ∀ x, ∀ q∈ps x, q.natDegree≤d)
    (hn : ∀ x, ∀ q∈ps x, q≠0)
    (hs : ∀ q : R[X], q.natDegree≤d → (q.map ι).Splits)
    (hr : ∀ x, Witness Γ u (fun ω => PolyName.Root (θ ω) (ψ ω x) (ps x)))
    (hp : (d*d)^4<p)
    (hb : Cons Γ (level (d*d) b*expense d u)) :
    ∃ e : R ≃+* R, Cons (Γ ∪ Set.range (chosen θ ψ e)) b := by
  have hu : 1≤expense d u := by unfold expense;omega
  have h' : PolyName.Across (stage Γ (expense d u)) ι θ χ :=
    ⟨h.fields.stage hu,h.large.stage hu,fun x => (h.commutes x).unit hu⟩
  have hl := candidates h hc hd hn hs hr
  obtain ⟨e,he⟩ := pick h' (g.stage hu) (fun x => PolyName.card_pool (hc x) (hd x) ι)
    hl hp (hb.stage (le_refl _))
  exact ⟨e,Cons.undo _ he hu⟩

end Turaudit.LiftSelect
