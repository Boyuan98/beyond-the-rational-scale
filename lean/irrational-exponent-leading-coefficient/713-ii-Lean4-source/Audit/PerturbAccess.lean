module

public import Audit.PerturbMoving

/-! Local observations on a line. Each input may use a different small verification batch. Pairwise inequality tests are included before choosing the moving parameter. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Perturb
open Finset Matrix Fibre Slice OrbitRows
open scoped Classical
open Local
variable {Ω : Type*} {Γ Δ : Set (Ω → Prop)} {k n b D u : ℕ} {R : Type} [Field R]
    {K : Ω → Type} [∀ ω, Field (K ω)] {θ : ∀ ω, R → K ω}
    {A : ∀ ω, Gate k n (K ω)} {V : Finset R}

structure Access (Γ : Set (Ω → Prop)) (θ : ∀ ω, R → K ω) (A : ∀ ω, Gate k n (K ω))
    (V : Finset R) (u : ℕ) : Prop where
  fields : Fields Γ θ
  proper : Witness Γ u (fun ω => Proper (A ω).d)
  hit : ∀ x∈V, Witness Γ u (fun ω => (A ω).hit (θ ω x))

theorem Access.extend (h : Access Γ θ A V u) (hs : Γ ⊆ Δ) : Access Δ θ A V u :=
  ⟨fun f => (h.fields f).extend hs,h.proper.extend hs,fun x hx => (h.hit x hx).extend hs⟩

theorem separated (g : Fields Γ θ) (S : Finset R) :
    Witness Γ (S.card*S.card) (fun ω => Function.Injective (fun i : ↥S => θ ω i.val)) := by
  have h (i j : ↥S) : Witness Γ 1 (fun ω => θ ω i.val=θ ω j.val → i=j) := by
    by_cases hh : i.val=j.val
    · exact Witness.free fun _ _ => Subtype.ext hh
    exact (g.ne hh).map fun _ he h => (he h).elim
  have ht := Witness.each fun i => Witness.each (h i)
  rw [Fintype.card_coe,mul_one] at ht
  exact ht.map fun _ hh _ _ => hh _ _

def detectCost (D u : ℕ) := u+(D+1)*u+(D+1)*(D+1)

theorem Access.pin (h : Access Γ θ A V u) (hd : Detects k n D) (hv : D<V.card)
    (hc : Cons Γ (detectCost D u+(D+1)*b)) :
    ∃ ζ : R, Cons (insert (fun ω => (A ω).σ (θ ω ζ)≠θ ω ζ) Γ) b := by
  obtain ⟨S,hS,hs⟩ := exists_subset_card_eq (show D+1≤V.card from hv)
  have hh := Witness.each (fun i : ↥S => h.hit i.val (hS i.property))
  have ht := (h.proper.both hh).both (separated h.fields S)
  let P := fun i : ↥S => fun ω => (A ω).σ (θ ω i.val)≠θ ω i.val
  have hw : Witness Γ (detectCost D u) (fun ω => ∃ i, P i ω) := by
    rw [Fintype.card_coe,hs] at ht
    exact ht.map fun ω e => hd _ _ (A ω) _ (by rw [Fintype.card_coe,hs];omega)
      e.1.1 e.2 e.1.2
  obtain ⟨i,hi⟩ := choose_branch (b:=b) P hw (by rwa [Fintype.card_coe,hs])
  exact ⟨i.val,hi⟩

end Turaudit.Perturb
