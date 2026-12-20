module

public import Audit.ProjectSelect
public import Audit.QEVectors

/-! Selection from bounded formulas with finite output in the algebraic closure. The characteristic cutoff precedes all requested consistency levels. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Project
open Finset Module PlaneModel Vectors Matrix Local
open scoped Classical
variable {A B : Type} {P : QE.Query A B}

def Observes {k : ℕ} {Y : Condition k} {R : Type} [Field R]
    (P : QE.Query A B) (Γ : Set (Scene Y R → Prop)) (m : ℕ) :=
  ∃ (a : R → B → R) (b : ∀ w : Scene Y R, A → w.T.K),
    ∀ y, Witness Γ m (fun w =>
      QE.Realized P (b w) (w.φ ∘ a y) (Outer.rot w.T (w.φ y)))

theorem formula (h : QE.Regular P) :
    ∃ (p : ℕ) (f : ℕ → ℕ → ℕ), ∀ {k : ℕ} {Y : Condition k}
      {R I J : Type} [Field R] [Fintype R] {x : I → Vec R} {j : J → Vec R}
      {Γ : Set (Scene Y R → Prop)} {m b : ℕ},
      High Y p → base Y x j ⊆ Γ → Observes P Γ m → Cons Γ (f m b) →
      ∃ τ : R ≃+* R, Cons (Γ ∪ Set.range (action Y τ)) b := by
  obtain ⟨v,r,n,d,hv,hr,hs⟩ := QE.Regular.vectors.{1} h
  let : NeZero r := ⟨hr.ne'⟩
  refine ⟨LiftSelect.threshold v r n,fun m b => control v r n (m+d) b,?_⟩
  intro k Y R I J _ _ x j Γ m b hc hΓ ho hb
  obtain ⟨a,t,ht⟩ := ho
  apply select (v:=v) (r:=r) (n:=n) (u:=m+d) hv hc hΓ _ hb
  exact hs (field hΓ) a t (fun w y => Outer.rot w.T (w.φ y)) m ht

end Turaudit.Project
