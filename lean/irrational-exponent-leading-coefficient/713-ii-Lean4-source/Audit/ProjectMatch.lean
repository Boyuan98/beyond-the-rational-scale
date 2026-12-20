module

public import Audit.ProjectFrame
public import Audit.LocalVectors

/-! Point and covector conventions are checked algebraically. Three dot products and one projectivity comparison transport a named row to the affine model. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Project
open Finset Module PlaneModel Vectors Matrix Local
open scoped Classical
variable {R K : Type} [Field R] [Field K]

theorem Match.transport {φ : R → K} {V : Vec R ≃ₗ[R] Vec R} {U : Vec K ≃ₗ[K] Vec K}
    (hm : Match φ V U) (x : Vec R)
    (he : ∀ i, φ (x ⬝ᵥ V (basis R i))=via φ x ⬝ᵥ via φ (V (basis R i))) :
    Rel (adjoint U (via φ x)) (via φ (adjoint V x)) := by
  obtain ⟨c,hc,h⟩ := hm
  refine ⟨c,hc,?_⟩
  funext i
  change adjoint U (via φ x) i=c • φ (adjoint V x i)
  rw [component,component,h i,dotProduct_smul,he i]

def Carries {k : ℕ} (T : Tower k) (φ : R → T.K) (U : Vec T.K ≃ₗ[T.K] Vec T.K)
    (x : Vec R) :=
  ∃ l∈T.lines, Rel (via φ x) (covector U (toForm T.K (row l)))

def AffineAt {k : ℕ} (T : Tower k) (φ : R → T.K) (x : Vec R) :=
  ∃ l∈T.lines, Rel (via φ x) (row l)

variable {k : ℕ} {Ω : Type*} {Γ : Set (Ω → Prop)}
    {T : Ω → Tower k} {ψ : ∀ ω, R → (T ω).K}
    {U : ∀ ω, Vec (T ω).K ≃ₗ[(T ω).K] Vec (T ω).K}
    {V : Vec R ≃ₗ[R] Vec R}

theorem carry (g : Fields Γ (K:=fun ω => (T ω).K) ψ)
    (h : Witness Γ 1 (fun ω => Match (ψ ω) V (U ω)))
    {x : Vec R} (hx : Witness Γ 1 (fun ω => Carries (T ω) (ψ ω) (U ω) x)) :
    Witness Γ 23 (fun ω => AffineAt (T ω) (ψ ω) (adjoint V x)) := by
  have hd := Witness.each (fun i => g.dot x (V (basis R i)))
  rw [Fintype.card_fin] at hd
  apply ((h.both hx).both hd).map
  rintro ω ⟨⟨hm,l,hl,s,hs,he⟩,hw⟩
  refine ⟨l,hl,(hm.transport x hw).symm.trans ⟨s,hs,?_⟩⟩
  rw [he,map_smul,undo]

end Turaudit.Project
