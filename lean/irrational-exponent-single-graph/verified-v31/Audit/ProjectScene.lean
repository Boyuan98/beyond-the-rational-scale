module

public import Audit.ProjectBound
public import Audit.SuitableFlag
public import Audit.PlaneCatalogue

/-! Replace the existential class of catalogue models by actual towers and actual affine pairs before extending consistency. A single linear equivalence is used for every tested point and line in each scene. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Project
open Finset Module PlaneModel Vectors Matrix Local
open scoped Classical
variable {k b : ℕ} {R I J : Type} [Field R] {Y : Condition k}
    {x : I → Vec R} {j : J → Vec R}

structure Scene (Y : Condition k) (R : Type) where
  T : Tower k
  P : Finset (T.K × T.K)
  ok : Y T P
  φ : R → T.K
  U : Vec T.K ≃ₗ[T.K] Vec T.K

def Scene.has (w : Scene Y R) (a : Vec R) :=
  ∃ p∈w.P, Rel (via w.φ a) (w.U (point p))

def Scene.line (w : Scene Y R) (a : Vec R) := Carries w.T w.φ w.U a

def check (Y : Condition k) (x : I → Vec R) (j : J → Vec R)
    (a : Suitable.Key I J R) (w : Scene Y R) :=
  match a with
  | .inl i => w.has (x i)
  | .inr (.inl l) => w.line (j l)
  | .inr (.inr f) => f.holds w.φ

def base (Y : Condition k) (x : I → Vec R) (j : J → Vec R) :=
  Set.range (check Y x j)

theorem keys (h : Suitable.Compatible (classOf Y) b x j) (S : Finset (Suitable.Key I J R))
    (hs : S.card≤b) : ∃ w, ∀ a∈S, check Y x j a w := by
  obtain ⟨⟨M,⟨T,P,hy,rfl⟩,u⟩,hu⟩ := h.keys S hs
  refine ⟨⟨T,P,hy,u.φ,u.U⟩,?_⟩
  rintro (i|l|f) he
  · obtain ⟨p,hp⟩ := hu _ he
    exact ⟨p.val,p.property,hp⟩
  · obtain ⟨p,hp⟩ := hu _ he
    exact ⟨p.val,p.property,hp⟩
  exact hu _ he

theorem consistent (h : Suitable.Compatible (classOf Y) b x j) :
    Cons (base Y x j) b := by
  intro S hs hS
  choose f hf using fun i : ↥S => show ∃ a, check Y x j a=i.val from hs i.property
  have ht : (univ.image f).card≤b :=
    card_image_le.trans (by rw [card_univ,Fintype.card_coe];exact hS)
  obtain ⟨w,hw⟩ := keys h _ ht
  refine ⟨w,?_⟩
  intro A hA
  have hv := hw (f ⟨A,hA⟩) (Transport.on_image.mpr ⟨⟨A,hA⟩,mem_univ _,rfl⟩)
  rw [hf] at hv
  exact hv

end Turaudit.Project
