module

public import Audit.ProjectiveDescent

/-! One bounded sample gives a real solution in every tested assignment. Send existence to the recovered field first. Then send the uniquely determined inverse back to all assignments using the same named matrix. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Projective
open Finset Matrix Vectors PlaneModel Separation
open scoped Classical
open OrbitRows Project Local
variable {k n m p b h : ℕ} [NeZero k] {R I J : Type} [Field R] {Y : Condition k}
    {x : I → Vec R} {j : J → Vec R} {τ : R ≃+* R}
    {Γ : Set (Scene Y R → Prop)} {f : Param k n → ℤ}

def Actual (f : Param k n → ℤ) (s : Sample k m R) (w : Scene Y R) :=
  ∃ A t, Solution f (imagesOf w.φ s) A t ∧ A 0=matrix w.U.symm

def written (s : Sample k m R) : Entries k m → R :=
  fun z => s z.1 z.2.1 z.2.2

def writtenWith (s : Sample k m R) (V : Vec R ≃ₗ[R] Vec R) : Marked k m → R :=
  Sum.elim (written s) (fun i => matrix V i.1 i.2)

def cost (r u h b : ℕ) := r+h+b*(u+h+1)

theorem comparison (f : Param k n → ℤ) (m h b : ℕ) :
    ∃ l : ℕ, ∀ {R I J : Type} [Field R] [Fintype R] {Y : Condition k}
      {x : I → Vec R} {j : J → Vec R} {τ : R ≃+* R} {Γ : Set (Scene Y R → Prop)}
      (s : Sample k m R),
      base Y x j ⊆ Γ → Cons Γ l → Named Γ τ →
      Witness Γ h (Actual f s) → Unique f (imagesOf (QE.up R) s) → Unified Y x j b := by
  obtain ⟨r,hr⟩ := (existence f m).transport.{1}
  obtain ⟨u,hu⟩ := (inverse f m).transport.{1}
  refine ⟨cost r u h b,?_⟩
  intro R I J _ _ Y x j τ Γ s hs hc ht ha hd
  have hg := field hs
  have hp : Possible f (imagesOf (QE.up R) s) := by
    obtain ⟨w,he,A,t,hA,_⟩ := ((hr hg (written s)).both ha).realize hc (by unfold cost;omega)
    apply he.mpr
    exact ⟨_,_,hA.map (QE.up w.T.K)⟩
  obtain ⟨V,hV⟩ := descend_sample hp hd
  have hv : Witness Γ (u+h) (common Y V) := by
    apply ((hu hg (writtenWith s V)).both ha).map
    rintro w ⟨hw,A,t,hA,h₀⟩
    have hf : Forces f (imagesOf (QE.up w.T.K) (imagesOf w.φ s))
        ((QE.up w.T.K).mapMatrix ((matrix V).map w.φ)) := hw.mp hV
    have he := hf _ _ (hA.map (QE.up w.T.K))
    have hh := scalar_back (QE.up w.T.K) (A:=A 0) (V:=(matrix V).map w.φ) he
    rw [h₀] at hh
    exact match_of_scalar V hh
  have hi : 1≤u+h+1 := by omega
  exact ⟨stage Γ (u+h+1),τ,V,hs.trans (base_stage Γ hi),
    hc.stage (by unfold cost;omega),fun y => (ht y).unit hi,hv.unit (by omega)⟩

end Turaudit.Projective
