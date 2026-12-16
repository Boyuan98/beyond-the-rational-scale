module

public import Audit.ProjectiveConjugate

/-! Realize all sample points with a common scene transformation, a single level, and the selected action. The sample size and the verification budget precede the recovered field. -/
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

def verify (k m : ℕ) := m*(6+k*(3*k))

omit [NeZero k] in
theorem named_cycle (hs : base Y x j ⊆ Γ) (ht : Named Γ τ)
    (p : R × R) :
    Witness Γ (k*(3*k)) (fun w =>
      (fun i r => w.φ (column (Level.twist τ p) i r)) =
        cycle k (Outer.rot w.T) (Vectors.via w.φ (point p))) := by
  have hv := Witness.each fun i : Fin k => Witness.each fun r : Fin 3 =>
    (Local.iterate (phase hs ht).track (point p r) i.val).weaken (v:=k) i.isLt.le
  rw [Fintype.card_fin,Fintype.card_fin] at hv
  apply hv.map
  intro w hw
  funext i r
  have he : column (Level.twist (k:=k) τ p) i r=(τ^i.val) (point p r) := by
    fin_cases r
    · rfl
    · rfl
    exact (map_one _).symm
  rw [he]
  exact hw i r

omit [NeZero k] in
theorem named_point [Fintype I] (hs : base Y x j ⊆ Γ) {p : R × R} (hp : p∈retained x) :
    Witness Γ 6 (fun w => w.has (point p)) := by
  obtain ⟨i,hi⟩ := from_retained hp
  apply (((field hs).rel hi).both (point_at hs i)).map
  rintro w ⟨hw,z,hz,he⟩
  exact ⟨z,hz,hw.trans he⟩

theorem actual [Fintype I] {Γ : Set (Scene (Level.same (toSystem f) p) R → Prop)}
    (hs : base (Level.same (toSystem f) p) x j ⊆ Γ) (ht : Named Γ τ)
    (v : Fin m → R × R) (hv : ∀ i, v i∈retained x) :
    Witness Γ (verify k m) (Actual f (inputs k τ v)) := by
  have he := Witness.each fun i => (named_point hs (hv i)).both (named_cycle hs ht (v i))
  rw [Fintype.card_fin] at he
  apply he.map
  intro w hw
  obtain ⟨t,hP⟩ := w.ok.2
  refine ⟨copies k (Outer.rot w.T) (matrix w.U.symm),t,
    ⟨copies_regular _ _ (nonsingular _),?_⟩,copies_zero _ _⟩
  intro i
  obtain ⟨⟨z,hz,h⟩,hc⟩ := hw i
  change imagesOf w.φ (inputs k τ v) i=_ at hc
  rw [hc]
  exact cycle_test _ h (hP z hz)

end Turaudit.Projective
