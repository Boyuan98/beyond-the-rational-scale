module

public import Exact.SliceGrid

/-! Every named point, including the exceptional directions of the original chart, pulls back to an affine point in the common frame. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Exact
open Finset Matrix Vectors PlaneModel Project Local Projective
open scoped Classical


namespace Pull
variable {k n m p b h : ℕ} {R I J : Type} [Field R] {Y : Condition k}
    {x : I → Vec R} {j : J → Vec R} {τ : R ≃+* R}
    {Γ : Set (Scene Y R → Prop)} {V : Vec R ≃ₗ[R] Vec R}
    {K : Type} [Field K] {φ : R → K} {U : Vec K ≃ₗ[K] Vec K}

theorem translate (hm : Match φ V U) (z : Vec R)
    (he : ∀ i, φ (matrix V i ⬝ᵥ z)=via φ (matrix V i) ⬝ᵥ via φ z) :
    Rel (U (via φ z)) (via φ (V z)) := by
  obtain ⟨c,hc,h⟩ := hm
  refine ⟨c,hc,?_⟩
  funext i
  rw [←matrix_apply U,←matrix_apply V]
  change matrix U i ⬝ᵥ via φ z = c • φ (matrix V i ⬝ᵥ z)
  rw [he,←smul_dotProduct]
  have ha : matrix U i = c • via φ (matrix V i) := by
    funext l
    rw [matrix_basis,h]
    change c • φ (V (Project.basis R l) i)=c • φ (matrix V i l)
    rw [matrix_basis]
  rw [ha]

theorem pulled (hs : base Y x j ⊆ Γ) (hv : Witness Γ 1 (common Y V)) (i : I) :
    Witness Γ 23 (fun w => ∃ a∈w.P, Rel (via w.φ (V.symm (x i))) (point a)) := by
  let z := V.symm (x i)
  have he := Witness.each fun l => (field hs).dot (matrix V l) z
  rw [Fintype.card_fin] at he
  apply ((hv.both (point_at hs i)).both he).map
  rintro w ⟨⟨hm,a,ha,hw⟩,hd⟩
  have hr := translate hm z hd
  rw [show V z=x i from V.apply_symm_apply _] at hr
  refine ⟨a,ha,?_⟩
  obtain ⟨s,ht,he⟩ := hr.trans hw
  exact ⟨s,ht,w.U.injective (by rw [map_smul];exact he)⟩

def coords (V : Vec R ≃ₗ[R] Vec R) (x : Vec R) := affine (V.symm x)

theorem open_point (hs : base Y x j ⊆ Γ) (hv : Witness Γ 1 (common Y V))
    (hc : Cons Γ b) (hb : 24 ≤ b) (i : I) : Rel (point (coords V (x i))) (V.symm (x i)) := by
  apply at_affine
  intro h
  obtain ⟨w,⟨a,_,s,ht,he⟩,hz⟩ := ((pulled hs hv i).both (field hs).zero).realize hc hb
  have hw : w.φ (V.symm (x i) 2)=s*1 := congrFun he 2
  rw [h,hz,mul_one] at hw
  exact ht hw.symm

def viaPair {R K : Type} (φ : R → K) (p : R × R) := (φ p.1,φ p.2)

theorem named (hs : base Y x j ⊆ Γ) (hv : Witness Γ 1 (common Y V))
    (hc : Cons Γ b) (hb : 24 ≤ b) (i : I) :
    Witness Γ 29 (fun w => viaPair w.φ (coords V (x i)) ∈ w.P) := by
  have ha := (field hs).rel (open_point hs hv hc hb i)
  apply ((ha.both (pulled hs hv i)).both (field hs).one).map
  rintro w ⟨⟨h,a,ha,he⟩,ho⟩
  have hw : via w.φ (point (coords V (x i)))=point (viaPair w.φ (coords V (x i))) := by
    funext l
    fin_cases l
    · rfl
    · rfl
    exact ho
  rw [hw] at h
  rwa [point_eq (h.trans he)]

end Pull
end Turaudit.Exact
