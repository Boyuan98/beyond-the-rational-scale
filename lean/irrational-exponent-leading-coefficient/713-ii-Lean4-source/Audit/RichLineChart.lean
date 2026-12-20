module

public import Audit.OrbitSelection

/-! Choose two actual named points on the marked line as its projective frame. Only the second of these points is lost in the chart. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.RichLine
open Finset Matrix Vectors PlaneModel Project Local
open scoped Classical
variable {k : ℕ} {R I J : Type} [Field R] {x : I → Vec R} {j : J → Vec R}
    {a b z l : Vec R}

theorem affine_chart (ha : a≠0) (hb : b≠0) (hz : z≠0) (hl : l≠0)
    (hu : ¬Rel a b) (hv : ¬Rel z b)
    (hia : l ⬝ᵥ a=0) (hib : l ⬝ᵥ b=0) (hiz : l ⬝ᵥ z=0) :
    ∃ t : R, Rel (a+t • b) z := by
  rw [dotProduct_comm] at hia hib hiz
  obtain ⟨s,hs,he⟩ := Vectors.join (cross_ne ha hb hu) hl hia hib
  obtain ⟨r,hr,hf⟩ := Vectors.join (cross_ne hz hb hv) hl hiz hib
  let u := r/s
  have h₀ : u≠0 := div_ne_zero hr hs
  have hc : (z-u • a) ⨯₃ b=0 := by
    rw [map_sub,LinearMap.sub_apply, map_smul, LinearMap.smul_apply,he,hf,smul_smul,show u=r/s from rfl,
      div_mul_cancel₀ _ hs,sub_self]
  have hm : ∃ v : R, z-u • a=v • b := by
    by_cases e : z-u • a=0
    · exact ⟨0,by rw [e,zero_smul]⟩
    obtain ⟨v,_,hv⟩ := cross_rel e hb hc
    exact ⟨v,hv⟩
  obtain ⟨v,hv⟩ := hm
  refine ⟨u⁻¹*v,Rel.symm ⟨u,h₀,?_⟩⟩
  rw [smul_add,smul_smul,mul_inv_cancel_left₀ h₀,add_comm]
  exact sub_eq_iff_eq_add.mp hv

end Turaudit.RichLine
