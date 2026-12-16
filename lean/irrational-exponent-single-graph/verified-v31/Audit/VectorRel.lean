module

public import Audit.Chart
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.LinearAlgebra.Matrix.DotProduct

/-! Homogeneous representatives over any field. All arguments about orthogonality are algebraic, even in characteristic two. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Vectors
open Finset PG Module Matrix
open scoped Classical
abbrev Vec (K : Type) := Fin 3 → K

variable {K : Type} [Field K] {a b c d : Vec K}

def Rel (a b : Vec K) := ∃ s : K, s≠0 ∧ a=s • b

theorem Rel.refl (a : Vec K) : Rel a a := ⟨1,one_ne_zero,(one_smul K a).symm⟩

theorem Rel.symm (h : Rel a b) : Rel b a := by
  obtain ⟨s,hs,rfl⟩ := h
  exact ⟨s⁻¹,inv_ne_zero hs,(inv_smul_smul₀ hs b).symm⟩

theorem Rel.trans (h : Rel a b) (k : Rel b c) : Rel a c := by
  obtain ⟨s,hs,rfl⟩ := h
  obtain ⟨t,ht,rfl⟩ := k
  exact ⟨s*t,mul_ne_zero hs ht,smul_smul s t c⟩

theorem Rel.to_ne (h : Rel a b) (hb : b≠0) : a≠0 := by
  obtain ⟨s,hs,rfl⟩ := h
  exact smul_ne_zero hs hb

theorem Rel.cross_zero (h : Rel a b) : a ⨯₃ b=0 := by
  obtain ⟨s,hs,rfl⟩ := h
  simp [cross_self]

theorem cross_rel (ha : a≠0) (hb : b≠0) (h : a ⨯₃ b=0) : Rel a b := by
  obtain ⟨v,hv⟩ := not_forall.mp (mt (dotProduct_eq_zero b) hb)
  have hi : (a ⬝ᵥ v) • b=(b ⬝ᵥ v) • a := by
    apply sub_eq_zero.mp
    rw [←cross_cross_eq_smul_sub_smul,h]
    simp
  have hh : a ⬝ᵥ v ≠ 0 := by
    intro e
    rw [e,zero_smul] at hi
    exact smul_ne_zero hv ha hi.symm
  refine ⟨(b ⬝ᵥ v)⁻¹ * (a ⬝ᵥ v),mul_ne_zero (inv_ne_zero hv) hh,?_⟩
  rw [←smul_smul,hi,inv_smul_smul₀ hv]

theorem cross_ne (ha : a≠0) (hb : b≠0) (h : ¬Rel a b) : a ⨯₃ b≠0 :=
  mt (cross_rel ha hb) h

theorem join (hab : a ⨯₃ b≠0) (hc : c≠0) (ha : a ⬝ᵥ c=0) (hb : b ⬝ᵥ c=0) :
    Rel (a ⨯₃ b) c := by
  apply cross_rel hab hc
  rw [cross_cross_eq_smul_sub_smul,ha,hb]
  simp

theorem Rel.dot (h : Rel a b) (k : Rel c d) : a ⬝ᵥ c = 0 ↔ b ⬝ᵥ d = 0 := by
  obtain ⟨s,hs,rfl⟩ := h
  obtain ⟨t,ht,rfl⟩ := k
  simp [smul_dotProduct,dotProduct_smul,hs,ht]

theorem Rel.cross (h : Rel a b) (k : Rel c d) : Rel (a ⨯₃ c) (b ⨯₃ d) := by
  obtain ⟨s,hs,rfl⟩ := h
  obtain ⟨t,ht,rfl⟩ := k
  exact ⟨s*t,mul_ne_zero hs ht,by simp [smul_smul,mul_comm]⟩

end Turaudit.Vectors
