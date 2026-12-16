module

public import Audit.SeparateCount

/-! A moved element already supplies the needed basis. Its k conjugates are distinct, so evaluation is injective over the fixed field and the cardinalities agree. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.FieldGrid
open Finset Matrix PlaneField Level Separation
open scoped Classical
variable {k n : ℕ} {R K : Type} [Field R] [Field K] {τ : R ≃+* R}

theorem unit {v : Fin k → K} (hv : Function.Injective v) : IsUnit (vandermonde v) :=
  (isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr
    (det_vandermonde_ne_zero_iff.mpr hv))

def expansion (τ : R ≃+* R) (z : R) (c : Fin k → fix τ) :=
  Fibre.eval (fun i => (c i:R)) z

theorem expansion_spec {z : R} (c : Fin k → fix τ) (i : Fin k) :
    (vandermonde (Perturb.conjugate k τ z)).mulVec (fun j => (c j:R)) i =
      (τ^i.val) (expansion τ z c) := by
  change Fibre.eval (fun j => (c j:R)) ((τ^i.val) z)=_
  unfold expansion
  have ht (j : Fin k) : (τ^i.val) (c j:R)=(c j:R) := Perturb.constant (c j).property i
  simp only [Fibre.eval,map_sum,map_mul,map_pow,ht]

theorem basis [Fintype R] (hk : k.Prime) (ho : τ^k=1) {z : R} (hz : τ z≠z) :
    Function.Bijective (expansion (k:=k) τ z) := by
  let : Fintype (fix τ) := Fintype.ofFinite _
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨?_,?_⟩
  · intro c d he
    have h : (fun j => (c j:R))=fun j => (d j:R) := by
      apply mulVec_injective_of_isUnit (unit (Perturb.distinct hk ho hz))
      funext i
      rw [expansion_spec,expansion_spec,he]
    exact funext fun i => Subtype.ext (congrFun h i)
  rw [Fintype.card_fun,Fintype.card_fin,(outer_size hk τ ho ⟨_,hz⟩).2,Nat.card_eq_fintype_card]

end Turaudit.FieldGrid
