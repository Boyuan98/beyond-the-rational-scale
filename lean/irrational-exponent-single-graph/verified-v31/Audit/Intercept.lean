module

public import Audit.SplitField
public import Audit.Projection

/-! The exact degree of an off-base-field slope and trace coordinates
on intercepts in §§4.3 and 6.5. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.PlaneField
open Module IntermediateField
open scoped Classical
variable {F K : Type*} [Field F] [Field K] [Algebra F K]
  [FiniteDimensional F K] [Algebra.IsSeparable F K]

omit [Algebra.IsSeparable F K] in
theorem power (hk : (finrank F K).Prime) {x : K}
    (hx : ∀ a : F, algebraMap F K a ≠ x) :
    ∃ pb : PowerBasis F K, pb.gen=x := by
  have h := (isSimpleOrder_of_finrank_prime F K hk).eq_bot_or_eq_top (F⟮x⟯)
  have he : F⟮x⟯ = ⊤ := by
    apply h.resolve_left
    intro hf
    have hm := mem_adjoin_simple_self F x
    rw [hf,mem_bot] at hm
    obtain ⟨a,ha⟩ := hm
    exact hx a ha
  let b := adjoin.powerBasis (IsIntegral.of_finite F x)
  exact ⟨b.map ((IntermediateField.equivOfEq he).trans IntermediateField.topEquiv),rfl⟩

omit [Algebra.IsSeparable F K] in
theorem slope_degree (hk : (finrank F K).Prime) {x : K}
    (hx : ∀ a : F, algebraMap F K a ≠ x) :
    (minpoly F x).natDegree = finrank F K := by
  obtain ⟨b,rfl⟩ := power hk hx
  exact b.natDegree_minpoly.trans b.finrank.symm

variable (F) in
def coords (x b : K) (i : Fin (finrank F K)) := Algebra.trace F K (b*x^i.val)

theorem injective (hk : (finrank F K).Prime) {x : K}
    (hx : ∀ a : F, algebraMap F K a ≠ x) :
    Function.Injective (coords F x) := by
  obtain ⟨pb,rfl⟩ := power hk hx
  intro b c hbc
  have he : Algebra.traceForm F K b = Algebra.traceForm F K c := by
    apply pb.basis.ext
    intro i
    rw [pb.basis_eq_pow]
    exact congrFun hbc ⟨i.val,pb.finrank.symm ▸ i.isLt⟩
  by_contra hne
  obtain ⟨z,hz⟩ := Algebra.trace_surjective F K 1
  have h := congrArg (fun f : K →ₗ[F] F => f (z/(b-c))) he
  simp only [Algebra.traceForm_apply] at h
  have h0 := sub_eq_zero.mpr h
  rw [← map_sub,← sub_mul,mul_div_cancel₀ _ (sub_ne_zero.mpr hne),hz] at h0
  exact one_ne_zero h0

theorem intercept_bijective [Fintype F] [Fintype K]
    (hk : (finrank F K).Prime) {x : K}
    (hx : ∀ a : F, algebraMap F K a ≠ x) :
    Function.Bijective (coords F x) := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨injective hk hx,?_⟩
  rw [Fintype.card_fun,Fintype.card_fin,Module.card_eq_pow_finrank (K:=F) (V:=K)]

end Turaudit.PlaneField
