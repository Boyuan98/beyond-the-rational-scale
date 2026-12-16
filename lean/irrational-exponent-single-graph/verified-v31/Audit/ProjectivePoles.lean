module

public import Audit.ProjectiveDistinct

/-! A pole in an individual factor costs only q points of the named plane, even though the transforming matrix lies over an extension field. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Projective
open Finset Matrix Vectors PlaneModel Separation
open scoped Classical
open Level OrbitRows
variable {k n d : ℕ} {R K : Type} [Field R] [Field K] {τ : R ≃+* R}
    {g : R →+* K} {P : Finset (R × R)} {A : Maps k K}

def tupleAt (k : ℕ) (τ : R ≃+* R) (g : R →+* K) (p : R × R) :=
  column (OrbitRows.via g (twist (k:=k) τ p))

theorem row_ne {M : Mat K} (h : M.det≠0) : ∃ j, M 2 j≠0 := by
  by_contra! he
  obtain ⟨x,hx⟩ := (mulVec_surjective_iff_isUnit.mpr
    ((isUnit_iff_isUnit_det M).mpr (isUnit_iff_ne_zero.mpr h))) (fun _ => 1)
  have h₂ : (M *ᵥ x) 2=1 := congrFun hx 2
  simp [mulVec,dotProduct,he] at h₂

omit [Field R] in
theorem pole [Fintype R] (M : Mat K) (hm : M.det≠0)
    (f : R → K) (hf : Function.Injective f)
    (h : ∀ p∈P, (M *ᵥ point (f p.1,f p.2)) 2=0) : P.card≤Fintype.card R := by
  have hh (p : R × R) (hp : p∈P) :
      M 2 0*f p.1+M 2 1*f p.2+M 2 2=0 := (entry M _ _).symm.trans (h p hp)
  by_cases h₀ : M 2 0=0
  · by_cases h₁ : M 2 1=0
    · have he : P=∅ := by
        by_contra hn
        obtain ⟨p,hp⟩ := nonempty_iff_ne_empty.mpr hn
        have h₂ := hh p hp
        simp only [h₀,h₁,zero_mul,zero_add] at h₂
        obtain ⟨i,hi⟩ := row_ne hm
        fin_cases i
        · exact hi h₀
        · exact hi h₁
        exact hi h₂
      simp [he]
    apply card_le_card_of_injOn Prod.fst (t:=univ) (fun _ _ => mem_univ _)
    intro p hp q hq he
    refine Prod.ext he (hf (mul_left_cancel₀ h₁ ?_))
    have e := (hh p hp).trans (hh q hq).symm
    simpa only [he,add_left_inj,add_right_inj] using e
  apply card_le_card_of_injOn Prod.snd (t:=univ) (fun _ _ => mem_univ _)
  intro p hp q hq he
  refine Prod.ext (hf (mul_left_cancel₀ h₀ ?_)) he
  have e := (hh p hp).trans (hh q hq).symm
  simpa only [he,add_left_inj] using e

def poles (P : Finset (R × R)) (τ : R ≃+* R) (g : R →+* K) (A : Maps k K) :=
  P.filter (fun p => ¬Open (act A (tupleAt k τ g p)))

theorem poles_card [Fintype R] (P : Finset (R × R)) (τ : R ≃+* R) (g : R →+* K)
    (ha : Regular A) : (poles P τ g A).card ≤ k*Fintype.card R := by
  let T := fun j => P.filter fun p => act A (tupleAt k τ g p) j 2=0
  have hh (j) : (T j).card≤Fintype.card R :=
    pole (A j) (ha j) _ (g.injective.comp (τ^j.val).injective)
      (fun _ hp => (mem_filter.mp hp).2)
  have hs : poles P τ g A ⊆ univ.biUnion T := by
    intro p hp
    obtain ⟨hp,h⟩ := mem_filter.mp hp
    unfold Open at h
    push Not at h
    obtain ⟨j,hj⟩ := h
    exact mem_biUnion.mpr ⟨j,mem_univ _,mem_filter.mpr ⟨hp,hj⟩⟩
  exact (card_le_card hs).trans (card_biUnion_le.trans
    ((sum_le_sum (fun i _ => hh i)).trans (by simp)))

end Turaudit.Projective
