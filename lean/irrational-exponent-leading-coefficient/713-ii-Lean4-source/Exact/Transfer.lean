module

public import Exact.Physical

/-! Cross products reflect collinearity through any field embedding. Surjectivity and equality of the two ambient field sizes are unnecessary. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Exact
open Finset Matrix Vectors
open scoped Classical


namespace Transfer
variable {I J F R S : Type} [Field F] [Field R] [Field S]
    {x : I → Vec F} {v : I → Vec R} {w : I → Vec S}

theorem lift_dot (f : F →+* R) (x y : Vec F) :
    via f x ⬝ᵥ via f y = 0 ↔ x ⬝ᵥ y=0 := by
  rw [← map_eq_zero_iff f f.injective (x:=x ⬝ᵥ y)]
  simp [dotProduct,via]

theorem lift_cross (f : F →+* R) (x y : Vec F) :
    via f (x ⨯₃ y)=via f x ⨯₃ via f y := by
  funext i
  fin_cases i <;> simp [via,crossProduct]

theorem lift_nz (f : F →+* R) {x : Vec F} (hx : x≠0) : via f x≠0 := by
  intro h
  exact hx (funext fun i => (map_eq_zero_iff f f.injective).mp (congrFun h i))

theorem pull {U : Vec R ≃ₗ[R] Vec R} {φ : F →+* R}
    (hu : ∀ i, Rel (via φ (x i)) (U (v i))) (i : I) (l : Vec F) :
    Project.adjoint U (via φ l) ⬝ᵥ v i=0 ↔ l ⬝ᵥ x i=0 := by
  rw [Project.adjoint_dot,←(Rel.refl _).dot (hu i),lift_dot]

theorem push {U : Vec S ≃ₗ[S] Vec S} {φ : F →+* S}
    (hu : ∀ i, Rel (via φ (x i)) (U (w i))) (hx : Faithful x)
    {l : Vec S} (hl : l≠0) (A : Finset I) (ha : 1<A.card) (he : ∀ i∈A, l ⬝ᵥ w i=0) :
    ∃ u : Vec F, u≠0 ∧ ∀ i∈A, u ⬝ᵥ x i=0 := by
  obtain ⟨i,hi,j,hj,hne⟩ := one_lt_card.mp ha
  let u := x i ⨯₃ x j
  let z := Project.adjoint U.symm l
  have hz := (map_ne_zero_iff _ (Project.adjoint U.symm).injective).mpr hl
  have h (i : I) (hi : i∈A) : via φ (x i) ⬝ᵥ z=0 := by
    rw [(hu i).dot (.refl _),dotProduct_comm,Project.adjoint_dot,U.symm_apply_apply]
    exact he i hi
  have hn := cross_ne (hx.1 i) (hx.1 j) (hne ∘ hx.2 i j)
  have ht : Rel (via φ u) z := by
    have hh := lift_nz φ hn
    rw [lift_cross] at hh
    unfold u; rw [lift_cross]
    exact Vectors.join hh hz (h i hi) (h j hj)
  refine ⟨u,hn,?_⟩
  intro a ha'
  rw [←lift_dot φ,(ht.dot (.refl _)),dotProduct_comm]
  exact h a ha'

theorem overlap [Fintype I] {B C : ℕ} (hb : 1≤B) (hv : Sparse v B) (hw : Pencils w C)
    (hx : Faithful x) {φ : F →+* R} {ψ : F →+* S}
    {U : Vec R ≃ₗ[R] Vec R} {V : Vec S ≃ₗ[S] Vec S}
    (hu : ∀ i, Rel (via φ (x i)) (U (v i))) (ht : ∀ i, Rel (via ψ (x i)) (V (w i))) :
    Fintype.card I≤C*B := by
  obtain ⟨L,hL,hn,he⟩ := hw
  let A := fun l : Vec S => univ.filter fun i => l ⬝ᵥ w i=0
  have ha : univ ⊆ L.biUnion A := by
    intro i _
    obtain ⟨l,hl,h⟩ := he i
    exact mem_biUnion.mpr ⟨l,hl,mem_filter.mpr ⟨mem_univ _,h⟩⟩
  have h (l : Vec S) (hl : l∈L) : (A l).card≤B := by
    by_cases hd : 1<(A l).card
    swap
    · omega
    obtain ⟨u,hu',hg⟩ := push ht hx (hn l hl) (A l) hd (fun _ h => (mem_filter.mp h).2)
    exact hv _ ((map_ne_zero_iff _ (Project.adjoint U).injective).mpr (lift_nz φ hu')) _
      (fun i hi => (pull hu i u).mpr (hg i hi))
  rw [←card_univ]
  exact (card_le_card ha).trans (card_biUnion_le.trans ((sum_le_sum h).trans
    (by rw [sum_const,smul_eq_mul];exact Nat.mul_le_mul_right _ hL)))

end Transfer
end Turaudit.Exact
