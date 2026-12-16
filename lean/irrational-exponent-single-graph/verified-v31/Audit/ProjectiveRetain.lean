module

public import Audit.ProjectivePoles

/-! The affine representatives of the named points are distinct. Normality is used only to count the line at infinity. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Projective
open Finset Matrix Vectors PlaneModel Separation
open scoped Classical
open Level OrbitRows
variable {k n d : ℕ} {R K : Type} [Field R] [Field K] {τ : R ≃+* R}
    {g : R →+* K} {P : Finset (R × R)} {A : Maps k K}
variable {I : Type} [Fintype I] {x : I → Vec R}

def affine (x : Vec R) := (x 0/x 2,x 1/x 2)

def retained (x : I → Vec R) :=
  (univ.filter (fun i => x i 2≠0)).image (fun i => affine (x i))

theorem at_affine {z : Vec R} (h : z 2≠0) : Rel (point (affine z)) z := by
  refine ⟨(z 2)⁻¹,inv_ne_zero h,?_⟩
  funext i
  fin_cases i <;> simp [point,affine,div_eq_inv_mul,h]

theorem from_retained {p : R × R} (hp : p∈retained x) :
    ∃ i, Rel (point p) (x i) := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
  exact ⟨_,at_affine (mem_filter.mp hi).2⟩

def direction (z : Vec R) := if z 0=1 then some (z 1) else none

theorem recover {z : Vec R} (hn : Vectors.Normal z) (hz : z 2=0) :
    z=(direction z).elim ![0,1,0] (fun u => ![1,u,0]) := by
  unfold direction
  rcases hn with h|⟨h,h'⟩
  · funext i
    fin_cases i <;> simp [h,hz]
  have h₁ := h'.resolve_right fun e => zero_ne_one (hz.symm.trans e.2)
  funext i
  fin_cases i <;> simp [h,h₁,hz]

theorem retained_card [Fintype R] (hx : Faithful x) (hn : ∀ i, Vectors.Normal (x i)) :
    Fintype.card I≤Fintype.card R+1+(retained x).card := by
  let U := univ.filter fun i => x i 2=0
  let V := univ.filter fun i => x i 2≠0
  have hu : U.card ≤ Fintype.card (Option R) := by
    apply card_le_card_of_injOn (direction ∘ x) (t:=univ) (fun _ _ => mem_univ _)
    intro i hi j hj he
    have hh : x i=x j := (recover (hn i) (mem_filter.mp hi).2).trans
      ((congrArg (fun d : Option R => d.elim ![0,1,0] (fun u => ![1,u,0])) he).trans
      (recover (hn j) (mem_filter.mp hj).2).symm)
    exact hx.2 _ _ (hh ▸ Rel.refl (x i))
  have hv : (retained x).card=V.card := by
    apply card_image_iff.mpr
    intro i hi j hj he
    apply hx.2
    have h := at_affine (z:=x i) (mem_filter.mp hi).2
    change affine (x i)=affine (x j) at he
    rw [he] at h
    exact h.symm.trans (at_affine (mem_filter.mp hj).2)
  have he : U.card+V.card=Fintype.card I :=
    (card_filter_add_card_filter_not (s:=univ) (fun i => x i 2=0)).trans card_univ
  rw [Fintype.card_option] at hu
  omega

end Turaudit.Projective
