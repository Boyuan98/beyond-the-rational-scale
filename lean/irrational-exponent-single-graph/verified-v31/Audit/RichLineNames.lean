module

public import Audit.RichLineChart

/-! Tests for a single nonzero minor suffice for separation. A named point on a chart is transported by testing only its scalar relation and the defining linear combination. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.RichLine
open Finset Matrix Vectors PlaneModel Project Local
open scoped Classical
variable {R I K : Type} [Field R] [Field K] {a b : Vec R}
    {Ω : Type*} {Γ : Set (Ω → Prop)} {L : Ω → Type} [∀ ω, Field (L ω)] {φ : ∀ ω, R → L ω}

theorem unequal (ha : a≠0) (hb : b≠0) (he : ¬Rel a b) :
    ∃ i j, a i*b j≠a j*b i := by
  by_contra! hh
  apply he
  let j := pivot b
  have hj : b j≠0 := nz_pivot hb
  have ht : a=(a j/b j) • b := by
    funext i
    change a i=a j/b j*b i
    rw [div_mul_eq_mul_div,eq_div_iff hj]
    exact hh i j
  have hz : a j/b j≠0 := fun h => ha (by rw [ht,h,zero_smul])
  exact ⟨_,hz,ht⟩

theorem apart (g : Fields Γ φ) (ha : a≠0) (hb : b≠0) (he : ¬Rel a b) :
    Witness Γ 3 (fun w => ∀ s : L w, via (φ w) a≠s • via (φ w) b) := by
  obtain ⟨i,j,hij⟩ := unequal ha hb he
  apply (((g.ne hij).both (g.mul (a i) (b j))).both (g.mul (a j) (b i))).map
  intro w h s hs
  apply h.1.1
  have hi : φ w (a i)=s*φ w (b i) := congrFun hs i
  have hj : φ w (a j)=s*φ w (b j) := congrFun hs j
  rw [h.1.2,h.2,hi,hj,mul_right_comm]

theorem name (g : Fields Γ φ) {t : R} {z : Vec R} (h : Rel (a+t • b) z) :
    Witness Γ 11 (fun w => Rel (via (φ w) a+φ w t • via (φ w) b) (via (φ w) z)) := by
  have hm := Witness.each fun i => g.add (a i) ((t • b) i)
  rw [Fintype.card_fin] at hm
  apply (((g.rel h).both hm).both (g.smul t b)).map
  intro w hw
  have he : via (φ w) (a+t • b)=via (φ w) a+via (φ w) (t • b) := funext hw.1.2
  rw [←hw.2,←he]
  exact hw.1.1

end Turaudit.RichLine
