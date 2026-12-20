module

public import Audit.RichLineNames

/-! Conjugate all three homogeneous coordinates in each factor. Properness and avoidance of the pole are deduced in the actual assignment. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.RichLine
open Finset Matrix Vectors PlaneModel Project Local
open scoped Classical
open Perturb OrbitRows
variable {k n : ℕ} {K : Type} [Field K] {a b : Vec K} {p : K × K} {x : K}

def frame (k : ℕ) (σ : K ≃+* K) (a b : Vec K) : Slice.Frame k K :=
  fun v => (σ^v.1.val) (if v.2.1 then b v.2.2 else a v.2.2)

theorem proper (k : ℕ) (σ : K ≃+* K) (ha : a 2≠0) (hn : ∀ s : K, b≠s • a) :
    Slice.Proper (frame k σ a b) := by
  intro j
  by_contra! h
  have he (i : Bool) : b (Slice.index i)*a 2-a (Slice.index i)*b 2=0 := by
    apply (σ^j.val).injective
    rw [map_sub,map_mul,map_mul,map_zero]
    exact h i
  apply hn (b 2/a 2)
  funext i
  change b i=b 2/a 2*a i
  rw [div_mul_eq_mul_div,eq_div_iff ha,mul_comm (b 2)]
  fin_cases i
  · exact sub_eq_zero.mp (he false)
  · exact sub_eq_zero.mp (he true)
  exact mul_comm _ _

theorem coords (σ : K ≃+* K) (j : Fin k) (i : Fin 3) :
    Slice.atLine (frame k σ a b) (conjugate k σ x) j i=(σ^j.val) ((a+x • b) i) := by
  rw [Pi.add_apply,Pi.smul_apply,smul_eq_mul,map_add,map_mul]
  rfl

theorem lands (σ : K ≃+* K) (f : Param k n → ℤ) {t : Fin 117 → K}
    (h : Rel (a+x • b) (point p)) (he : Level.score (toSystem f) (Level.twist σ p)=t) :
    Slice.Lands (Int.castRingHom K ∘ f) (frame k σ a b) t (conjugate k σ x) := by
  obtain ⟨s,hs,hh⟩ := h
  have hz (j : Fin k) : Slice.atLine (frame k σ a b) (conjugate k σ x) j 2=(σ^j.val) s := by
    rw [coords,hh]
    change (σ^j.val) (s*1)=_
    rw [mul_one]
  have hp : Slice.imageOf (frame k σ a b) (conjugate k σ x)=Level.twist σ p := by
    funext j
    have hn := (map_ne_zero_iff (σ^j.val) (σ^j.val).injective).mpr hs
    apply Prod.ext
    · simp only [Slice.imageOf,hz,coords (i:=0),hh,Pi.smul_apply,smul_eq_mul,map_mul,
        mul_div_cancel_left₀ _ hn]
      rfl
    simp only [Slice.imageOf,hz,coords (i:=1),hh,Pi.smul_apply,smul_eq_mul,map_mul,
      mul_div_cancel_left₀ _ hn]
    rfl
  refine ⟨fun j => ?_,by rw [hp,←score_eq];exact he⟩
  rw [hz]
  exact (map_ne_zero_iff (σ^j.val) (σ^j.val).injective).mpr hs

end Turaudit.RichLine
