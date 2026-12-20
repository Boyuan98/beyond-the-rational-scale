module

public import Audit.Peel

/-! Both tests in §11.6 are obtained at once, with original degrees
measured before all preliminary exclusions. Positive real edge weights
are allowed, in particular the weights 1/e_C from §14.4. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Peel
open Finset
open scoped Classical
variable {E X Y : Type*} (l : E → X) (r : E → Y) (w : E → ℝ)

def fee (A : Finset E) (d : ℝ) (x : X) := d + degree l w A x / 10

theorem degrees_sum (A : Finset E) :
    ∑ x ∈ A.image l, degree l w A x = ∑ e ∈ A, w e := by
  unfold degree
  exact sum_fiberwise_of_maps_to (fun e he => mem_image_of_mem l he) _

theorem fee_sum (A : Finset E) (d : ℝ) :
    fees l (fee l w A d) A = (A.image l).card*d + (∑ e ∈ A, w e)/10 := by
  unfold fees fee
  rw [sum_add_distrib,← sum_div,degrees_sum,sum_const,nsmul_eq_mul]

theorem fee_pos {A : Finset E} {d : ℝ}
    (hw : ∀ e ∈ A, 0 ≤ w e) (hd : 0 ≤ d) (x : X) : 0 ≤ fee l w A d x :=
  add_nonneg hd (div_nonneg (sum_nonneg fun e he => hw e (mem_filter.mp he).1) (by norm_num))

def regular (A S : Finset E) (d : ℝ) :=
  ∀ x ∈ S.image l, d ≤ degree l w S x ∧ degree l w A x ≤ 10*degree l w S x

theorem fee_regular {A S : Finset E} {d : ℝ}
    (hw : ∀ e ∈ A, 0 ≤ w e) (hd : 0 ≤ d)
    (hs : ∀ x ∈ S.image l, fee l w A d x ≤ degree l w S x) : regular l w A S d := by
  intro x hx
  have h₁ := hs x hx
  have h₂ : 0 ≤ degree l w A x := sum_nonneg fun e he => hw e (mem_filter.mp he).1
  unfold fee at h₁
  constructor <;> linarith

theorem two_tests {A T : Finset E} (ht : T ⊆ A)
    (hw : ∀ e ∈ A, 0 ≤ w e) {d₀ d₁ : ℝ} (h₀ : 0 ≤ d₀) (h₁ : 0 ≤ d₁)
    (hl : 10*(A.image l).card*d₀ ≤ ∑ e ∈ A, w e)
    (hr : 10*(A.image r).card*d₁ ≤ ∑ e ∈ A, w e)
    (remain : 2*(∑ e ∈ A, w e) < 5*(∑ e ∈ T, w e)) :
    ∃ S : Finset E, S ⊆ T ∧ S.Nonempty ∧
      5*(∑ e ∈ T, w e)-2*(∑ e ∈ A, w e) ≤ 5*(∑ e ∈ S, w e) ∧
      regular l w A S d₀ ∧ regular r w A S d₁ := by
  have hl' := fee_pos l w hw h₀
  have hr' := fee_pos r w hw h₁
  have hlc := fees_mono l _ ht hl'
  have hrc := fees_mono r _ ht hr'
  rw [fee_sum] at hlc hrc
  obtain ⟨S,hs,hne,hsize,hleft,hright⟩ :=
    select l r w (fee l w A d₀) (fee r w A d₁) T hl' hr' (by linarith)
  exact ⟨S,hs,hne,by linarith,fee_regular l w hw h₀ hleft,fee_regular r w hw h₁ hright⟩

end Turaudit.Peel
