module

public import Audit.HighPartition

/-! Use an arbitrary fixed positive threshold above sigma. Its margin may shrink with the threshold, and is chosen before passing to large hosts. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.High
open Finset SimpleGraph Pairing Cubic Rect Real Filter PowScale
open scoped Classical
variable {r s κ e g t a f : ℝ}

structure Exponents (r s κ e g t a : ℝ) : Prop where
  range : Large.Range r s κ e g
  nonneg : 0≤a
  cap : a ≤ Large.loss r s
  count : r-Large.loss r s-2*(s-κ)+2*e+a ≤ t

theorem margins (h : Exponents r s κ e g t a)
    (hf : Large.sigma r s κ < f) (hfs : f<s) :
    ∃ ε : ℝ, 0<ε ∧ ε≤1/10^9 ∧ ∀ x : Scale, x.ε=ε → Rich.Margins x t r a s f := by
  obtain ⟨_,_,_,hp,hg,_,_,hr⟩ := Large.gain h.range h.nonneg h.cap h.count hf hfs
  have hm : 0 < Rich.baseRate t r a-3*a+f-s := sub_pos.mpr hg
  let δ := Rich.baseRate t r a-3*a+f-s
  let ε := min (1/10^9) (min (f/100) (δ/100))
  have he : 0<ε := lt_min (by norm_num) (lt_min (by positivity) (div_pos hm (by norm_num)))
  have h₁ : ε ≤ 1/10^9 := min_le_left _ _
  have h₂ : ε ≤ f/100 := (min_le_right _ _).trans (min_le_left _ _)
  have h₃ : ε ≤ (Rich.baseRate t r a-3*a+f-s)/100 :=
    (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨ε,he,h₁,?_⟩
  intro x hx
  exact ⟨h.nonneg,by linarith [h.range.r1],by linarith,hfs.le,by linarith,by linarith⟩

variable {X : ℕ → Type*} {b : Base} {D : ∀ i, Board (X i) (X i)}
    {P d : ℕ → ℕ}

structure Ranges (b : Base) (D : ∀ i, Board (X i) (X i)) (P d : ℕ → ℕ) (t r a s : ℝ) : Prop where
  size : AtMost b (fun i => P i) t
  size' : AtLeast b (fun i => P i) t
  label : AtMost b (fun i => d i) (r-a)
  label' : AtLeast b (fun i => d i) (r-a)
  shared : AtMost b (fun i => (D i).d) r
  lines : AtMost b (fun i => (D i).p) s

theorem scales (h : Ranges b D P d t r a s) {ε : ℝ} (he : 0<ε) (j : ℕ) :
    ∀ᶠ i in atTop, ∀ x : Scale, x.N=b.N i → x.ε=ε → Sizes x (D i) j (P i) (d i) t r a s := by
  have ht := div_pos he (by norm_num : (0:ℝ)<10)
  filter_upwards [b.dominates ht ((2048*j:ℕ):ℝ),h.size.bound ε he,h.size' _ ht,
    h.label.bound ε he,h.label' _ ht,h.shared.bound _ ht,h.lines.bound ε he]
    with i h₀ h₁ h₂ h₃ h₄ h₅ h₆
  intro x hx hε
  constructor <;> constructor <;> rw [hx,hε] <;> first | assumption | exact h₀.le

end Turaudit.High
