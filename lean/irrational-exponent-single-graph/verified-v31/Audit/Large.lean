module

public import Audit.Moment

/-! Exact linear certificates for §§14.1–14.6. These are inequalities
between limiting exponents. Passage to all finite restricted sets is a
separate task, as are the combinatorial counting hypotheses. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Large

def lam : ℝ := 5/12
def loss (r s : ℝ) := lam*(r-s)
def cap (r κ e : ℝ) := r-κ-e/2
def sigma (r s κ : ℝ) := 2*(s-κ)+2*(r-s)/3
def steps (κ e : ℝ) := 6+3*κ+2*e
def pairs (κ e G : ℝ) := 7+6*κ+4*e-G
def avg (κ e G : ℝ) := 2+6*κ+4*e-3*G
def budget (r s κ e : ℝ) := 3*κ-1+2*(r-s)-3*loss r s+e
def critical (r s κ e : ℝ) : Prop := r=1/3 ∧ s=1/3 ∧ κ=1/3 ∧ e=0

structure Range (r s κ e G : ℝ) : Prop where
  sr : s ≤ r
  r1 : r ≤ 1
  selected : (1-lam)/3 ≤ κ-lam*s
  path : κ ≤ s
  e0 : 0 ≤ e
  ecap : e ≤ r-κ
  glo : 1+κ+e-r ≤ G
  ghi : G ≤ 1+κ+e+loss r s-r
  g1 : G ≤ 1

variable {r s κ e G t a f : ℝ}

theorem bounds (p : Range r s κ e G) :
    1/3 ≤ s ∧ 0 ≤ loss r s ∧ 0 ≤ cap r κ e ∧
    s ≤ r-loss r s ∧ 2/9 ≤ 2*κ-s ∧
    7/18 ≤ 3*κ-s-loss r s ∧ 1/6 ≤ s-(r-s)/4 := by
  rcases p with ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9⟩
  unfold cap loss
  unfold lam at *
  repeat' first | constructor | linarith

/-- The exact subtractions use W = 1+κ+e. -/
theorem step_margins (p : Range r s κ e G) (z : ℝ) :
    let W := 1+κ+e
    1 < W ∧ steps κ e = 3-e+3*W ∧
    5-2*(cap r κ e+z)+2*r+W = steps κ e-2*z ∧
    2*steps κ e-(5+G) = pairs κ e G ∧
    2*κ-s+(1-lam)*(r-s)+e ≤ pairs κ e G-(steps κ e+2*s) ∧
    3*κ-s-loss r s+3*e/2 ≤ pairs κ e G-(steps κ e+cap r κ e+s) ∧
    2/9 ≤ pairs κ e G-(steps κ e+2*s) ∧
    7/18 ≤ pairs κ e G-(steps κ e+cap r κ e+s) := by
  dsimp only [steps,pairs,cap]
  rcases p with ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9⟩
  unfold loss at *
  unfold lam at *
  repeat' first | constructor | linarith

theorem t_estimate (h :
    steps κ e ≤ (4+κ+loss r s-2*r)+2+(t+2*s+r-a)) :
    r-loss r s-2*(s-κ)+2*e+a ≤ t := by
  unfold steps at h
  linarith

theorem eligible_margin (p : Range r s κ e G)
    (ht : r-loss r s-2*(s-κ)+2*e+a ≤ t) :
    2/9 ≤ t-a ∧ t+r-a < 2*t+r-2*a := by
  rcases p with ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9⟩
  unfold loss at *
  unfold lam at *
  constructor <;> linarith

theorem blocked (p : Range r s κ e G) (hf : sigma r s κ < f) :
    let W := 1+κ+e
    4+κ+r-f+2*(W+s)-pairs κ e G ≤ 2*(s-κ)+loss r s-e-f ∧
    2*(s-κ)+loss r s-e-f < 0 := by
  dsimp only [pairs]
  rcases p with ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9⟩
  unfold sigma at hf
  unfold loss at *
  unfold lam at *
  constructor <;> linarith

/-- t₀=min(t,r-a). The final two strict estimates prove positive
growth of M and K in the unavailable case. -/
theorem gain (p : Range r s κ e G) (ha : 0 ≤ a) (ha' : a ≤ loss r s)
    (ht : r-loss r s-2*(s-κ)+2*e+a ≤ t) (hf : sigma r s κ < f) (hfs : f < s) :
    let t₀ := min t (r-a)
    r-loss r s-2*(s-κ) ≤ t₀ ∧
    f-sigma r s κ ≤ t₀-3*a+f-s ∧ 3*a < t₀ ∧ 0 < f ∧
    t₀-3*a+f > s ∧ 0 < t₀-a+f-s ∧ 0 < t₀-2*a+f-s ∧ 1/6 ≤ r-3*a := by
  dsimp only
  rcases p with ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9⟩
  unfold sigma at *
  unfold loss at *
  unfold lam at *
  rcases le_total t (r-a) with h | h
  · rw [min_eq_left h]
    repeat' first | constructor | linarith
  · rw [min_eq_right h]
    repeat' first | constructor | linarith

/-- Check also the cost M/K compared with total weight divided by 2M². -/
theorem fixed_colour_cost {m d E : ℝ} (he : 2*m+r-2*a ≤ E) (hd : d ≤ r-a) :
    m - (E-m-d) - (E-2*m) ≤ 3*a-r := by linarith


theorem close (p : Range r s κ e G) :
    pairs κ e G-(5+2*G) = avg κ e G ∧
    5*κ-1+2*e+r-2*s-3*loss r s ≤ avg κ e G-2*s-2*cap r κ e ∧
    1/6 ≤ avg κ e G-2*s-2*cap r κ e ∧
    budget r s κ e - f ≤ avg κ e G-r-f-2*s := by
  rcases p with ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9⟩
  unfold budget avg pairs cap
  unfold loss at *
  unfold lam at *
  repeat' first | constructor | linarith

theorem cusp_identity (r s κ e : ℝ) :
    budget r s κ e - sigma r s κ =
      (r-1/3)/12 + 5*(κ-1/3-lam*(s-1/3))+e := by
  unfold budget sigma loss lam; ring

theorem cusp (p : Range r s κ e G) :
    budget r s κ e ≤ sigma r s κ ↔ critical r s κ e := by
  rcases p with ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9⟩
  unfold budget critical sigma
  unfold loss at *
  unfold lam at *
  constructor
  · intro h
    repeat' first | constructor | linarith
  · rintro ⟨h,h',h'',h'''⟩
    linarith

theorem choose_threshold (p : Range r s κ e G) (hn : ¬ critical r s κ e) :
    ∃ f : ℝ, sigma r s κ < f ∧ f ≠ s ∧ f < budget r s κ e ∧
      r+f+2*s < avg κ e G := by
  have h := lt_of_not_ge (mt (cusp p).mp hn)
  let L := sigma r s κ
  let H := budget r s κ e
  have ht : ∃ f : ℝ, L < f ∧ f ≠ s ∧ f < H := by
    change L < H at h
    by_cases he : (L+H)/2 = s
    · exact ⟨(2*L+H)/3,by linarith,by linarith,by linarith⟩
    exact ⟨(L+H)/2,by linarith,he,by linarith⟩
  obtain ⟨f,h₁,h₂,h₃⟩ := ht
  refine ⟨f,h₁,h₂,h₃,?_⟩
  change f < budget r s κ e at h₃
  linarith [(close (f:=f) p).2.2.2]

theorem critical_data (p : Range r s κ e G) (h : critical r s κ e) :
    G=1 ∧ pairs κ e G=8 ∧ avg κ e G=1 ∧ sigma r s κ=0 ∧ cap r κ e=0 := by
  rcases h with ⟨rfl,rfl,rfl,rfl⟩
  unfold pairs avg sigma cap
  have hg := p.glo
  have hg' := p.g1
  repeat' first | constructor | linarith

theorem boundary_saving (ζ : ℝ) (hz : 0 < ζ) (hz' : ζ < 1/3) :
    let b := 1/3-ζ/2
    let tail := 2-ζ-b
    0 < b ∧ tail=5/3-ζ/2 ∧
    4+tail+2/3+5/3 = 8-ζ/2 ∧ 4+tail+2/3+5/3 < 8 ∧
    b+2/3 = 1-ζ/2 ∧ b+2/3 < 1 := by
  dsimp only
  repeat' first | constructor | linarith

end Turaudit.Large
