module

public import Audit.Arithmetic

/-! Real-exponent checks for §13, conditional on the indicated counts.
All h, g, c are exponents of a single restricted graph. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Moment

structure Profile (h g c : ℝ) : Prop where
  hpos : 0 < h
  gpos : 0 < g
  cnonneg : 0 ≤ c
  gc : c ≤ g
  hc : 3*c ≤ h

variable {h g c h' g' c' : ℝ}

theorem initial (hc : 0 ≤ c) (hv : g+c ≤ 2/3) (hd : h ≤ 1) (hm : 2 ≤ h+2*g+c) :
    Profile h g c := by
  constructor <;> linarith

/-- The conditional Hölder inequality uses ROW pairs. -/
theorem orientation (p : Profile h g c)
    (row : h ≤ g → 3*((h+g+c)+h)-4*(h+c) ≤ (h+g+c)+2*g) : g < h := by
  by_contra! he
  linarith [p.hpos,p.hc,row he]

/-- Numerical cost checks for the pairing argument proving (13.1).
Here A and B denote the exponents of the path cutoffs. -/
theorem excess_costs (p : Profile h g c) (hg : g < h) {u : ℝ} (hu : 0 < u) (hu' : u < g/4) :
    let A := h-c+u
    let B := g-c+u
    let E := h+g+c
    let M := 3*h+g-2*c
    let D := 2*M - h - 2*h
    0 < A ∧ 0 < B ∧
    2*h+2*g+u-A = E+g ∧ 2*h+2*g+u-B = E+h ∧
    (E+h)+(h+3*g) = 4*g+c+3*h ∧
    g+c < h+g ∧ 2*A < M-h ∧ A+B < M-h ∧
    D - (3*A+B) = g-4*u ∧ D-(2*A+2*B) = h-4*u ∧
    0 < g-4*u ∧ 0 < h-4*u := by
  dsimp only
  have hgc := p.gc
  have hp := p.gpos
  repeat' first | constructor | linarith

/-- Cauchy–Schwarz for POINT pairs and the supplied excess lower bound. -/
theorem ratio_min (p : Profile h g c) {T : ℝ}
    (row : h ≤ g → 3*((h+g+c)+h)-4*(h+c) ≤ (h+g+c)+2*g)
    (cs : g < h → 2*T ≤ (h+g+c+g)+(h+g+c+2*h))
    (extra : 2*h+2*g+g/4 ≤ T) : 3/4 ≤ c/g := by
  apply (le_div_iff₀ p.gpos).mpr
  linarith [cs (orientation p row)]

/-- A dyadic class of paths with excess cycles and the row restriction it gives.
The nonnegative edge deficiency is d, and a is the codegree correction. -/
structure Restriction (h g c h' g' c' a d : ℝ) : Prop where
  loss : 0 ≤ d
  cycles : 2*h+2*g+g/4 ≤ (h+2*g+c-d)+(h-c+a)
  pointCap : h-c+a ≤ h
  pointDeg : h' = h-c+a
  edge : h'+g'+c' = h+g-d
  rowCap : g' ≤ g
  rows : h'+c' ≤ h
  simple : 0 ≤ c'

theorem restrict_profile {a d : ℝ} (p : Profile h g c)
    (r : Restriction h g c h' g' c' a d) :
    Profile h' g' c' ∧ c' ≤ c-a ∧ 5*g/4-a ≤ g' ∧ g/4+d ≤ a ∧ a ≤ c := by
  rcases p with ⟨hh,hg,hc,hgc,hhc⟩
  rcases r with ⟨hd,he,ha,hh',he',hg',hv',hc'⟩
  repeat' first | constructor | linarith

theorem ratio_drop {a d : ℝ} (p : Profile h g c)
    (r : Restriction h g c h' g' c' a d) :
    c'/g' ≤ (c-a)/(5*g/4-a) ∧ (c-a)/(5*g/4-a) ≤ c/g - 1/4 := by
  obtain ⟨p',hc,hg,ha,ha'⟩ := restrict_profile p r
  have hb : 0 < 5*g/4-a := by linarith [p.gpos,p.gc]
  constructor
  · exact (div_le_div_of_nonneg_right hc p'.gpos.le).trans
      (div_le_div_of_nonneg_left (by linarith) hb hg)
  · have h1 : 0 ≤ a-g/4 := by linarith [r.loss]
    have h2 : 0 ≤ 5*g/4-c := by linarith [p.gpos,p.gc]
    have hgp := p.gpos
    rw [div_le_iff₀ hb]
    apply le_of_mul_le_mul_right _ hgp
    rw [mul_right_comm (_ - 1/4),sub_mul (c/g),div_mul_cancel₀ _ hgp.ne']
    nlinarith [mul_nonneg h1 h2]

theorem two_steps {h'' g'' c'' a d a' d' : ℝ} (p : Profile h g c)
    (r1 : Restriction h g c h' g' c' a d)
    (r2 : Restriction h' g' c' h'' g'' c'' a' d') (last : 3/4 ≤ c''/g'') :
    False := by
  have hu : c/g ≤ 1 := (div_le_one p.gpos).mpr p.gc
  have step1 := ratio_drop p r1
  have step2 := ratio_drop (restrict_profile p r1).1 r2
  linarith [step1.1,step1.2,step2.1,step2.2]

end Turaudit.Moment
