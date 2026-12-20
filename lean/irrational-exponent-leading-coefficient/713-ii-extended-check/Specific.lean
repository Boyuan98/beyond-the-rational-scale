import Exact.Ordinary

/- A single fixed witness for #713(ii).  This file is a consequence of the
   four-root project, kept separate from its archived proof export.  The
   least parameter is defined using a high-codegree estimate, not using
   any hypothesis or conclusion on exact extremal asymptotics. -/
set_option autoImplicit false
set_option exponentiation.threshold 50000
noncomputable section
namespace Turaudit.Exact.Specific
open SimpleGraph Filter Topology PlaneModel
open scoped Classical

def k : ℕ := Nat.find (Mass.choose.{0,0} 0)

theorem spec : 0 < k ∧ Admissible k ∧ Mass.Law.{0,0} k :=
  Nat.find_spec (Mass.choose.{0,0} 0)

theorem least (j : ℕ) (hj : Admissible j) (hl : Mass.Law.{0,0} j) : k ≤ j :=
  Nat.find_min' (Mass.choose.{0,0} 0) ⟨hj.2.1.pos,hj,hl⟩

theorem hk : Admissible k := spec.2.1

def a : ℝ := 2 - (k:ℝ)/(2*(k:ℝ)-117-Real.sqrt 2/(10^4*(k:ℝ)))
def c : ℝ := (a-1)^(a-1)/a^a

theorem same : a = alpha k := by
  norm_num [a,alpha,exponent,den,xi,Turaudit.C]

-- The pair of inequalities distinguishes the two algebraic conjugates.
def gap (x : ℝ) := (2*(k:ℝ)-117)*(2-x) - (k:ℝ)

theorem characterize (x : ℝ) :
    x = a ↔ x < 2 ∧ 0 < gap x ∧
    ((10^4*(k:ℝ))*gap x)^2 = 2*(2-x)^2 := by
  have hj : 119 ≤ k := by have := hk.1; omega
  have hp : (0:ℝ)<k := Nat.cast_pos.mpr spec.1
  have hc : (0:ℝ)<10^4*(k:ℝ) := by positivity
  obtain ⟨h₁,h₂,_⟩ := xi_bounds spec.1
  have hd := hp.trans (den_bounds hj h₁ h₂).1
  have he : x = a ↔ gap x = xi k * (2-x) := by
    rw [same]
    change x = 2 - (k:ℝ)/den k (xi k) ↔ _
    have sub : ∀ y : ℝ, x = 2-y ↔ 2-x = y := by
      intro y; constructor <;> intro h <;> linarith
    rw [sub,eq_div_iff hd.ne']
    unfold den gap
    constructor <;> intro h <;> linarith
  have ht : (10^4*(k:ℝ))*xi k = Real.sqrt 2 := by
    norm_num [xi,Turaudit.C]
    field_simp
  have hw : (Real.sqrt 2 * (2-x))^2 = 2*(2-x)^2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]
  constructor
  · intro h
    have hu : x<2 := by rw [h,same]; linarith [(alpha_bounds hj).2]
    refine ⟨hu,by rw [he.mp h]; exact mul_pos h₁ (sub_pos.mpr hu),?_⟩
    rw [he.mp h, ← mul_assoc,ht,hw]
  · rintro ⟨hx,hg,hs⟩
    apply he.mpr
    apply mul_left_cancel₀ hc.ne'
    rw [← mul_assoc,ht]
    have H : 0 < Real.sqrt 2 * (2-x) := mul_pos (by positivity) (sub_pos.mpr hx)
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hs.trans hw.symm) with h|h
    · exact h
    · linarith [mul_pos hc hg]

-- Freeze all non-numerical data separately from the extremal problem.
structure Data where
  f : Level.System k
  cutoff : ℕ
  budget : ℕ
  bound : ℕ
  strong : Strong (Level.same f cutoff) budget bound

theorem exists_data : Nonempty Data := by
  obtain ⟨f,C,b,B,h⟩ := Pull.choose hk
  exact ⟨⟨f,C,b,B,h⟩⟩

def data : Data := Classical.choice exists_data

def F := PlaneModel.fixed hk (Level.same data.f data.cutoff) data.budget

theorem fixed_graph : F.Connected ∧ F.IsBipartite ∧ 2 ≤ F.edgeFinset.card ∧
    (cycleGraph 4).Free F ∧ ¬ F.IsAcyclic ∧
    Irrational a ∧ 4/3 < a ∧ a < 3/2 ∧ 0<c ∧
    Tendsto (fun n : ℕ => (extremalNumber n F:ℝ)/(n:ℝ)^a) atTop (𝓝 c) := by
  let : NeZero k := ⟨spec.1.ne'⟩
  have hf : Shape F := Suitable.shape hk _ _
  have hj : 119 ≤ k := by have := hk.1; omega
  have ha := alpha_bounds hj
  have hl := limit_of_strong hk spec.2.2 data.strong (Level.abundant data.f data.cutoff)
  unfold c
  rw [same]
  exact ⟨hf.1,hf.2.1,two hf.2.2.2,hf.2.2.1,hf.2.2.2,alpha_irrational spec.1,
    alpha_large (by have := hk.1; omega),ha.2,coeff_pos ha.1,hl⟩

#print axioms Turaudit.Exact.Specific.least
#print axioms Turaudit.Exact.Specific.characterize
#print axioms Turaudit.Exact.Specific.fixed_graph
end Turaudit.Exact.Specific
