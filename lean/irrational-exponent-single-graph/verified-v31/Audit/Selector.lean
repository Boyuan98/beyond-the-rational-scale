module

public import Audit.Switch

/-! A single comparison network for an arbitrary finite list.
An assertion has four *places*. The map from places to variables may
repeat a variable. The two ends and the six new positions in a comparison
are also distinct places, even when assigned equal field values.
The results here are at the level of values, before vertex realization. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Selector
open Switch
open scoped Classical

abbrev Comp (V : Type*) := Bool → V → V → V → V → Prop

structure Specs (n : ℕ) (A X : Type*) where
  test : A → Fin n
  kind : A → Bool
  arg : A → Fin 4 → X

variable {n : ℕ} {V A X : Type*}

def Rep (C : Comp V) (d : Bool) (a : Fin 4 → V) :=
  ∃ r s z w z' w',
    C d (a 0) z r w ∧ C d (a 1) z s w ∧
    C d (a 2) z' r w' ∧ C d (a 3) z' s w'

def J (C : Comp V) (h s t x y : V) :=
  ∃ p p' r r' b b',
    C false x p h s ∧ C false x p' h t ∧
    C false y r h s ∧ C false y r' h t ∧
    C true r b r' b' ∧ C true p b p' b'

structure Network (D : Specs n A X) (C : Comp V)
    (h : V) (s : ℕ → V) (x : X → V) (y : A → Fin 4 → V) : Prop where
  ends : s 0 ≠ s n
  comparisons : ∀ i, Rep C (D.kind i) (y i)
  gates : ∀ i j, J C h (s (D.test i).val) (s ((D.test i).val+1)) (x (D.arg i j)) (y i j)

variable {K : Type*} [Field K]

def FieldComp (K : Type*) [Field K] : Comp Kˣ := fun d x y r s =>
  if d then (y:K)/(x:K)=(s:K)/(r:K) else (y:K)-(x:K)=(s:K)-(r:K)

theorem representative {d : Bool} {a : Fin 4 → Kˣ}
    (h : Rep (FieldComp K) d a) : FieldComp K d (a 0) (a 1) (a 2) (a 3) := by
  obtain ⟨r,s,z,w,z',w',h₁,h₂,h₃,h₄⟩ := h
  cases d
  · simp only [FieldComp,Bool.false_eq_true,ite_false] at *
    exact (compare_differences h₁ h₂).trans (compare_differences h₃ h₄).symm
  · simp only [FieldComp,ite_true] at *
    exact (compare_ratios h₁ h₂ (a 0).ne_zero (a 1).ne_zero r.ne_zero s.ne_zero
      z.ne_zero).trans (compare_ratios h₃ h₄ (a 2).ne_zero (a 3).ne_zero
        r.ne_zero s.ne_zero z'.ne_zero).symm

theorem forces {h s t x y : Kˣ} (g : J (FieldComp K) h s t x y) (hne : s ≠ t) : x = y := by
  obtain ⟨p,p',r,r',b,b',hp,hp',hr,hr',h₁,h₂⟩ := g
  let G : Gate (h:K) s t x y :=
    ⟨p,p',r,r',b,b',p.ne_zero,p'.ne_zero,r.ne_zero,r'.ne_zero,b.ne_zero,hp,hp',hr,hr',h₁,h₂⟩
  have hc : (t:K) ≠ s := fun h => hne (Units.ext h.symm)
  exact Units.ext (sub_eq_zero.mp ((mul_eq_zero.mp (gate_product G)).resolve_left (sub_ne_zero.mpr hc)))

/-- A jump locates one whole test. No assertion-wise choice of a test. -/
theorem sound {D : Specs n A X} {h : Kˣ} {s : ℕ → Kˣ} {x : X → Kˣ}
    {y : A → Fin 4 → Kˣ} (H : Network D (FieldComp K) h s x y) :
    ∃ i : Fin n, ∀ a, D.test a=i →
      FieldComp K (D.kind a) (x (D.arg a 0)) (x (D.arg a 1)) (x (D.arg a 2)) (x (D.arg a 3)) := by
  have hj : ∃ i : Fin n, s i.val ≠ s (i.val+1) := by
    by_contra! hh
    have ht : ∀ j, j ≤ n → s 0 = s j := by
      intro j
      induction j with
      | zero => exact fun _ => rfl
      | succ j ih => exact fun h => (ih (by omega)).trans (hh ⟨j,h⟩)
    exact H.ends (ht n le_rfl)
  obtain ⟨i,hi⟩ := hj
  refine ⟨i,?_⟩
  intro a he
  have e : ∀ j, x (D.arg a j) = y a j :=
    fun j => forces (H.gates a j) (by rw [he];exact hi)
  simp only [e]
  exact representative (H.comparisons a)

/-- The tree predicate concerns the selected whole test. It can remember
the same frame, injective variable placement and any common orientation. -/
theorem avoids {D : Specs n A X} {h : Kˣ} {s : ℕ → Kˣ} {x : X → Kˣ}
    {y : A → Fin 4 → Kˣ} (trees : Fin n → (X → Kˣ) → Prop)
    (hinfeasible : ∀ i, ∀ v, trees i v →
      ¬ (∀ a, D.test a=i →
        FieldComp K (D.kind a) (v (D.arg a 0)) (v (D.arg a 1)) (v (D.arg a 2)) (v (D.arg a 3))))
    (ht : ∀ i, trees i x) (H : Network D (FieldComp K) h s x y) : False := by
  obtain ⟨i,hi⟩ := sound H
  exact hinfeasible i x (ht i) hi

end Turaudit.Selector
