import KWZ.Strong
import Mathlib.Logic.Equiv.Fintype

/-!
# Equally sized finite sample spaces
A partial injection can be completed arbitrarily on the failed inputs.
We use agreement only on the explicitly stated successful event.
-/
namespace KWZ.Uniform
open Finset Codegree Transition
open scoped Classical
noncomputable section
variable {X Y : Type*} [Fintype X] [Fintype Y]

theorem complete {p : X → Prop} {f : X → Y}
    (hcard : Fintype.card X = Fintype.card Y)
    (hi : ∀ x y, p x → p y → f x = f y → x = y) :
    ∃ e : X ≃ Y, ∀ x, p x → e x = f x := by
  let e₀ := Fintype.equivOfCardEq hcard
  let g : {x // p x} → X := fun x => e₀.symm (f x)
  have hg : Function.Injective g := by
    intro x y h
    exact Subtype.ext (hi _ _ x.property y.property (e₀.symm.injective h))
  let φ := Equiv.ofInjective g hg
  refine ⟨φ.extendSubtype.trans e₀,?_⟩
  intro x hx
  rw [Equiv.trans_apply,Equiv.extendSubtype_apply_of_mem φ x hx]
  exact e₀.apply_symm_apply (f x)

lemma rate_inj {p : X → Prop} {q : Y → Prop} (hc : Fintype.card X = Fintype.card Y)
    (f : X → Y) (hi : ∀ x y, p x → p y → f x = f y → x = y)
    (hm : ∀ x, p x → q (f x)) : rate p ≤ rate q := by
  obtain ⟨e,he⟩ := complete hc hi
  rw [← rate_equiv e q]
  exact rate_le fun x hx => (he x hx).symm ▸ hm x hx

lemma rate_div [Nonempty X] (p : X → Prop) {u : ℝ} :
    rate p ≤ u ↔ num p ≤ u * size X := div_le_iff₀ (size_pos X)

lemma rate_update [Nonempty X] {K : Type*} [Fintype K] [DecidableEq K] (i : K)
    {p : (K → X) → Prop} {b : ℝ}
    (h : ∀ v : K → X, rate (fun x => p (Function.update v i x)) ≤ b) : rate p ≤ b := by
  have he := rate_equiv (swapAt (X := X) i) (fun t => p t.2)
  rw [rate_snd] at he
  rw [← he,← rate_equiv (Equiv.prodComm (K → X) X)]
  exact rate_cond h

lemma rate_bind [Nonempty X] (p : X × Y → Prop) {b : ℝ}
    (h : ∀ x, rate (fun y => p (x,y)) ≤ b) : rate p ≤ b := rate_cond h

lemma rate_reverse [Nonempty Y] (p : X × Y → Prop) {b : ℝ}
    (h : ∀ y, rate (fun x => p (x,y)) ≤ b) : rate p ≤ b := by
  rw [← rate_equiv (Equiv.prodComm Y X)]
  exact rate_cond h

lemma rate_zero_of_false {p : X → Prop} (h : ∀ x, ¬p x) : rate p = 0 := by
  simp [rate,num,h]

lemma rate_upper [Nonempty X] {p : X → Prop} {b : ℝ}
    (h : num p ≤ b) : rate p ≤ b / size X :=
  div_le_div_of_nonneg_right h (size_nn X)

lemma rate_at_most_one {p : X → Prop} {x : X} (h : ∀ y, p y → x = y) :
    rate p ≤ 1 / size X :=
  (rate_le h).trans (rate_point _).le

lemma rate_err [Nonempty X] {p : X → Prop} (m : ℕ) (hm : (m:ℝ) * rate (fun x => ¬p x) ≤ 1) :
    m * Stability.err p ≤ Fintype.card X := by
  rw [rate,← mul_div_assoc,div_le_iff₀ (size_pos _),one_mul,num_cost] at hm
  simp only [not_not,size] at hm
  exact_mod_cast hm

end
end KWZ.Uniform
