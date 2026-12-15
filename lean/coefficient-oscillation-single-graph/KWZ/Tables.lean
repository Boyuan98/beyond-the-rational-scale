import KWZ.Group
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Abel

/-! Finite estimates connecting the permutation quotient and an affine Steiner operation. -/

namespace KWZ.Stability
open Equiv Finset
noncomputable section
variable {X Y : Type*} [Fintype X] [Fintype Y]

lemma err_rows {p : X × Y → Prop} {U : X → Prop} {d : ℕ}
    (h : ∀ a, U a → err (fun x => p (a,x)) ≤ d) :
    err p ≤ Fintype.card X*d + err U * Fintype.card Y := by
  rw [err_prod]
  calc
    _ ≤ ∑ a, (d + cost (U a) * Fintype.card Y) := by
      apply sum_le_sum
      intro a _
      by_cases ha : U a
      · simpa [cost,ha] using h a ha
      · have hu := err_compl (fun x => p (a,x))
        rw [cost, if_neg ha, one_mul]
        omega
    _ = _ := by rw [sum_add_distrib,← sum_mul]; simp [err]

lemma small_row (p : X × Y → Prop) (hn : 0 < Fintype.card X) :
    ∃ a : X, Fintype.card X * err (fun y => p (a,y)) ≤ err p := by
  haveI : Nonempty X := Fintype.card_pos_iff.mp hn
  obtain ⟨a, _, ha⟩ := univ.exists_min_image (fun a => err (fun y => p (a,y))) univ_nonempty
  refine ⟨a,?_⟩
  rw [err_prod]
  simpa only [sum_const,card_univ,smul_eq_mul] using
    sum_le_sum (s := univ) (fun i hi => ha i hi)

lemma err_fst (p : X → Prop) :
    err (fun z : X × Y => p z.1) = err p * Fintype.card Y := by
  simp [err,Fintype.sum_prod_type,Finset.mul_sum,mul_comm]

lemma err_snd (p : Y → Prop) :
    err (fun z : X × Y => p z.2) = Fintype.card X * err p := by
  simp [err,Fintype.sum_prod_type]

lemma err_and3 (p q r : X → Prop) :
    err (fun x => p x ∧ q x ∧ r x) ≤ err p + (err q + err r) :=
  (err_and _ _).trans (Nat.add_le_add_left (err_and q r) _)

lemma err_and4 (p q r s : X → Prop) :
    err (fun x => p x ∧ q x ∧ r x ∧ s x) ≤ err p + (err q + (err r + err s)) :=
  (err_and _ _).trans (Nat.add_le_add_left (err_and3 q r s) _)

section GroupLabel

variable {A : X → Perm X} {t : ℕ} {U : X → Prop}

namespace Rows
variable (r : Rows A t U)

abbrev K (r : Rows A t U) := Additive r.Space

def embed (x : X) : r.K := Additive.ofMul (r.tag x)

lemma injective_on : Set.InjOn r.embed {x | U x} := by
  intro x hx y hy he
  exact r.tag_injective hx hy (Additive.ofMul.injective he)

lemma lower : Fintype.card X ≤ Nat.card r.K + t := by
  rw [← Nat.card_congr (Additive.ofMul (α := r.Space))]
  exact r.lower_card

lemma upper : Nat.card r.K * Fintype.card X ≤
    Fintype.card X * Fintype.card X + Nat.card r.K * (2*t) := by
  rw [← Nat.card_congr (Additive.ofMul (α := r.Space))]
  exact r.upper_card

def valid (p : X × X) : Prop :=
  U p.1 ∧ U p.2 ∧ U (A p.1 p.2) ∧ r.embed (A p.1 p.2) = r.embed p.1 + r.embed p.2

lemma additive : err r.valid ≤ 4*t*Fintype.card X := by
  have h : ∀ a, U a → err (fun x => r.valid (a,x)) ≤ 3*t := by
    intro a ha
    let q := fun x => ham (A a * A x) (A (A a x)) ≤ t
    have hm := err_and3 U (fun x => U (A a x)) q
    rw [err_equiv (A a) U] at hm
    have he : err q ≤ t := (r.good a ha).act
    have hu := r.many
    apply le_trans (err_mono ?_) (hm.trans (by omega))
    rintro x ⟨hx,hax,hq⟩
    refine ⟨ha,hx,hax,?_⟩
    exact congrArg Additive.ofMul (r.tag_mul ha hx hax hq).symm
  apply (err_rows h).trans
  nlinarith only [Nat.mul_le_mul_right (Fintype.card X) r.many]

end Rows
end GroupLabel

section Affine

variable {K : Type*} [AddCommGroup K] (φ : X → K) (U : X → Prop)
  (T : X → Perm X) (τ : Perm X)

def sumLaw (p : X × X) : Prop :=
  U p.1 ∧ U p.2 ∧ U (τ (T p.1 p.2)) ∧
    φ (τ (T p.1 p.2)) = φ p.1 + φ p.2

def tripleLaw (h : K) (p : X × X) : Prop :=
  U p.1 ∧ U p.2 ∧ U (T p.1 p.2) ∧ T p.1 p.2 = T p.2 p.1 ∧
    φ (T p.1 p.2) = h - φ p.1 - φ p.2

def incidentSum (a : X) := φ a + φ (τ a)

def goodTriangle (p : X × X) : Prop :=
  incidentSum φ τ p.1 = incidentSum φ τ p.2 ∧
    tripleLaw φ U T (incidentSum φ τ p.1) p

def symmetryErrors : ℕ := err (fun z : X × X => T z.1 z.2 = T z.2 z.1)

lemma triangle_count (hi : ∀ x y, T x (T x y) = y) :
    err (goodTriangle φ U T τ) ≤ symmetryErrors T + 3*err (sumLaw φ U T τ) := by
  let p := sumLaw φ U T τ
  let s := fun z : X × X => T z.1 z.2 = T z.2 z.1
  let e : Perm (X × X) := Equiv.prodCongrRight T
  let f := (Equiv.prodComm X X).trans e
  have hb := err_and4 s p (fun z => p (e z)) (fun z => p (f z))
  rw [err_equiv e p,err_equiv f p] at hb
  change _ ≤ err s + 3*err p
  apply le_trans (err_mono ?_) (hb.trans (by omega))
  rintro ⟨a,b⟩ ⟨hs,h1,h2,h3⟩
  change T a b = T b a at hs
  change sumLaw φ U T τ (a,T a b) at h2
  change sumLaw φ U T τ (b,T b a) at h3
  obtain ⟨ha,hb,_,h1'⟩ := h1
  obtain ⟨_,hc,_,h2'⟩ := h2
  obtain ⟨_,_,_,h3'⟩ := h3
  change φ (τ (T a (T a b))) = φ a + φ (T a b) at h2'
  change φ (τ (T b (T b a))) = φ b + φ (T b a) at h3'
  rw [hi] at h2' h3'
  rw [← hs] at h3'
  refine ⟨?_,ha,hb,hc,hs,?_⟩
  · change φ a + φ (τ a) = φ b + φ (τ b)
    rw [h2',h3']
    abel
  · change φ (T a b) = φ a + φ (τ a) - φ a - φ b
    rw [h3']
    abel

lemma affine_count (hi : ∀ x y, T x (T x y) = y) (hn : 0 < Fintype.card X) :
    ∃ h : K, err (tripleLaw φ U T h) ≤ 2*(symmetryErrors T + 3*err (sumLaw φ U T τ)) := by
  let p := goodTriangle φ U T τ
  obtain ⟨a,ha⟩ := small_row p hn
  have ht := triangle_count φ U T τ hi
  refine ⟨incidentSum φ τ a,?_⟩
  have hm := err_and (fun z : X × X => p (a,z.1)) p
  rw [err_fst (Y := X) (fun x => p (a,x)),mul_comm] at hm
  have ht' : err p ≤ symmetryErrors T + 3*err (sumLaw φ U T τ) := ht
  apply le_trans (err_mono ?_) (hm.trans (by omega))
  rintro ⟨x,y⟩ ⟨h₁,h₂⟩
  have h' : incidentSum φ τ a = incidentSum φ τ x := h₁.1
  rw [h']
  exact h₂.2

end Affine

variable {T : X → Perm X} {τ : Perm X} {U : X → Prop} {t : ℕ}

theorem affine_recovery (hi : ∀ x y, T x (T x y) = y)
    (r : Rows (fun x => τ * T x) t U) :
    ∃ h : r.K, err (tripleLaw r.embed U T h) ≤
      2 * (symmetryErrors T + 12*t*Fintype.card X) := by
  have hs := r.small
  obtain ⟨h,hh⟩ := affine_count r.embed U T τ hi (by omega)
  refine ⟨h,hh.trans ?_⟩
  have he : err (sumLaw r.embed U T τ) ≤ 4*t*Fintype.card X := r.additive
  nlinarith only [he]

end
end KWZ.Stability
