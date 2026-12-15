import KWZ.Transport
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.GroupTheory.Coset.Card

/-!
# An integer version of the neighbourhood-to-coset step
A is supplied as the image of an injection φ. With error t² in the ternary
closure test on |X|² pairs, 6t < |X|, we produce a subgroup J of size between
|X|-t and |X|+3t. The reflection test is proved with at most 6t|X| failures.
-/

namespace KWZ.Stability.Local
open Finset
open scoped Classical
noncomputable section
variable {X K : Type*} [Fintype X] [AddCommGroup K]
  {φ : X → K} {h : K} {t : ℕ}

def closureTest (φ : X → K) (h : K) (z : X × X) : Prop :=
  ∃ a, φ a = h - φ z.1 - φ z.2

def reflectionTest (φ : X → K) (z : X × X) : Prop :=
  ∃ a, φ a = 2 • φ z.2 - φ z.1

def core (φ : X → K) (h : K) (t : ℕ) (x : X) : Prop :=
  err (fun y => closureTest φ h (x,y)) ≤ t

structure Dense (φ : X → K) (h : K) (t : ℕ) : Prop where
  inj : Function.Injective φ
  small : 6*t < Fintype.card X
  most : err (core φ h t) ≤ t

def difference (φ : X → K) (h : K) (t : ℕ) (j : K) : Prop :=
  ∃ a b, core φ h t a ∧ core φ h t b ∧ φ b - φ a = j

namespace Dense
variable (D : Dense φ h t)
include D

lemma nonempty : ∃ a, core φ h t a := by
  have hs := D.small
  exact err_some (D.most.trans_lt (by omega))

lemma shift {j : K} (hj : difference φ h t j) :
    err (lands φ (fun x => x+j)) ≤ 2*t := by
  obtain ⟨a,b,ha,hb,rfl⟩ := hj
  let R := fun i x => h - φ i - x
  have hi : Function.Injective (R b) := by
    intro x y hxy
    exact sub_right_inj.mp hxy
  have he : (fun x => x+(φ b-φ a)) = (R a ∘ R b) := by
    funext x; unfold R; simp only [Function.comp_apply]; abel
  rw [he]
  exact (lands_comp _ D.inj _ _ hi).trans ((Nat.add_le_add hb ha).trans (by omega))

lemma closed {j k : K} (hj : difference φ h t j) (hk : difference φ h t k) :
    difference φ h t (j+k) := by
  have hi : Function.Injective (fun x => x+j) := fun _ _ hh => add_right_cancel hh
  have h' := (lands_comp _ D.inj (fun x => x+j) (fun x => x+k) hi).trans
    (Nat.add_le_add (D.shift hj) (D.shift hk))
  have hs := D.small
  have hu := D.most
  have hij : Function.Injective ((fun x => x+k) ∘ (fun x => x+j)) :=
    (show Function.Injective (fun x => x+k) from fun _ _ hh => add_right_cancel hh).comp hi
  obtain ⟨a,b,ha,hb,he⟩ := lands_good _ D.inj _ hij (core φ h t) (by omega)
  exact ⟨a,b,ha,hb,by rw [he, Function.comp_apply]; abel⟩

/-- The set of differences of the good centres is a subgroup. -/
def J (D : Dense φ h t) : AddSubgroup K where
  carrier := {j | difference φ h t j}
  zero_mem' := by
    obtain ⟨a,ha⟩ := D.nonempty
    exact ⟨a,a,ha,ha,sub_self _⟩
  add_mem' hj hk := D.closed hj hk
  neg_mem' := by
    rintro j ⟨a,b,ha,hb,rfl⟩
    exact ⟨b,a,hb,ha,(neg_sub _ _).symm⟩

lemma mem_J {x y : X} (hx : core φ h t x) (hy : core φ h t y) :
    φ x - φ y ∈ D.J := ⟨y,x,hy,hx,rfl⟩

def encode (D : Dense φ h t) (y x : X) : D.J :=
  if hx : φ x - φ y ∈ D.J then ⟨φ x - φ y,hx⟩ else 0

lemma encode_val {x y : X} (hy : core φ h t y) (hx : core φ h t x) :
    (D.encode y x : K) = φ x - φ y := by rw [encode, dif_pos (D.mem_J hx hy)]

lemma encode_inj {y : X} (hy : core φ h t y)
    (a b : X) (ha : core φ h t a) (hb : core φ h t b)
    (he : D.encode y a = D.encode y b) : a = b := by
  have h' : φ a - φ y = φ b - φ y := by
    rw [← D.encode_val hy ha,← D.encode_val hy hb,he]
  exact D.inj (sub_left_inj.mp h')

variable [Finite K]

lemma lower : Fintype.card X ≤ Nat.card D.J + t := by
  letI := Fintype.ofFinite D.J
  obtain ⟨a,ha⟩ := D.nonempty
  rw [Nat.card_eq_fintype_card]
  exact (inj_count (D.encode a) (D.encode_inj ha)).trans (Nat.add_le_add_left D.most _)

lemma upper_raw : Nat.card D.J * Fintype.card X ≤
    Fintype.card X * Fintype.card X + Nat.card D.J * (2*t) := by
  letI := Fintype.ofFinite D.J
  rw [Nat.card_eq_fintype_card]
  refine packing (fun j : D.J => lands φ (fun x => x + (j:K)))
    (fun j => select φ (fun x => x + (j:K))) _ (fun j => D.shift j.property) ?_
  intro x a b ha hb he
  apply Subtype.ext
  apply add_left_cancel (a := φ x)
  rw [← select_spec φ ha, ← select_spec φ hb]
  exact congrArg φ he

lemma upper : Nat.card D.J ≤ Fintype.card X + 3*t := by
  by_contra! hu
  have hn := D.small
  have hc := Nat.mul_lt_mul_of_pos_right hu (show 0 < Fintype.card X - 2*t by omega)
  rw [Nat.mul_sub, Nat.mul_sub] at hc
  have h1 := Nat.mul_le_mul_left (Nat.card D.J) (show 2*t ≤ Fintype.card X by omega)
  have h2 := Nat.mul_le_mul_left (Fintype.card X + 3*t) (show 2*t ≤ Fintype.card X by omega)
  have h3 := D.upper_raw
  have h4 := Nat.mul_le_mul_left t hn.le
  have h5 : (Fintype.card X + 3*t) * Fintype.card X ≥
      Fintype.card X * Fintype.card X + (Fintype.card X + 3*t) * (2*t) := by
    nlinarith only [h4]
  omega

lemma reflection_row {y : X} (hy : core φ h t y) :
    err (fun x => reflectionTest φ (x,y)) ≤ 5*t := by
  letI := Fintype.ofFinite D.J
  let p := fun j : D.J => ∃ z, φ z = φ y + (j:K)
  have hp : err p ≤ 4*t := by
    have hh := hits_le (q := p) (D.encode y) (D.encode_inj hy) (by
      intro x hx
      refine ⟨x,?_⟩
      rw [D.encode_val hy hx]
      abel)
    have h1 := err_compl (core φ h t)
    have h2 := err_compl p
    have hu := D.most
    have hj := D.upper
    rw [Nat.card_eq_fintype_card] at hj
    omega
  have he := through (p := core φ h t) p (fun x => -D.encode y x)
    (fun a b ha hb h => D.encode_inj hy a b ha hb (neg_injective h))
  apply le_trans (err_mono ?_) (he.trans ((Nat.add_le_add D.most hp).trans (by omega)))
  rintro x ⟨hx,⟨z,hz⟩⟩
  refine ⟨z,?_⟩
  change φ z = 2 • φ y - φ x
  rw [hz,AddSubgroup.coe_neg,D.encode_val hy hx]
  abel

lemma reflection : err (reflectionTest φ) ≤ 6*t*Fintype.card X := by
  rw [← err_equiv (Equiv.prodComm X X)]
  apply (err_rows (U := core φ h t) (d := 5*t) (fun _ hy => D.reflection_row hy)).trans
  nlinarith only [Nat.mul_le_mul_right (Fintype.card X) D.most]

end Dense

theorem coset_recovery [Finite K] (hi : Function.Injective φ)
    (hn : 6*t < Fintype.card X) (he : err (closureTest φ h) ≤ t^2) :
    ∃ J : AddSubgroup K, Fintype.card X ≤ Nat.card J + t ∧
      Nat.card J ≤ Fintype.card X + 3*t ∧
      (∃ c : K, err (fun x => φ x - c ∈ J) ≤ t) ∧
      err (reflectionTest φ) ≤ 6*t*Fintype.card X := by
  have D : Dense φ h t := ⟨hi,hn,markov_square he⟩
  obtain ⟨a,ha⟩ := D.nonempty
  refine ⟨D.J,D.lower,D.upper,⟨φ a,?_⟩,D.reflection⟩
  exact (err_mono (fun _ hx => D.mem_J hx ha)).trans D.most

end
end KWZ.Stability.Local
