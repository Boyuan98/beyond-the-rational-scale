import KWZ.Order
import KWZ.Transport
import Mathlib.Combinatorics.SimpleGraph.Basic

/-! From reflected points in two common neighbourhoods to a purely finite obstruction. -/

namespace KWZ.Stability
open Equiv Finset
variable {K X : Type*} [AddCommGroup K]

def reflected (h : K) (x y : K) : Prop :=
  2 • y - x = x ∨ 2 • y - x = y ∨ 2 • y - x = h - x - y

def alt (h : K) (z : K × K) : Prop := 2 • (z.2-z.1) = 0 ∨ 3 • z.2 = h

def forced (φ : X → K) (U : X → Prop) (h : K) (z : X × X) : Prop :=
  U z.1 ∧ U z.2 ∧ reflected h (φ z.1) (φ z.2)

/-- This is the only use of the second equality of (9) at the very end.
One chosen witness pair, not all three, suffices. -/
lemma forced_of_dual (G : SimpleGraph X) {φ : X → K} {U : X → Prop} {h : K}
    {x y z a b : X} (hx : U x) (hy : U y) (hz : φ z = h - φ x - φ y)
    (dual : ∀ v, G.Adj a v → G.Adj b v → v = x ∨ v = y ∨ v = z)
    (seen : ∃ v, G.Adj a v ∧ G.Adj b v ∧ φ v = 2 • φ y - φ x) :
    forced φ U h (x,y) := by
  obtain ⟨v,h₁,h₂,he⟩ := seen
  refine ⟨hx,hy,?_⟩
  rcases dual v h₁ h₂ with rfl | rfl | rfl
  · exact Or.inl he.symm
  · exact Or.inr (Or.inl he.symm)
  · exact Or.inr (Or.inr (he.symm.trans hz))

lemma reflected_alt {x y h : K} (hr : reflected h x y) : alt h (x,y) := by
  rcases hr with h₁ | h₂ | h₃
  · left
    change 2 • (y-x) = 0
    calc
      _ = (2 • y - x) - x := by abel
      _ = 0 := by rw [h₁,sub_self]
  · left
    change 2 • (y-x) = 0
    calc
      _ = 2 • ((2 • y - x) - y) := by abel
      _ = 0 := by rw [h₂,sub_self,smul_zero]
  · right
    change 3 • y = h
    calc
      _ = (2 • y - x) + x + y := by abel
      _ = h := by rw [h₃]; abel

lemma two_shifts {x y u h : K} (hu : 2 • u ≠ 0) (h₁ : alt h (x,y)) (h₂ : alt h (x+u,y)) :
    3 • y = h := by
  by_contra hy
  have e₁ : 2 • (y-x) = 0 := h₁.resolve_right hy
  have e₂ : 2 • (y-(x+u)) = 0 := h₂.resolve_right hy
  apply hu
  calc
    _ = 2 • (y-x) - 2 • (y-(x+u)) := by abel
    _ = 0 := by rw [e₁,e₂,sub_zero]

variable [Fintype K] [Fintype X]

lemma exponent_dichotomy {h : K} (he : 4*err (alt h) < (Fintype.card K)^2) :
    (∀ x : K, 2 • x = 0) ∨ (∀ x : K, 3 • x = 0) := by
  by_cases h₂ : ∀ x : K, 2 • x = 0
  · exact Or.inl h₂
  push Not at h₂
  obtain ⟨u,hu⟩ := h₂
  right
  intro v
  let e : Perm (K × K) := Equiv.prodCongr (Equiv.addRight u) (Equiv.refl _)
  let f : Perm (K × K) := Equiv.prodCongr (Equiv.refl _) (Equiv.addRight v)
  have hc := err_and4 (alt h) (fun z => alt h (e z)) (fun z => alt h (f z))
    (fun z => alt h ((f.trans e) z))
  rw [err_equiv e,err_equiv f,err_equiv (f.trans e)] at hc
  obtain ⟨⟨x,y⟩,ha,hb,hc',hd⟩ := err_some
    (hc.trans_lt (by rw [Fintype.card_prod,← sq]; omega))
  have h₁ := two_shifts (x := x) (y := y) hu ha hb
  have h₃ := two_shifts (x := x) (y := y+v) hu hc' hd
  rw [smul_add,h₁] at h₃
  exact add_left_cancel (h₃.trans (add_zero h).symm)

lemma forced_to_exponent {U : X → Prop} {φ : X → K} {h : K}
    (hinj : Set.InjOn φ {x | U x}) (hk : 10*Fintype.card K ≤ 11*Fintype.card X)
    (he : 20*err (forced φ U h) < Fintype.card X^2) :
    (∀ x : K, 2 • x = 0) ∨ (∀ x : K, 3 • x = 0) := by
  have hc := hits_le (p := forced φ U h) (q := alt h)
    (fun z => (φ z.1,φ z.2)) (by
      intro a b ha hb h'
      obtain ⟨e₁,e₂⟩ := Prod.mk.inj h'
      exact Prod.ext (hinj ha.1 hb.1 e₁) (hinj ha.2.1 hb.2.1 e₂))
    (fun _ h' => reflected_alt h'.2.2)
  have hx := err_compl (forced φ U h)
  have hy := err_compl (alt h)
  rw [Fintype.card_prod] at hx hy
  have hsq := Nat.pow_le_pow_left hk 2
  apply exponent_dichotomy (h := h)
  nlinarith only [hx,hy,hsq,he,hc,Nat.zero_le (err (forced φ U h))]

theorem even_finish (k : ℕ) (J : AddSubgroup K) {U : X → Prop} {φ : X → K} {h : K}
    (hn : Fintype.card X = KWZ.trough k)
    (hinj : Set.InjOn φ {x | U x})
    (hk₁ : 9*Fintype.card X ≤ 10*Fintype.card K)
    (hk₂ : 10*Fintype.card K ≤ 11*Fintype.card X)
    (hj₁ : 5*Fintype.card X < 2*Nat.card J^2)
    (hj₂ : 2*Nat.card J^2 < 7*Fintype.card X)
    (he : 20*err (forced φ U h) < Fintype.card X^2) : False := by
  have hc := forced_to_exponent hinj hk₂ he
  have hkc : Nat.card K = Fintype.card K := Nat.card_eq_fintype_card
  apply KWZ.order_exclusion k J hc <;> omega

end KWZ.Stability
