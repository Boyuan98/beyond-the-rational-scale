import KWZ.Rows
import Mathlib.SetTheory.Cardinal.Finite

/-!
# An actual finite abelian group from approximate row identities
The quotient identifies representatives at Hamming distance at most 4t.
The multiplication rounds a product back to a representative.
-/
namespace KWZ.Stability
open Equiv Finset
noncomputable section

variable {X : Type*} [Fintype X] {A : X → Perm X} {t : ℕ} {U : X → Prop}

lemma via {a b c : Perm X} {d e : ℕ} (h₁ : ham a b ≤ d) (h₂ : ham b c ≤ e) :
    ham a c ≤ d + e := (ham_tri a b c).trans (Nat.add_le_add h₁ h₂)

lemma flip_dist {a b : Perm X} {d : ℕ} (h : ham a b ≤ d) : ham b a ≤ d := by
  rwa [ham_symm]

namespace Rows
abbrev Rep (A : X → Perm X) (t : ℕ) := {P : Perm X // Good A P (2*t)}

def relation (r : Rows A t U) : Setoid (Rep A t) where
  r p q := ham p.val q.val ≤ 4*t
  iseqv := by
    refine ⟨fun p => by simp, fun hp => flip_dist hp, ?_⟩
    intro p q z hp hq
    have h := via hp hq
    have hs := r.small
    have hc := p.property.close z.property (by omega)
    omega

abbrev Space (r : Rows A t U) := Quotient r.relation

variable (r : Rows A t U)

def cls (p : Perm X) (hp : Good A p (2*t)) : Space r :=
  Quotient.mk r.relation ⟨p,hp⟩

def rep (x : Space r) : Perm X := (Quotient.out x).val

lemma rep_good (x : Space r) : Good A (r.rep x) (2*t) := (Quotient.out x).property

lemma rep_cls (p : Perm X) (hp : Good A p (2*t)) : ham (r.rep (r.cls p hp)) p ≤ 4*t :=
  Quotient.exact (Quotient.out_eq (r.cls p hp))

lemma eq_of_close {x y : Space r} (h : ham (r.rep x) (r.rep y) ≤ 32*t) :
    x = y := by
  have hs := r.small
  have hc := (r.rep_good x).close (r.rep_good y) (by omega)
  have hh : r.relation.r (Quotient.out x) (Quotient.out y) := by
    change ham (r.rep x) (r.rep y) ≤ 4*t
    omega
  exact (Quotient.out_eq x).symm.trans ((Quotient.sound hh).trans (Quotient.out_eq y))

lemma eq_via {x y : Space r} (p : Perm X) (h : ham (r.rep x) p ≤ 16*t)
    (g : ham (r.rep y) p ≤ 16*t) : x = y :=
  r.eq_of_close ((via h (flip_dist g)).trans (by omega))

def rounded (x y : Space r) : Rep A t :=
  let h := r.rounding (((r.rep_good x).mul (r.rep_good y)).mono (by omega))
  ⟨h.choose,h.choose_spec.1⟩

instance : One (Space r) := ⟨r.cls 1 (Good.one A (2*t))⟩
instance : Inv (Space r) := ⟨fun x => r.cls (r.rep x)⁻¹ (r.rep_good x).inv⟩
instance : Mul (Space r) :=
  ⟨fun x y => r.cls (r.rounded x y).val (r.rounded x y).property⟩

lemma rep_one : ham (r.rep 1) 1 ≤ 4*t := r.rep_cls _ _
lemma rep_inv (x : Space r) : ham (r.rep x⁻¹) (r.rep x)⁻¹ ≤ 4*t := r.rep_cls _ _

lemma rep_mul (x y : Space r) : ham (r.rep (x*y)) (r.rep x * r.rep y) ≤ 8*t := by
  have h := r.rounding (((r.rep_good x).mul (r.rep_good y)).mono (by omega))
  have h1 : ham (r.rep (x*y)) (r.rounded x y).val ≤ 4*t := r.rep_cls _ _
  have h2 : ham (r.rounded x y).val (r.rep x * r.rep y) ≤ 4*t := h.choose_spec.2
  exact (via h1 h2).trans (by omega)

lemma space_assoc (x y z : Space r) : (x*y)*z = x*(y*z) := by
  apply r.eq_via ((r.rep x * r.rep y) * r.rep z)
  · have h : ham (r.rep (x*y) * r.rep z) ((r.rep x * r.rep y) * r.rep z) ≤ 8*t := by
      rw [ham_right]; exact r.rep_mul x y
    exact (via (r.rep_mul (x*y) z) h).trans (by omega)
  · rw [mul_assoc (r.rep x)]
    have h : ham (r.rep x * r.rep (y*z)) (r.rep x * (r.rep y * r.rep z)) ≤ 8*t := by
      rw [ham_left]; exact r.rep_mul y z
    exact (via (r.rep_mul x (y*z)) h).trans (by omega)

lemma space_comm (x y : Space r) : x*y = y*x := by
  have hs := r.small
  have h := (r.rep_good y).almost_commute (r.rep_good x) (by omega)
  apply r.eq_via (r.rep x * r.rep y)
  · exact (r.rep_mul x y).trans (by omega)
  · exact (via (r.rep_mul y x) h).trans (by omega)

lemma space_one_mul (x : Space r) : 1*x = x := by
  apply r.eq_of_close
  have h : ham (r.rep 1 * r.rep x) (r.rep x) ≤ 4*t := by
    simpa using (show ham (r.rep 1 * r.rep x) (1 * r.rep x) ≤ 4*t by
      rw [ham_right]; exact r.rep_one)
  exact (via (r.rep_mul 1 x) h).trans (by omega)

lemma space_cancel (x : Space r) : x⁻¹*x = 1 := by
  apply r.eq_via (1 : Perm X)
  · have h : ham (r.rep x⁻¹ * r.rep x) 1 ≤ 4*t := by
      simpa using (show ham (r.rep x⁻¹ * r.rep x) ((r.rep x)⁻¹ * r.rep x) ≤ 4*t by
        rw [ham_right]; exact r.rep_inv x)
    exact (via (r.rep_mul x⁻¹ x) h).trans (by omega)
  · exact r.rep_one.trans (by omega)

instance : CommGroup (Space r) where
  mul_assoc := r.space_assoc
  one_mul := r.space_one_mul
  mul_one := fun a => (r.space_comm a 1).trans (r.space_one_mul a)
  inv_mul_cancel := r.space_cancel
  mul_comm := r.space_comm

open scoped Classical in
def tag (x : X) : Space r :=
  if h : U x then r.cls (A x) ((r.good _ h).mono (by omega)) else 1

lemma rep_tag {x : X} (h : U x) : ham (r.rep (r.tag x)) (A x) ≤ 4*t := by
  rw [tag, dif_pos h]
  exact r.rep_cls _ _

lemma tag_injective {a b : X} (ha : U a) (hb : U b) (he : r.tag a = r.tag b) : a = b := by
  have hp := r.rep_tag ha
  rw [he] at hp
  have h := via (flip_dist hp) (r.rep_tag hb)
  have hs := r.small
  have h' := (r.good a ha).close (r.good b hb) (by omega)
  exact r.separated a b ha hb (h'.trans (by omega))

lemma tag_mul {a b : X} (ha : U a) (hb : U b) (hc : U (A a b))
    (h : ham (A a * A b) (A (A a b)) ≤ t) : r.tag a * r.tag b = r.tag (A a b) := by
  have hu := (ham_mul _ _ _ _).trans (Nat.add_le_add (r.rep_tag ha) (r.rep_tag hb))
  have hv := via (r.rep_mul _ _) hu
  apply r.eq_of_close
  exact (via (via hv h) (flip_dist (r.rep_tag hc))).trans (by omega)

lemma lower_card : Fintype.card X ≤ Nat.card (Space r) + t := by
  classical
  letI : Fintype (Space r) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card]
  exact (inj_count (p := U) r.tag (fun _ _ => r.tag_injective)).trans
    (Nat.add_le_add_left r.many _)

lemma upper_card : Nat.card (Space r) * Fintype.card X ≤
    Fintype.card X * Fintype.card X + Nat.card (Space r) * (2*t) := by
  classical
  letI : Fintype (Space r) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card]
  refine packing (fun k x => ham (r.rep k * A x) (A (r.rep k x)) ≤ 2*t)
    (fun k x => r.rep k x) _ (fun k => (r.rep_good k).act) ?_
  intro x a b ha hb he
  change r.rep a x = r.rep b x at he
  rw [← he] at hb
  have h := via ha (flip_dist hb)
  rw [ham_right] at h
  exact r.eq_of_close (h.trans (by omega))

end Rows
end
end KWZ.Stability
