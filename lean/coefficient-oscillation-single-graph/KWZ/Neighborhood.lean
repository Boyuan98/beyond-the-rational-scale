import KWZ.Coset

/-! A neighbourhood may contain unrepresented vertices. Remove them at quantified cost. -/
namespace KWZ.Stability
open Finset
open scoped Classical
noncomputable section
variable {X Y K : Type*} [Fintype X] [Fintype Y] [AddCommGroup K]

lemma pullback {p : X → Prop} {q : Y → Prop} (f : X → Y) (hf : Function.Injective f)
    (h : ∀ x, q (f x) → p x) : err p ≤ err q := by
  have he := hits_le (p := fun x => ¬p x) (q := fun y => ¬q y) f
    (fun _ _ _ _ he => hf he) (fun x => mt (h x))
  simpa only [not_not] using he

lemma pushforward {p : X → Prop} {q : Y → Prop} (f : X → Y) (hf : Function.Injective f)
    (h : ∀ x, p x → q (f x)) : err q + Fintype.card X ≤ err p + Fintype.card Y := by
  have he := hits_le (p := p) (q := q) f (fun _ _ _ _ he => hf he) h
  have h₁ := err_compl p
  have h₂ := err_compl q
  omega

namespace Local
variable {U : X → Prop} {φ : X → K} {h : K}

def covered (φ : X → K) (U : X → Prop) (h : K) (p : X × X) : Prop :=
  U p.1 ∧ U p.2 ∧ ∃ z, U z ∧ φ z = h - φ p.1 - φ p.2

def visible (φ : X → K) (U : X → Prop) (p : X × X) : Prop :=
  ∃ z, U z ∧ φ z = 2 • φ p.2 - φ p.1

lemma represented_size (U : X → Prop) :
    Fintype.card {x // U x} + err U = Fintype.card X := by
  rw [Fintype.card_subtype, ← hits_eq U, add_comm]
  exact err_compl U

def restrictPairs (U : X → Prop) (p : {x // U x} × {x // U x}) : X × X :=
  (p.1.val, p.2.val)

omit [Fintype X] in
lemma restrict_inj (U : X → Prop) : Function.Injective (restrictPairs U) := by
  intro a b he
  exact Prod.ext (Subtype.ext (congrArg Prod.fst he)) (Subtype.ext (congrArg Prod.snd he))

lemma window {d m n t j : ℕ} (hs : 1000*t ≤ d)
    (hd : 29*n ≤ 10*d^2 ∧ 10*d^2 ≤ 31*n) (hn : 0 < n)
    (hm : m ≤ d) (hmt : d ≤ m+t) (hj : m ≤ j+t) (hj' : j ≤ m+3*t) :
    5*n < 2*j^2 ∧ 2*j^2 < 7*n := by
  have h1 : 998*d ≤ 1000*j := by omega
  have h2 : 1000*j ≤ 1003*d := by omega
  constructor
  · nlinarith only [Nat.pow_le_pow_left h1 2,hd.1,hn]
  · nlinarith only [Nat.pow_le_pow_left h2 2,hd.2,hn]

theorem neighborhood [Finite K] {n : ℕ}
    (hi : Set.InjOn φ {x | U x}) (hn : 1000000 ≤ n)
    (hd : 29*n ≤ 10*(Fintype.card X)^2 ∧ 10*(Fintype.card X)^2 ≤ 31*n)
    (he : 4000000 * err (covered φ U h) ≤ (Fintype.card X)^2) :
    (∃ J : AddSubgroup K, 5*n < 2*Nat.card J^2 ∧ 2*Nat.card J^2 < 7*n) ∧
    1000 * err (visible φ U) ≤ 8*(Fintype.card X)^2 := by
  let d := Fintype.card X
  let m := Fintype.card {x // U x}
  let t := d / 1000
  have h1000 : 1000 ≤ d := by
    by_contra! h'
    have hu := Nat.pow_le_pow_left h'.le 2
    change 29*n ≤ 10*d^2 ∧ 10*d^2 ≤ 31*n at hd
    omega
  have ht : 1000*t ≤ d := by unfold t; omega
  have ht' : d ≤ 2000*t := by unfold t; omega
  have hh : err (covered φ U h) ≤ t^2 := by
    change 4000000 * err (covered φ U h) ≤ d^2 at he
    nlinarith only [he, Nat.pow_le_pow_left ht' 2]
  have hu : err U ≤ t := by
    have he' := err_mono (p := covered φ U h) (q := fun z : X × X => U z.1)
      (fun x hx => hx.1)
    rw [err_fst] at he'
    have ht0 : t ≤ d := by omega
    have ht1 : err U * d ≤ t * d :=
      (he'.trans hh).trans (by rw [sq]; exact Nat.mul_le_mul_left _ ht0)
    exact Nat.le_of_mul_le_mul_right ht1 (by omega)
  have hm : m + err U = d := represented_size U
  let ψ : {x // U x} → K := fun x => φ x.val
  have hψ : Function.Injective ψ := fun a b heq =>
    Subtype.ext (hi a.property b.property heq)
  have he' : err (closureTest ψ h) ≤ t^2 := by
    apply le_trans (pullback _ (restrict_inj U) ?_) hh
    rintro x ⟨_,_,z,hz,hz'⟩
    exact ⟨⟨z,hz⟩,hz'⟩
  have hmt : 6*t < m := by omega
  obtain ⟨J,hJ,hJ',_,hR⟩ := coset_recovery hψ hmt he'
  refine ⟨⟨J,window ht hd (by omega) (by omega) (by omega) hJ hJ'⟩,?_⟩
  have hb : err (visible φ U) + m*m ≤ err (reflectionTest ψ) + d*d := by
    change _ + Fintype.card {x // U x} * Fintype.card {x // U x} ≤
      _ + Fintype.card X * Fintype.card X
    rw [← Fintype.card_prod,← Fintype.card_prod]
    apply pushforward _ (restrict_inj U)
    rintro z ⟨y,hy⟩
    exact ⟨y.val,y.property,hy⟩
  change err (reflectionTest ψ) ≤ 6*t*m at hR
  have hdm : d ≤ m + t := by omega
  have hmd : m ≤ d := by omega
  have hs : d*d ≤ m*m + t*(d+m) := by
    nlinarith only [Nat.mul_le_mul_right (d+m) hdm]
  have hf : err (visible φ U) ≤ 8*t*d := by
    nlinarith only [hb,hR,hs,Nat.mul_le_mul_left t hmd]
  change _ ≤ 8*d^2
  nlinarith only [Nat.mul_le_mul_right d ht,hf]

end Local
end
end KWZ.Stability
