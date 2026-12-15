import KWZ.Variance
import KWZ.Neighborhood
import KWZ.Finish
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Ordered-pair incidence accounting
Instead of the three error terms of (11), subtract the guaranteed
incidences of good pairs from the total second moment.
-/

namespace KWZ.Stability
open Equiv Finset SimpleGraph
open scoped Classical
noncomputable section
variable {X K : Type*} [Fintype X] [AddCommGroup K]

def common (G : SimpleGraph X) (w : X) (p : X × X) : Prop :=
  G.Adj w p.1 ∧ G.Adj w p.2

def coCount (G : SimpleGraph X) (p : X × X) : ℕ :=
  ∑ w, cost (¬ common G w p)

def dual (G : SimpleGraph X) (T : X → Perm X) (p : X × X) : Prop :=
  3 ≤ coCount G p ∧
  (∀ w, common G w p → G.Adj w (T p.1 p.2)) ∧
  ∃ a b, common G a p ∧ common G b p ∧
    ∀ v, G.Adj a v → G.Adj b v → v = p.1 ∨ v = p.2 ∨ v = T p.1 p.2

def seen (G : SimpleGraph X) (φ : X → K) (U : X → Prop) (w : X) (p : X × X) : Prop :=
  ∃ v, G.Adj w v ∧ U v ∧ φ v = 2 • φ p.2 - φ p.1

def matched (G : SimpleGraph X) (T : X → Perm X) (φ : X → K) (U : X → Prop) (h : K)
    (p : X × X) : Prop :=
  dual G T p ∧ tripleLaw φ U T h p

variable (G : SimpleGraph X) [DecidableRel G.Adj]

def localErr (w : X) (P : X × X → Prop) :=
  err (fun z : G.neighborSet w × G.neighborSet w => P (z.1.val, z.2.val))

lemma localErr_le (w : X) (P : X × X → Prop) : localErr G w P ≤ G.degree w ^ 2 := by
  unfold localErr
  apply le_trans (err_le_card _)
  rw [Fintype.card_prod, card_neighborSet_eq_degree,sq]

lemma localErr_compl (w : X) (P : X × X → Prop) :
    localErr G w P + localErr G w (fun p => ¬P p) = G.degree w ^ 2 := by
  unfold localErr
  rw [err_compl,Fintype.card_prod,card_neighborSet_eq_degree,sq]

lemma neighbor_sum (w : X) (f : X → ℕ) :
    (∑ x : G.neighborSet w, f x.val) = ∑ x, if G.Adj w x then f x else 0 := by
  rw [← sum_filter]
  exact (Finset.sum_subtype (p := fun x => x ∈ G.neighborSet w)
    (univ.filter (G.Adj w)) (by simp) f).symm

lemma localErr_eq (w : X) (P : X × X → Prop) :
    localErr G w P = err (fun p => common G w p → P p) := by
  rw [localErr,err,err,Fintype.sum_prod_type,Fintype.sum_prod_type]
  rw [neighbor_sum G w (fun x => ∑ y : G.neighborSet w, cost (P (x,y.val)))]
  apply sum_congr rfl
  intro x _
  rw [neighbor_sum G w (fun y => cost (P (x,y)))]
  by_cases hx : G.Adj w x
  · rw [if_pos hx]
    apply sum_congr rfl
    intro y _
    by_cases hy : G.Adj w y <;> simp [common,cost,hx,hy]
  · simp [common,cost,hx]

lemma cost_yes {p : Prop} (hp : p) : cost p = 0 := if_pos hp
lemma cost_no {p : Prop} (hp : ¬ p) : cost p = 1 := if_neg hp

def degrees (w : X) := G.degree w

lemma local_sum (P : X × X → Prop) (hp : ∀ z, P z → 3 ≤ coCount G z) :
    3*(Fintype.card X)^2 + ∑ w, localErr G w P ≤ mass (degrees G) + 3*err P := by
  have h (z : X × X) : 3 ≤ (∑ w, cost (common G w z → ¬ P z)) + 3*cost (P z) := by
    by_cases hz : P z
    · have he (w : X) : (common G w z → ¬ P z) = (¬common G w z) := by simp [hz]
      simp_rw [he,cost_yes hz,mul_zero,add_zero]
      exact hp z hz
    · rw [cost_no hz,mul_one]
      omega
  have h' := sum_le_sum (s := univ) (fun z _ => h z)
  rw [sum_const,card_univ,Fintype.card_prod,smul_eq_mul,sum_add_distrib,
    ← mul_sum,sum_comm] at h'
  have h₁ : (∑ w, localErr G w (fun p => ¬ P p)) + 3*err P ≥
      Fintype.card X * Fintype.card X * 3 := by
    simp only [localErr_eq,err]
    exact h'
  have h₂ := sum_congr (s₁ := univ) rfl (fun w _ => localErr_compl G w P)
  rw [sum_add_distrib] at h₂
  unfold mass degrees
  nlinarith only [h₁,h₂]

lemma charge (P R : X × X → Prop) (Q : X → X × X → Prop)
    (h : ∀ z, P z → (∀ w, common G w z → Q w z) → R z) :
    err R ≤ err P + ∑ w, localErr G w (Q w) := by
  simp only [localErr_eq,err]
  rw [sum_comm (s := univ) (t := univ) (f := fun w z => cost (common G w z → Q w z)),
    ← sum_add_distrib]
  apply sum_le_sum
  intro z _
  by_cases hr : R z
  · rw [cost_yes hr]; exact Nat.zero_le _
  rw [cost_no hr]
  by_cases hp : P z
  · have ht : ¬ (∀ w, common G w z → Q w z) := fun hc => hr (h z hp hc)
    push Not at ht
    obtain ⟨w,hw,hq⟩ := ht
    have he := single_le_sum (f := fun v => cost (common G v z → Q v z))
      (fun _ _ => Nat.zero_le _) (mem_univ w)
    dsimp only at he
    rw [cost_no (show ¬ (common G w z → Q w z) by tauto)] at he
    omega
  · rw [cost_no hp]; omega

variable {φ : X → K} {U : X → Prop} {h : K} {T : X → Perm X}

lemma force_budget (hi : Set.InjOn φ {x | U x}) :
    err (forced φ U h) ≤ err (matched G T φ U h) +
      ∑ w, localErr G w (seen G φ U w) := by
  apply charge
  intro p hp hs
  obtain ⟨⟨_,_,a,b,ha,hb,hd⟩,hx,hy,_,_,hz⟩ := hp
  obtain ⟨v,hv,hU,he⟩ := hs a ha
  obtain ⟨v',hv',hU',he'⟩ := hs b hb
  have hvv : v = v' := hi hU hU' (he.trans he'.symm)
  subst v'
  exact forced_of_dual G hx hy hz hd ⟨v,hv,hv',he⟩

lemma center_good [Finite K] (w : X) (hi : Set.InjOn φ {x | U x})
    (hn : 1000000 ≤ Fintype.card X) (hd : typical (Fintype.card X) (G.degree w))
    (he : 4000000 * localErr G w (matched G T φ U h) ≤ (G.degree w)^2) :
    (∃ J : AddSubgroup K, 5*Fintype.card X < 2*Nat.card J^2 ∧
      2*Nat.card J^2 < 7*Fintype.card X) ∧
      1000 * localErr G w (seen G φ U w) ≤ 8*(G.degree w)^2 := by
  let ψ : G.neighborSet w → K := fun x => φ x.val
  let V : G.neighborSet w → Prop := fun x => U x.val
  have hin : Set.InjOn ψ {x | V x} := by
    intro x hx y hy hh
    exact Subtype.ext (hi hx hy hh)
  have he' : err (Local.covered ψ V h) ≤ localErr G w (matched G T φ U h) := by
    apply err_mono
    intro z hz
    have hm := hz.1.2.1 w (show common G w (z.1.val,z.2.val) from ⟨z.1.property,z.2.property⟩)
    exact ⟨hz.2.1,hz.2.2.1,⟨⟨_,hm⟩,hz.2.2.2.1,hz.2.2.2.2.2⟩⟩
  have hr := Local.neighborhood hin hn
    (by rw [card_neighborSet_eq_degree]; exact hd)
    (h := h) (by rw [card_neighborSet_eq_degree]; exact (Nat.mul_le_mul_left _ he').trans he)
  rw [card_neighborSet_eq_degree] at hr
  refine ⟨hr.1,le_trans (Nat.mul_le_mul_left _ (err_mono ?_)) hr.2⟩
  rintro z ⟨y,hy,hφ⟩
  exact ⟨y,y.property,hy,hφ⟩

end
end KWZ.Stability
