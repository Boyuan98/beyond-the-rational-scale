import KWZ.Incidence
import KWZ.Sample

/-! Combining the finite group and neighbourhood arguments at one even order. -/
namespace KWZ.Stability
open Equiv Finset SimpleGraph
noncomputable section
variable {X K : Type*} [Fintype X] [AddCommGroup K]
  {G : SimpleGraph X} [DecidableRel G.Adj]
  {T : X → Perm X} {φ : X → K} {U : X → Prop} {h : K}

lemma pair_budget {P : X × X → Prop} (hp : ∀ z, P z → 3 ≤ coCount G z)
    (hm : NearDegree (degrees G)) (he : precision*err P ≤ 2*(Fintype.card X)^2) :
    precision * (∑ w, localErr G w P) ≤ 7*(Fintype.card X)^2 := by
  have hb := Nat.mul_le_mul_left precision (local_sum G P hp)
  have hu := hm.upper
  unfold precision at *
  nlinarith only [hb,hu,he]

lemma some_center (hn : 0 < Fintype.card X) (P : X × X → Prop)
    (hp : ∀ z, P z → 3 ≤ coCount G z)
    (hm : NearDegree (degrees G)) (he : precision*err P ≤ 2*(Fintype.card X)^2) :
    ∃ w, typical (Fintype.card X) (G.degree w) ∧
      4000000 * localErr G w P ≤ (G.degree w)^2 := by
  by_contra! hbad
  let n := Fintype.card X
  have h (x : X) : (degrees G x)^2 ≤ outMass n (degrees G x) + 4000000*localErr G x P := by
    unfold degrees outMass
    split
    · rename_i hw
      exact le_trans (hbad x hw).le (Nat.le_add_left _ _)
    · exact Nat.le_add_right _ _
  have hb := sum_le_sum (s := univ) (fun x _ => h x)
  rw [sum_add_distrib, ← mul_sum] at hb
  have h₁ := hm.outside hn
  have h₂ := pair_budget hp hm he
  have h₃ := local_sum G P hp
  have h₄ : 0 < (Fintype.card X)^2 := by positivity
  unfold n at hb
  unfold mass at h₃
  unfold precision at he h₁ h₂
  linarith only [hb,h₁,h₂,h₃,h₄,he,Nat.zero_le (∑ w,localErr G w P)]

variable [Finite K]

lemma all_centers (hn : 1000000 ≤ Fintype.card X) (hi : Set.InjOn φ {x | U x})
    (hm : NearDegree (degrees G))
    (he : precision * err (matched G T φ U h) ≤ 2*(Fintype.card X)^2) :
    20*err (forced φ U h) < (Fintype.card X)^2 := by
  let P := matched G T φ U h
  let C := fun w => localErr G w (seen G φ U w)
  let B := fun w => localErr G w P
  let n := Fintype.card X
  have hpoint (w : X) : 1000 * C w ≤ 8*(degrees G w)^2 +
      1000*outMass n (degrees G w) + 4000000000*B w := by
    have hu : C w ≤ (degrees G w)^2 := localErr_le _ _ _
    have h₀ : 0 ≤ (degrees G w)^2 := Nat.zero_le _
    by_cases hd : typical n (degrees G w)
    · by_cases hb : 4000000*B w ≤ (degrees G w)^2
      · have h' : 1000*C w ≤ 8*(degrees G w)^2 := (center_good G w hi hn hd hb).2
        omega
      · omega
    · rw [outMass,if_neg hd]
      omega
  have hc := sum_le_sum (s := univ) (fun w _ => hpoint w)
  rw [← mul_sum,sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum] at hc
  have h₁ := hm.outside (by omega)
  have h₂ := pair_budget (G := G) (P := P) (fun _ hz => hz.1.1) hm he
  have h₃ := force_budget (T := T) (h := h) G hi
  have h₄ := hm.upper
  have h₅ : 0 < (Fintype.card X)^2 := by
    have : 0 < Fintype.card X := by omega
    positivity
  unfold B C n P at hc
  unfold P at h₂
  unfold mass at h₄
  unfold precision at he h₁ h₂ h₄
  linarith only [hc,h₁,h₂,h₃,h₄,h₅,he]

lemma order_close {n M t : ℕ} (hn : 0 < n) (ht : 1000*t ≤ n)
    (hl : n ≤ M + 3*t) (hu : M*n ≤ n*n + M*(6*t)) :
    9*n ≤ 10*M ∧ 10*M ≤ 11*n := by
  constructor
  · omega
  · apply Nat.le_of_mul_le_mul_right _ hn
    nlinarith only [hu,Nat.mul_le_mul_left M ht,Nat.zero_le (n*n)]

end
end KWZ.Stability
