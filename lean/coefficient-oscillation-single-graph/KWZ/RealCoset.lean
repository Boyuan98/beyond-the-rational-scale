import KWZ.Coset
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Real-valued finite coset estimate with explicit symmetric difference -/
namespace KWZ.Stability.Local
open Finset
open scoped Classical
noncomputable section
variable {X K : Type*} [Fintype X] [AddCommGroup K]

lemma real_dense {φ : X → K} (hi : Function.Injective φ) (h : K)
    {ε : ℝ} (hε : 0 ≤ ε) (he : ε < 1/36) (hn : 0 < Fintype.card X)
    (he' : (err (closureTest φ h):ℝ) ≤ ε*(Fintype.card X:ℝ)^2) :
    Dense φ h ⌊Real.sqrt ε * (Fintype.card X:ℝ)⌋₊ := by
  let t := ⌊Real.sqrt ε * (Fintype.card X:ℝ)⌋₊
  have hm : 0 < (Fintype.card X:ℝ) := by exact_mod_cast hn
  have ht : (t:ℝ) ≤ Real.sqrt ε * (Fintype.card X:ℝ) := Nat.floor_le (by positivity)
  have hr : Real.sqrt ε < 1/6 := by
    nlinarith only [Real.sq_sqrt hε,he,Real.sqrt_nonneg ε]
  have hh : 6 * (t:ℝ) < Fintype.card X := by
    nlinarith only [ht,mul_lt_mul_of_pos_right hr hm]
  refine ⟨hi,by exact_mod_cast hh,?_⟩
  have hb : err (closureTest φ h) < (t+1)^2 := by
    have hj : Real.sqrt ε * (Fintype.card X:ℝ) < (t:ℝ)+1 := Nat.lt_floor_add_one _
    have hs := pow_lt_pow_left₀ hj (by positivity) (by decide : (2:ℕ) ≠ 0)
    rw [mul_pow,Real.sq_sqrt hε] at hs
    exact_mod_cast he'.trans_lt hs
  have hu := (err_markov (closureTest φ h) t).trans_lt hb
  rw [sq] at hu
  exact Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left hu)

variable [Fintype K] [DecidableEq K]

def translate (J : AddSubgroup K) (c : K) : Finset K := univ.filter fun x => x-c ∈ J

omit [DecidableEq K] in
lemma translate_card (J : AddSubgroup K) (c : K) : #(translate J c) = Nat.card J := by
  letI := Fintype.ofFinite J
  rw [Nat.card_eq_fintype_card,← card_univ]
  symm
  apply card_bij (s := (univ : Finset J)) (fun j _ => (j:K)+c)
  · intro j _
    exact mem_filter.mpr ⟨mem_univ _,by rw [add_sub_cancel_right]; exact j.property⟩
  · intro a _ b _ he
    exact Subtype.ext (add_right_cancel he)
  · intro b hb
    exact ⟨⟨b-c,(mem_filter.mp hb).2⟩,mem_univ _,sub_add_cancel b c⟩

lemma translate_diff (A : Finset K) (J : AddSubgroup K) (c : K) :
    #(A \ translate J c) = err (fun x : A => (x:K)-c ∈ J) := by
  letI idp : DecidablePred (fun x : A => (x:K)-c ∉ J) := fun _ => Classical.propDecidable _
  have he := hits_eq (fun x : A => (x:K)-c ∉ J)
  simp only [not_not] at he
  rw [he]
  symm
  apply card_bij (fun x _ => x.val)
  · intro a ha
    exact mem_sdiff.mpr ⟨a.property,fun h => (mem_filter.mp ha).2 (mem_filter.mp h).2⟩
  · exact fun _ _ _ _ h => Subtype.ext h
  · intro b hb
    obtain ⟨ha,hb⟩ := mem_sdiff.mp hb
    exact ⟨⟨b,ha⟩,mem_filter.mpr ⟨mem_univ _,fun h => hb (mem_filter.mpr ⟨mem_univ _,h⟩)⟩,rfl⟩

theorem coset_real (A : Finset K) (ha : A.Nonempty) (h : K) {ε : ℝ}
    (hε : 0 ≤ ε) (he : ε < 1/36)
    (hb : (err (fun p : A × A => h - p.1.val - p.2.val ∈ A):ℝ) ≤ ε*(A.card:ℝ)^2) :
    ∃ (J : AddSubgroup K) (c : K),
      (1 - Real.sqrt ε) * (A.card:ℝ) ≤ Nat.card J ∧
      (Nat.card J:ℝ) ≤ (A.card:ℝ)/(1-2*Real.sqrt ε) ∧
      (↑(#(A \ translate J c) + #(translate J c \ A)):ℝ) ≤
        5 * Real.sqrt ε * (A.card:ℝ) := by
  let φ : A → K := Subtype.val
  let t := ⌊Real.sqrt ε * (A.card:ℝ)⌋₊
  have hn : 0 < A.card := card_pos.mpr ha
  have hpos : 0 < (A.card:ℝ) := by exact_mod_cast hn
  have ht : (t:ℝ) ≤ Real.sqrt ε * (A.card:ℝ) := Nat.floor_le (by positivity)
  have hclos : err (closureTest φ h) ≤ err (fun p : A × A => h - p.1.val - p.2.val ∈ A) := by
    apply err_mono
    exact fun p hp => ⟨⟨_,hp⟩,rfl⟩
  have D : Dense φ h t := by
    have hc : (err (closureTest φ h):ℝ) ≤ ε*(Fintype.card A:ℝ)^2 := by
      rw [Fintype.card_coe]
      exact (Nat.cast_le.mpr hclos).trans hb
    have hd := real_dense (φ := φ) Subtype.val_injective h hε he (by rwa [Fintype.card_coe]) hc
    rwa [Fintype.card_coe] at hd
  obtain ⟨a,ha'⟩ := D.nonempty
  let J := D.J
  let c := φ a
  have hl : A.card ≤ Nat.card J + t := by simpa only [Fintype.card_coe] using D.lower
  have hu : Nat.card J * A.card ≤ A.card * A.card + Nat.card J * (2*t) := by
    simpa only [Fintype.card_coe] using D.upper_raw
  have hv : Nat.card J ≤ A.card + 3*t := by simpa only [Fintype.card_coe] using D.upper
  have hs : #(A \ translate J c) ≤ t := by
    rw [translate_diff]
    apply (err_mono ?_).trans D.most
    exact fun x hx => D.mem_J hx ha'
  have hdiff : #(A \ translate J c) + #(translate J c \ A) ≤ 5*t := by
    have h₁ := card_sdiff_add_card_inter A (translate J c)
    have h₂ := card_sdiff_add_card_inter (translate J c) A
    rw [inter_comm,translate_card] at h₂
    omega
  refine ⟨J,c,?_,?_,?_⟩
  · have hz : (A.card:ℝ) ≤ Nat.card J + (t:ℝ) := by exact_mod_cast hl
    linarith only [hz,ht]
  · have hr : Real.sqrt ε < 1/6 := by
      nlinarith only [Real.sq_sqrt hε,he,Real.sqrt_nonneg ε]
    rw [le_div_iff₀ (by linarith only [hr])]
    apply le_of_mul_le_mul_right _ hpos
    have hu' : (Nat.card J:ℝ) * A.card ≤ (A.card:ℝ) * A.card + (Nat.card J:ℝ) * (2*t) := by
      exact_mod_cast hu
    nlinarith only [hu',mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α := ℝ) (Nat.card J))]
  · apply (Nat.cast_le.mpr hdiff).trans
    push_cast
    linarith only [ht]

end
end KWZ.Stability.Local
