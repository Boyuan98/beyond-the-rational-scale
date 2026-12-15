import KWZ.ShortOrder
import KWZ.Direct

/-!
# Retaining the affine model and its order
The graph in this file already satisfies the local regularity and sampling estimates.
-/
namespace KWZ.Stability
open SimpleGraph Equiv Finset
noncomputable section

variable {X : Type} [Fintype X] {G : SimpleGraph X} {t L : ℕ}

def zeroTriple {K : Type} [AddCommGroup K] (G : SimpleGraph X) (U : X → Prop)
    (φ : X → K) (p : X × X) : Prop :=
  U p.1 ∧ U p.2 ∧ ∃ z, U z ∧ Extract.Strong G p.1 p.2 z ∧ φ p.1 + φ p.2 + φ z = 0

def TernaryModel (G : SimpleGraph X) (L : ℕ) : Prop :=
  ∃ (K : Type) (_ : AddCommGroup K) (_ : Finite K) (U : X → Prop) (φ : X → K),
    (∀ x : K, 3 • x = 0) ∧ (∃ j, Nat.card K = peak j) ∧
    Close L (Fintype.card X) (Nat.card K) ∧
    Set.InjOn φ {x | U x} ∧ L * err U ≤ 3 * Fintype.card X ∧
    L * err (zeroTriple G U φ) ≤ 75 * Fintype.card X ^ 2

lemma ternary_of_orders {K : Type} [AddCommGroup K] [Finite K] (J : AddSubgroup K)
    (characteristic : (∀ x : K, 2 • x = 0) ∨ (∀ x : K, 3 • x = 0))
    (h1 : 2 * Nat.card K < Nat.card J ^ 2) (h2 : Nat.card J ^ 2 < 4 * Nat.card K) :
    ∀ x : K, 3 • x = 0 := by
  rcases characteristic with hc | hc
  · obtain ⟨a,ha⟩ := prime_power_card hc
    obtain ⟨b,hb⟩ := subgroup_prime_power_card J hc
    rw [ha,hb,← pow_mul,← pow_succ'] at h1
    rw [ha,hb,← pow_mul,show 4 * 2^a = 2^(a+2) by rw [pow_add,mul_comm]; rfl] at h2
    have u := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h1
    have v := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h2
    omega
  · exact hc

lemma zero_offset {K : Type} [AddCommGroup K] {φ : X → K} {U : X → Prop} {h : K}
    (ht : ∀ v : K, 3 • v = 0) (hi : Set.InjOn φ {x | U x})
    (ha : 20*err (forced φ U h) < Fintype.card X^2)
    (hc : 2*err (Extract.covered G) ≤ Fintype.card X^2) : h = 0 := by
  obtain ⟨⟨x,y⟩,hf,⟨z,hz⟩⟩ := err_some
    ((err_and (forced φ U h) (Extract.covered G)).trans_lt
      (by rw [Fintype.card_prod,← sq]; omega))
  have hne : x ≠ y := hz.1.1
  rcases reflected_alt hf.2.2 with h₂|h₃
  · have he : φ y - φ x = 0 := by
      calc
        _ = 3 • (φ y - φ x) - 2 • (φ y - φ x) := by abel
        _ = 0 := by rw [ht,h₂,sub_zero]
    exact False.elim (hne (hi hf.1 hf.2.1 (sub_eq_zero.mp he).symm))
  · exact h₃.symm.trans (ht _)

abbrev minimumL : ℕ := 10^16

theorem ternary_of_rows [DecidableRel G.Adj] {U : X → Prop} {e : X}
    (hL : minimumL ≤ L) (hLt : L*t ≤ Fintype.card X)
    (hn : 1000000 ≤ Fintype.card X) (hm : NearDegree (degrees G))
    (hd : precision * err (dual G (Extract.rows G)) ≤ (Fintype.card X)^2)
    (hc : err (Extract.covered G) ≤ t^2)
    (r : Rows (shifted (Extract.rows G) e) (3*t) U) :
    TernaryModel G L := by
  have hs : symmetryErrors (Extract.rows G) ≤ t^2 :=
    (err_mono (fun _ h => Extract.covered_symm h)).trans hc
  have ht := (Nat.mul_le_mul_right t hL).trans hLt
  norm_num [minimumL] at ht
  let K := r.K
  let φ := r.embed
  have hU := r.many
  have hinj := r.injective_on
  have hl : Fintype.card X ≤ Nat.card K + 3*t := r.lower
  have hu : Nat.card K * Fintype.card X ≤ Fintype.card X * Fintype.card X + Nat.card K * (6*t) := by
    rw [show 6*t = 2*(3*t) by omega]
    exact r.upper
  obtain ⟨h,hf'⟩ := affine_recovery (τ := Extract.rows G e) (Extract.rows_invol G) r
  have hf : err (tripleLaw φ U (Extract.rows G) h) ≤ 2 * (t^2+36*t*Fintype.card X) :=
    hf'.trans (by linarith only [hs])
  letI : Fintype K := Fintype.ofFinite K
  rw [Nat.card_eq_fintype_card] at hl hu
  obtain ⟨hk₁,hk₂⟩ := order_close (by omega : 0 < Fintype.card X) (by omega) hl hu
  have hb : precision * err (matched G (Extract.rows G) φ U h) ≤ 2*(Fintype.card X)^2 := by
    have h₁ := err_and (dual G (Extract.rows G)) (tripleLaw φ U (Extract.rows G) h)
    have hx : t^2 ≤ t*Fintype.card X := by
      rw [sq]
      exact Nat.mul_le_mul le_rfl (by omega)
    have hy := Nat.mul_le_mul_right (Fintype.card X) ht
    unfold matched precision
    unfold precision at hd
    nlinarith only [h₁,hd,hf,hx,hy,Nat.zero_le ((Fintype.card X)^2)]
  obtain ⟨w,hw,hb'⟩ := some_center (by omega) (matched G (Extract.rows G) φ U h) (G := G)
    (fun _ h' => h'.1.1) hm hb
  obtain ⟨J,hj₁,hj₂⟩ := (center_good G w hinj hn hw hb').1
  have ha := all_centers hn hinj hm hb
  have h₀ := forced_to_exponent hinj hk₂ ha
  have hkc : Nat.card K = Fintype.card K := Nat.card_eq_fintype_card
  have h₁ : 2 * Nat.card K < Nat.card J ^ 2 := by omega
  have h₂ : Nat.card J ^ 2 < 4 * Nat.card K := by omega
  have h₃ := ternary_of_orders J h₀ h₁ h₂
  have hx : t^2 ≤ t*Fintype.card X := by
    rw [sq]
    exact Nat.mul_le_mul le_rfl (by omega)
  have hd' : 2 * err (Extract.covered G) ≤ Fintype.card X^2 := by
    nlinarith only [hc,hx,Nat.mul_le_mul_right (Fintype.card X) (show 2*t ≤ Fintype.card X by omega)]
  have hz := zero_offset h₃ hinj ha hd'
  subst h
  refine ⟨K,inferInstance,inferInstance,U,φ,h₃,odd_order J h₀ h₁ h₂,?_,hinj,?_,?_⟩
  · rw [hkc]
    exact close_by_packing (by omega) hLt hl hu ⟨hk₁,hk₂⟩
  · exact (Nat.mul_le_mul_left L hU).trans (by linarith only [hLt])
  · have hcount := (err_and (Extract.covered G) (tripleLaw φ U (Extract.rows G) 0)).trans
      (Nat.add_le_add hc hf)
    have hbound : err (zeroTriple G U φ) ≤ 75*t*Fintype.card X := by
      apply le_trans (err_mono ?_) (hcount.trans (by nlinarith only [hx]))
      rintro ⟨x,y⟩ ⟨⟨z,hz⟩,ha',hb',hc',_,hv⟩
      have hw : Extract.rows G x y = z := hz.row
      change U (Extract.rows G x y) at hc'
      change φ (Extract.rows G x y) = 0 - φ x - φ y at hv
      rw [hw] at hc' hv
      refine ⟨ha',hb',z,hc',?_⟩
      exact ⟨hz,by change φ x + φ y + φ z = 0;rw [hv];abel⟩
    exact (Nat.mul_le_mul_left L hbound).trans
      (by linarith only [Nat.mul_le_mul_right (Fintype.card X) hLt])

end
end KWZ.Stability
