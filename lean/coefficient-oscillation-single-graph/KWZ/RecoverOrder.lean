import KWZ.Threshold

/-!
# Recovering an odd power at any prescribed relative accuracy
This strengthens the simpler contradiction at even powers.
-/
namespace KWZ.Stability
open Equiv Finset SimpleGraph
noncomputable section
variable {X I : Type} [Fintype X] [Fintype I]
  {G : SimpleGraph X} [DecidableRel G.Adj] {T : X → Perm X} {W : I → Perm X}
  {u t : ℕ}

theorem odd_order {K : Type*} [AddCommGroup K] [Finite K] (J : AddSubgroup K)
    (characteristic : (∀ x : K, 2 • x = 0) ∨ (∀ x : K, 3 • x = 0))
    (h1 : 2 * Nat.card K < Nat.card J ^ 2) (h2 : Nat.card J ^ 2 < 4 * Nat.card K) :
    ∃ j, Nat.card K = peak j := by
  rcases characteristic with hc | hc
  · obtain ⟨a,ha⟩ := prime_power_card hc
    obtain ⟨b,hb⟩ := subgroup_prime_power_card J hc
    rw [ha,hb,← pow_mul,← pow_succ'] at h1
    rw [ha,hb,← pow_mul,show 4 * 2^a = 2^(a+2) by rw [pow_add,mul_comm]; rfl] at h2
    have u := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h1
    have v := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h2
    omega
  · obtain ⟨a,ha⟩ := prime_power_card hc
    obtain ⟨b,hb⟩ := subgroup_prime_power_card J hc
    rw [ha,hb,← pow_mul] at h1 h2
    have h₁ : a < b*2 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 3)).mp (by omega)
    have h₂ : b*2 < a+2 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 3)).mp (by rw [pow_add]; norm_num;omega)
    refine ⟨b-1,?_⟩
    rw [ha,peak_power,show a = 2*(b-1)+1 by omega]

def Window (n p : ℕ) := 9*n ≤ 10*p ∧ 10*p ≤ 11*n
def Close (L n p : ℕ) := Window n p ∧ L*n ≤ L*p+6*p ∧ L*p ≤ L*n+6*p

lemma close_by_packing {L n p t : ℕ} (hn : 0 < n) (ht : L*t ≤ n)
    (hl : n ≤ p + 3*t) (hu : p*n ≤ n*n+p*(6*t)) (hw : Window n p) :
    Close L n p := by
  refine ⟨hw,?_,?_⟩
  · have h := Nat.mul_le_mul_left L hl
    have hc := hw.1
    linarith only [h,ht,hc,Nat.zero_le p]
  · apply Nat.le_of_mul_le_mul_right _ hn
    have h := Nat.mul_le_mul_left L hu
    have hc := Nat.mul_le_mul_left p ht
    linarith only [h,hc]

theorem recovered_at_scale {L : ℕ} (hL : stretch ≤ L) (hLt : L*t ≤ Fintype.card X)
    (hn : 1000000 ≤ Fintype.card X) (hm : NearDegree (degrees G))
    (hd : precision * err (dual G T) ≤ (Fintype.card X)^2)
    (hi : ∀ x y, T x (T x y) = y) (hnI : 0 < Fintype.card I)
    (hut : u ≤ t)
    (hscale : 9*u*(Fintype.card X)^2 ≤ t^3) (hs : symmetryErrors T ≤ u^2)
    (he : err (experiment T W) ≤ Fintype.card I * (Fintype.card X * (u+1) * u^2)) :
    ∃ j, Close L (Fintype.card X) (peak j) := by
  have ht := (Nat.mul_le_mul_right t hL).trans hLt
  unfold stretch at ht
  obtain ⟨K,groupK,finiteK,U,φ,h,_,hinj,hl,hu,hf⟩ :=
    sample_recovery hi hnI (t := t) (by omega) hut hscale hs he
  letI : Fintype K := Fintype.ofFinite K
  rw [Nat.card_eq_fintype_card] at hl hu
  obtain ⟨hk₁,hk₂⟩ := order_close (by omega : 0 < Fintype.card X) (by omega) hl hu
  have hb : precision * err (matched G T φ U h) ≤ 2*(Fintype.card X)^2 := by
    have h₁ := err_and (dual G T) (tripleLaw φ U T h)
    have hx : u^2 ≤ t*Fintype.card X := by
      rw [sq]
      exact Nat.mul_le_mul hut (by omega)
    have hy := Nat.mul_le_mul_right (Fintype.card X) ht
    unfold matched precision
    unfold precision at hd
    nlinarith only [h₁,hd,hf,hx,hy,Nat.zero_le ((Fintype.card X)^2)]
  obtain ⟨w,hw,hb'⟩ := some_center (by omega) (matched G T φ U h) (G := G)
    (fun _ h' => h'.1.1) hm hb
  obtain ⟨J,hj₁,hj₂⟩ := (center_good G w hinj hn hw hb').1
  have h₀ := forced_to_exponent hinj hk₂ (all_centers hn hinj hm hb)
  have hkc : Nat.card K = Fintype.card K := Nat.card_eq_fintype_card
  obtain ⟨j,hj⟩ := odd_order J h₀ (by omega) (by omega)
  rw [Nat.card_eq_fintype_card] at hj
  refine ⟨j,?_⟩
  rw [← hj]
  exact close_by_packing (by omega) hLt hl hu ⟨hk₁,hk₂⟩

lemma window_unique {n i j : ℕ} (hi : Window n (peak i)) (hj : Window n (peak j)) : i = j := by
  have aux (a b : ℕ) (ha : Window n (peak a)) (hb : Window n (peak b)) : b ≤ a := by
    by_contra! hh
    have hc : peak (a+1) ≤ peak b := peak_strict.monotone hh
    rw [peak_succ] at hc
    have hp := peak_pos a
    unfold Window at ha hb
    omega
  exact Nat.le_antisymm (aux j i hj hi) (aux i j hi hj)

def nearest (n : ℕ) :=
  open scoped Classical in
  if h : ∃ j, Window n (peak j) then Classical.choose h else 0

theorem choose_nearest {L n : ℕ} (h : ∃ j, Close L n (peak j)) :
    Close L n (peak (nearest n)) := by
  obtain ⟨j,hj⟩ := h
  have hx : ∃ i, Window n (peak i) := ⟨j,hj.1⟩
  rw [nearest,dif_pos hx,window_unique (Classical.choose_spec hx) hj.1]
  exact hj

end
end KWZ.Stability
