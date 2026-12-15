import KWZ.Aggregate
import KWZ.Main

/-!
# Finite endgame at an even power of three
The graph-theoretic derivation of the certificate is in KWZ.Prepared.
KWZ.Threshold discharges every remaining hypothesis for the fixed graph.
-/
namespace KWZ.Stability
open Equiv Finset SimpleGraph
noncomputable section
variable {X I : Type} [Fintype X] [Fintype I]
  {G : SimpleGraph X} [DecidableRel G.Adj] {T : X → Perm X} {W : I → Perm X}
  {k u t : ℕ}

abbrev stretch : ℕ := 1000000000000000000

theorem finite_obstruction (ho : Fintype.card X = trough k)
    (hn : 1000000 ≤ Fintype.card X) (hm : NearDegree (degrees G))
    (hd : precision * err (dual G T) ≤ (Fintype.card X)^2)
    (hi : ∀ x y, T x (T x y) = y) (hnI : 0 < Fintype.card I)
    (ht : stretch*t ≤ Fintype.card X) (hut : u ≤ t)
    (hscale : 9*u*(Fintype.card X)^2 ≤ t^3) (hs : symmetryErrors T ≤ u^2)
    (he : err (experiment T W) ≤ Fintype.card I * (Fintype.card X * (u+1) * u^2)) :
    False := by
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
  exact even_finish k J ho hinj hk₁ hk₂ hj₁ hj₂ (all_centers hn hinj hm hb)

/-- This is a tolerance for the tests, not a claimed coefficient gap. -/
abbrev denom : ℕ := 10^60
abbrev tests : ℕ := (2*denom)^3

theorem choose_scales {n : ℕ} (hn : 2*denom ≤ n) :
    ∃ u t : ℕ, stretch*t ≤ n ∧ u ≤ t ∧ 9*u*n^2 ≤ t^3 ∧
      n^2 ≤ tests*u^2 ∧ n^4 ≤ tests*(n*(u+1)*u^2) := by
  let t := n / stretch
  let u := n / denom
  have ht : stretch*t ≤ n := Nat.mul_div_le n _
  have hu : denom*u ≤ n := Nat.mul_div_le n _
  have h₁ : n ≤ (2*stretch)*t := by
    norm_num [denom] at hn
    unfold t stretch
    omega
  have h₂ : n ≤ (2*denom)*u := by
    norm_num [denom] at hn
    unfold u denom
    norm_num
    omega
  refine ⟨u,t,ht,?_,?_,?_,?_⟩
  · norm_num [denom,stretch] at hu h₁
    omega
  · have ha := Nat.mul_le_mul_right (n^2) hu
    have hb := Nat.pow_le_pow_left h₁ 3
    have hz := Nat.zero_le (t^3)
    norm_num [stretch,denom,mul_pow] at ha hb
    nlinarith only [ha,hb,hz]
  · have ha := Nat.pow_le_pow_left h₂ 2
    rw [mul_pow] at ha
    exact ha.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num [denom]) (by decide)))
  · have ha := Nat.pow_le_pow_left h₂ 3
    rw [mul_pow] at ha
    have hb := Nat.mul_le_mul_left n ha
    unfold tests
    nlinarith only [hb,Nat.zero_le ((2*denom)^3*n*u^2)]

abbrev Middle (X : Type) := Fin 55 → X

/-- The first and last shared inputs are the two free endpoints of the rectangle. -/
def middleWord (T : X → Perm X) (b : Middle X) : Perm X :=
  (List.ofFn (fun i : Fin 55 => T (b i))).foldl (fun p q => q*p) 1

def Prepared (G : SimpleGraph X) [DecidableRel G.Adj] : Prop :=
  NearDegree (degrees G) ∧
  ∃ T : X → Perm X, (∀ x y, T x (T x y) = y) ∧
    precision * err (dual G T) ≤ (Fintype.card X)^2 ∧
    tests * symmetryErrors T ≤ (Fintype.card X)^2 ∧
    tests * err (experiment T (middleWord T)) ≤ Fintype.card (Middle X) * (Fintype.card X)^4

theorem not_prepared (ho : Fintype.card X = trough k)
    (hn : 2*denom ≤ Fintype.card X) : ¬ Prepared G := by
  rintro ⟨hm,T,hi,hd,hs,he⟩
  obtain ⟨u,t,ht,hut,hscale,hs',he'⟩ := choose_scales hn
  have hn' : 1000000 ≤ Fintype.card X := le_trans (by norm_num [denom]) hn
  haveI : Nonempty X := Fintype.card_pos_iff.mp (by omega)
  have hp : 0 < tests := by norm_num [tests,denom]
  refine finite_obstruction (W := middleWord T) ho hn' hm hd hi
    Fintype.card_pos ht hut hscale (Nat.le_of_mul_le_mul_left (hs.trans hs') hp) ?_
  apply Nat.le_of_mul_le_mul_left _ hp
  apply he.trans
  rw [mul_left_comm tests]
  exact Nat.mul_le_mul_left _ he'

end
end KWZ.Stability
