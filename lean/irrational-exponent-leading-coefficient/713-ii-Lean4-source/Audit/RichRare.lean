module

public import Audit.RichPeel
public import Audit.RichLoop
public import Audit.LoopBound

/-! Both types of prescribed label now have relative mass at most 1/R. The vertex count includes the two sides as distinct copies. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Rich
open Finset SimpleGraph Cubic
open scoped Classical
variable {W : Type*} {T : Finset (Tri W)} {S : Finset (Pair W)} {M d k R m n : ℕ}

theorem rare (h : Groups T M d) (hd : Dense T k) (hr : 0<R) (hk : 20*R≤k)
    (hs : S ⊆ pairs T)
    (hc : ∀ b, Peel.regular (loc b) (cost T) (pairs T) S (floorDeg M R k)) :
    Darts.Rare (table T) S 3 (1/R) := by
  have hp : 0<k := by omega
  refine ⟨?_,?_,?_,?_⟩
  · intro e _
    simp [table]
  · intro b q _
    exact_mod_cast (Pairing.two q.1 q.2).trans (show 2≤3 by decide)
  · intro b q hq x
    rw [degree_eq]
    apply paid hr hp
    rw [mul_comm _ (k:ℝ)]
    apply (mul_le_mul_of_nonneg_right (label_bound h hd hs b q x) (Nat.cast_nonneg R : (0:ℝ) ≤ R)).trans
    exact (div_le_iff₀ (Nat.cast_pos.mpr hp : (0:ℝ)<k)).mp (hc b q hq).1
  · intro b q hq x
    rw [degree_eq]
    apply paid hr hp
    rw [mul_comm _ (k:ℝ)]
    have hh := (hc b q hq).2
    have hn : 0 ≤ Peel.degree (loc b) (cost T) S q :=
      sum_nonneg (fun _ _ => nonneg T _)
    have hk' : 20*(R:ℝ) ≤ k := by exact_mod_cast hk
    calc
      _ ≤ 2*Peel.degree (loc b) (cost T) (pairs T) q * R :=
        mul_le_mul_of_nonneg_right (next_bound hd hs b q x) (Nat.cast_nonneg R)
      _ ≤ 2*(10*Peel.degree (loc b) (cost T) S q) * R :=
        mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg R)
      _ = Peel.degree (loc b) (cost T) S q * (20*R) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hk' hn

theorem walk [Fintype W] (h : Groups T M d) (hd : Dense T k) (hr : 0<R) (hk : 20*R≤k)
    (ht : 0<T.card) (hc : 10*M^3*R ≤ T.card*k)
    (hp : ∀ e ∈ pairs T, Disjoint (tags (loc false e)) (tags (loc true e)))
    (hw : Pairing.Ready m (1/R) ((M:ℝ)^2)) :
    ∃ S ⊆ clean T, Darts.Loop (table T) S (2*(m+1)) := by
  obtain ⟨S,hs,hne,hreg⟩ := weighted_core h hd (by omega) ht hc
  have ha : S ⊆ pairs T := hs.trans (filter_subset _ _)
  have hv : Darts.Valid (table T) S :=
    ⟨fun _ he => positive (ha he),fun _ he => hp _ (ha he)⟩
  have he : (Fintype.card (Darts.Vert (table T) S):ℝ) ≤ 2*M^2 := by
    rw [Darts.support_size,Nat.cast_add,two_mul]
    have hh (b : Bool) (δ : DecidableEq (W × W)) :
        ((@image _ _ δ (loc b) S).card:ℝ) ≤ (M:ℝ)^2 := by exact_mod_cast states h ha b δ
    exact add_le_add (hh true _) (hh false _)
  exact ⟨S,hs,Darts.loop (table T) S hv (rare h hd hr hk ha hreg) hne
    (by norm_num) (by positivity) _ (hw _ he)⟩

end Turaudit.Rich
