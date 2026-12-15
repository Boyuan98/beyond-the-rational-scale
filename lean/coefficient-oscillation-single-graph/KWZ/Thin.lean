import KWZ.Main
import Mathlib.Data.Nat.Sqrt

/-!
# Truncating overshoots on the even powers
A purely arithmetic window with a matching lower and upper bar suffices.
The upper bar is obtained by deleting edges, with no general extremal upper bound.
-/
namespace KWZ.Thin
open SimpleGraph Finset Filter
noncomputable section
variable {V : Type*} {H : SimpleGraph V}

def Realized (H : SimpleGraph V) (n m : ℕ) : Prop :=
  ∃ G : SimpleGraph (Fin n), ∃ _ : DecidableRel G.Adj, H.Free G ∧ #G.edgeFinset = m

lemma realized_iff (h : H ≠ ⊥) (n m : ℕ) : Realized H n m ↔ m ≤ extremalNumber n H := by
  classical
  constructor
  · rintro ⟨G,inst,hg,rfl⟩
    simpa only [Fintype.card_fin] using card_edgeFinset_le_extremalNumber hg
  · intro hm
    obtain ⟨G,inst,hg⟩ := exists_isExtremal_free (V := Fin n) h
    have hu := card_edgeFinset_of_isExtremal_free hg
    rw [Fintype.card_fin] at hu
    obtain ⟨s,hs,hc⟩ := exists_subset_card_eq (Nat.sub_le (#G.edgeFinset) m)
    refine ⟨G.deleteEdges s,inferInstance,fun ht => hg.prop (ht.mono_right (G.deleteEdges_le _)),?_⟩
    rw [edgeFinset_deleteEdges,card_sdiff_of_subset hs,hc]
    omega

def Window (d n m : ℕ) : Prop :=
  3*d*n^3 < 4*d*m^2 + n^3 ∧ 4*m^2 ≤ 3*n^3

def cap (n : ℕ) : ℕ := Nat.sqrt (3*n^3/4)

lemma cap_window {n d : ℕ} (hd : 0 < d) (hn : 8*d ≤ n) : Window d n (cap n) := by
  let c := cap n
  have hc : 4*c^2 ≤ 3*n^3 := by
    have hh := Nat.sqrt_le' (3*n^3/4)
    rw [Nat.le_div_iff_mul_le (by norm_num : 0 < (4:ℕ))] at hh
    rwa [mul_comm]
  have hs : 3*n^3 < 4*(c+1)^2 := by
    have hh : 3*n^3/4 < (c+1)^2 := Nat.lt_succ_sqrt' _
    rw [Nat.div_lt_iff_lt_mul (by norm_num : 0 < (4:ℕ))] at hh
    rwa [mul_comm 4]
  have hn' : 1 ≤ n := by omega
  have hcc : c < n^2 := by
    by_contra! h
    have ha := Nat.pow_le_pow_left h 2
    have hb := Nat.mul_le_mul_right (n^3) hn'
    have hz : 0 < n^3 := by positivity
    nlinarith only [ha,hb,hc,hz]
  refine ⟨?_,hc⟩
  change 3*d*n^3 < 4*d*c^2 + n^3
  have hc' := Nat.mul_le_mul_left d (show c+1 ≤ n^2 from hcc)
  have hs' := Nat.mul_lt_mul_of_pos_left hs hd
  have hn'' := Nat.mul_le_mul_right (n^2) hn
  nlinarith only [hc',hs',hn'',hd]

def WindowSequence (H : SimpleGraph V) : Prop :=
  ∃ u a : ℕ → ℕ, StrictMono u ∧ ∀ i,
    Realized H (trough (u i)) (a i) ∧ Window (i+1) (trough (u i)) (a i)

lemma window_of_no_gap (h : H ≠ ⊥) (hg : ¬ Gap (fun n => extremalNumber n H)) :
    WindowSequence H := by
  have hf : ∀ i : ℕ, ∃ᶠ k in atTop, ∃ m, Realized H (trough k) m ∧ Window (i+1) (trough k) m := by
    intro i
    rw [frequently_atTop]
    intro K
    have he : ∃ k ≥ max K (8*(i+1)), 3*(i+1)*(trough k)^3 <
        4*(i+1)*(extremalNumber (trough k) H)^2 + (trough k)^3 := by
      by_contra! hc
      exact hg ⟨i+1,Nat.succ_pos _,_,hc⟩
    obtain ⟨k,hk,he⟩ := he
    obtain ⟨hK,hd⟩ := max_le_iff.mp hk
    let n := trough k
    have hn : 8*(i+1) ≤ n := hd.trans (trough_strict.id_le _)
    by_cases hl : cap n ≤ extremalNumber n H
    · exact ⟨k,hK,cap n,(realized_iff h _ _).mpr hl,cap_window (Nat.succ_pos i) hn⟩
    have hc := (cap_window (Nat.succ_pos i) hn).2
    exact ⟨k,hK,extremalNumber n H,(realized_iff h _ _).mpr le_rfl,he,
      (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left (le_of_not_ge hl) 2)).trans hc⟩
  obtain ⟨u,hu,h⟩ := extraction_forall_of_frequently hf
  choose a ha using h
  exact ⟨u,a,hu,ha⟩

theorem gap_iff_no_window (h : H ≠ ⊥) :
    Gap (fun n => extremalNumber n H) ↔ ¬ WindowSequence H := by
  constructor
  · rintro hg ⟨u,a,hu,ha⟩
    apply (gap_iff_no_obstruction _).mp hg
    refine ⟨u,hu,fun i => ?_⟩
    have he := (realized_iff h _ _).mp (ha i).1
    exact (ha i).2.1.trans_le (Nat.add_le_add_right
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left he 2)) _)
  · exact fun h' => by_contra fun hg => h' (window_of_no_gap h hg)

end
end KWZ.Thin
