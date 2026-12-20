module

public import Audit.MoveOn

/-! Upper bound on the actual number of unavailable moves at three
given bases before any colouring, with all constants visible. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Low
open Finset Pairing SimpleGraph
open scoped Classical
variable {W : Type*} [Fintype W] {n k K m D : ℕ} {G : SimpleGraph W} {hn : R0.Legal n}
    {A : Frame W} {T : Finset (Move W)} {χ : W → Tint} {v : W} {r : ℝ}

def attached (G : SimpleGraph W) (A : Frame W) (e : Move W) :=
  ∀ a, G.Adj e.w (point e a) ∧ G.Adj (A a) (point e a)

theorem links (ht : ∀ t ∈ T, attached G A t) {e : Edge W W} (he : e ∈ pool v A T) :
    StepOn (fun x => G.neighborFinset x) e := by
  obtain ⟨_,hb,hr,_⟩ := at_pool _ _ _ he
  have h (a b) := ht _ (hr b) a
  rw [← hb] at h
  refine ⟨?_,?_,?_,?_⟩
  · exact (G.mem_neighborFinset _ _).mpr (h none false).2.symm
  · intro b
    exact (G.mem_neighborFinset _ _).mpr (h none b).1.symm
  · intro a b
    exact (G.mem_neighborFinset _ _).mpr (h (some a) b).2.symm
  · intro a b
    exact (G.mem_neighborFinset _ _).mpr (h (some a) b).1.symm

theorem painted_bound (ht : ∀ t ∈ T, On G k A t)
    (hc : ∀ t ∈ T, shading hn G K A t χ) (hl : n+1=2*(m+1))
    (hD : 1 ≤ D) (hr : 1 ≤ r) (deg : ∀ w, G.degree w ≤ D)
    (hw : Ready m (1/r) ((D:ℝ)^2)) :
    (T.card:ℝ)^2 ≤ 49*(D:ℝ)^3*((k:ℝ)^2)^2*r := by
  have conn : ∀ e ∈ T, attached G A e := by
    intro e he a
    have hh := (few_mem _ _).mp ((ht _ he).bases a)
    exact ⟨hh.1,hh.2.1⟩
  rw [← Nat.cast_pow k 2]
  apply bound (m:=m) (A:=A) (Z:=G.neighborFinset (A none))
    (R:=fun b => G.neighborFinset (A (some b))) (on_sparse ht) hD hr
  · intro t hh
    exact (G.mem_neighborFinset _ _).mpr ((few_mem _ _).mp ((ht _ hh).bases none)).2.1
  · intro t hh b
    exact (G.mem_neighborFinset _ _).mpr ((few_mem _ _).mp ((ht _ hh).bases (some b))).2.1
  · rw [G.card_neighborFinset_eq_degree]
    exact deg _
  · intro b
    rw [G.card_neighborFinset_eq_degree]
    exact deg _
  · exact hw
  · exact fun _ _ he => (painted hc he).sep
  · intro v
    rw [← hl]
    exact no_loop hn (panel G (fun _ he => correct hc he)) (fun _ he => painted hc he)
      (fun _ he => links conn he) (fun _ he => (correct hc he).red_all) (fun _ he => guard hc he)

structure Blocked (hn : R0.Legal n) (G : SimpleGraph W) (K k : ℕ)
    (A : Frame W) (e : Move W) : Prop where
  on : On G k A e
  distinct : Function.Injective (assign A e)
  block : ∃ B, Stops (Glue.small hn) G K (ends e) B ∧ ∀ a, A a ∉ B

theorem before_colour (ht : ∀ t ∈ T, Blocked hn G K k A t) (hl : n+1=2*(m+1))
    (hD : 1 ≤ D) (hr : 1 ≤ r) (deg : ∀ w, G.degree w ≤ D)
    (hw : Ready m (1/r) ((D:ℝ)^2)) :
    (T.card:ℝ)^2 ≤ 49*(D:ℝ)^3*((k:ℝ)^2)^2*r*((8:ℝ)^(K+7))^2 := by
  obtain ⟨χ,hχ⟩ := colour_steps hn G K A T (fun t h => ⟨(ht t h).distinct,(ht t h).block⟩)
  let S := T.filter fun e => shading hn G K A e χ
  have hb : (T.card:ℝ) ≤ S.card*(8:ℝ)^(K+7) := by exact_mod_cast hχ
  have hs := painted_bound (T:=S) (A:=A) (k:=k) (χ:=χ) (hn:=hn) (G:=G) (K:=K)
    (fun _ he => (ht _ (mem_filter.mp he).1).on)
    (fun _ he => (mem_filter.mp he).2) hl hD hr deg hw
  apply le_trans (pow_le_pow_left₀ (Nat.cast_nonneg _) hb 2)
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right hs (sq_nonneg _)

end Turaudit.Low
