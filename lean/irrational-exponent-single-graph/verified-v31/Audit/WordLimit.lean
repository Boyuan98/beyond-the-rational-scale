module

public import Audit.WordBlock

/-! A uniform, finite bound on failed auxiliary edges for each choice of word, including words that occur at very few pairs. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Transport
open SimpleGraph Finset Boards Wire
open scoped Classical
variable {W : Type*} [Fintype W] {G : SimpleGraph W} {q K m : ℕ}
    {s : UnitScale} {T : Tables s G q} {i : Bool} {x y z a b : W}
variable {w : Spell W} {p r : Track W}
variable {e f : Arrow W} {S R : Finset (Arrow W)}
variable {N b₀ ρ : ℝ}

def failures (T : Tables s G q) (i : Bool) (w : Spell W) (K : ℕ) :=
  univ.filter fun e => Fits T i w e ∧ Clear e ∧ Blocked T i w K e

theorem failure_mem : e ∈ failures T i w K ↔ Fits T i w e ∧ Clear e ∧ Blocked T i w K e := by
  simp only [failures,mem_filter,mem_univ,true_and]

theorem limit {M d : ℝ} (hm : 0≤M) (hd : 0<d) (hw : Ready M d)
    (ht : ∀ b, ((T.indices (sourceSide b)).card:ℝ)^2 ≤ M) (i : Bool) (w : Spell W) (K : ℕ) :
    ((failures T i w K).card:ℝ) ≤ 10*M*d*3^(K+9) := by
  let S := failures T i w K
  have hf : Family T i w S := fun _ he => (failure_mem.mp he).1
  have hc : ∀ e ∈ S, Clear e := fun _ he => (failure_mem.mp he).2.1
  have hh : ∀ e ∈ S, ∃ B : Finset W, B.card ≤ K ∧ stops T i w e B :=
    fun _ he => (failure_mem.mp he).2.2.witness
  choose! F hF hb using hh
  obtain ⟨R,c,hr,hp,hs⟩ := colour hc hF
  have hu : (R.card:ℝ) ≤ 10*M*d := by
    by_contra! hh
    have hl (b : Bool) : ((R.image (atSide b)).card:ℝ) ≤ M := by
      apply le_trans _ (ht b)
      exact_mod_cast (hf.sub hr).states b
    obtain ⟨U,hU,hloop⟩ := (hf.sub hr).loop hm hd hl hw hh
    exact no_subcircuit (hf.sub hr) (fun _ he => hc _ (hr he))
      (fun _ he => hb _ (hr he)) hp hU hloop
  have ht' : (S.card:ℝ) ≤ (R.card:ℝ)*3^(K+9) := by exact_mod_cast hs
  exact ht'.trans (mul_le_mul_of_nonneg_right hu (by positivity))

end Turaudit.Transport
