module

public import Audit.CubicReliable

/-! Reliable vertices carrying a high-codegree triple away from each reserved set force a copy of the whole forbidden graph. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Cubic
open Finset SimpleGraph Rect
open scoped Classical
variable {W U V P L : Type*} [Fintype W] {G : SimpleGraph W} {J : Reln W}
    {K q b : ℕ} {M : Glue.Block U V} {S : Finset W}

theorem find_fork (h : Inside G J) (hS : 8*b < S.card) (hq : b<q)
    (hf : 16*(deficient M G K J q S).card < S.card^3) :
    Sample.valid b (Glue.fork G (Glue.reliable M G K (val S))) := by
  intro R hr
  obtain ⟨p,hp,hh⟩ := reliable_high hS hf R hr
  have hu : ¬ fibre J p ⊆ R := fun ht => hq.not_ge (hp.trans ((card_le_card ht).trans hr))
  obtain ⟨i,hi,ho⟩ := not_subset.mp hu
  have ha := h.adj _ _ (hits_row J hi 0)
  have hb := h.adj _ _ (hits_row J hi 1)
  have hc := (vec_inj ((in_fibre J).mp hi).1).ne (by decide : (0:Fin 3)≠1)
  refine ⟨![vec p 0,vec p 1,i],⟨(hh 0).1,(hh 1).1,ha,hb⟩,?_,?_⟩
  · exact vec_inj (p:=(vec p 0,vec p 1,i)) ⟨hc,ha.ne,hb.ne⟩
  · intro j
    fin_cases j
    · exact (hh 0).2
    · exact (hh 1).2
    · exact ho

variable [Fintype U] [Fintype V] [Fintype P] [Fintype L] {I : P → L → Prop}

theorem frequent_failure (e : Glue.Edge I) (h : Inside G J)
    (hfree : (Glue.final (Glue.triple M) I).Free G)
    (hS : 8*Glue.avoidSize M I < S.card) (hq : Glue.avoidSize M I < q) :
    S.card^3 ≤ 16*(deficient M G (4*Glue.avoidSize M I) J q S).card := by
  by_contra! hf
  obtain ⟨x,_⟩ := card_pos.mp ((Nat.zero_le _).trans_lt hS)
  have : Nonempty W := ⟨x⟩
  apply hfree
  apply Glue.reserve_forks M I _ (find_fork h hS hq hf)
  intro t ht hg
  have hp := Glue.piece_size (Glue.triple M) e
  exact Glue.sample (val S) (K:=4*Glue.avoidSize M I)
    (by unfold Glue.avoidSize;omega) ht (atom S) (by rw [Fintype.card_coe,mul_one]; exact hS) hg

end Turaudit.Cubic
