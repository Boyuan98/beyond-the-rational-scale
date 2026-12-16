module

public import Audit.PairSequence

/-! Sequence-level conclusion of §14.5 and §14.6 for prescribed witnesses.
This is conditional on §14.4 and, only at the critical point, on §13. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Pairing
open Finset Filter Real Topology PowScale
open scoped Classical
variable {X I : ℕ → Type*} [∀ n, Fintype (X n)]
    (b : Base) (D : ∀ n, Board (X n) (I n)) (T : ∀ n, Finset (Edge (X n) (I n)))

omit [∀ n, Fintype (X n)] in
def WitnessSaving (d : ℝ) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n in atTop, ∃ S : Finset (Edge (X n) (I n)),
    S ⊆ T n ∧ (T n).card ≤ 2*S.card ∧ ∀ a s i,
      ((fibre S a s i).card:ℝ) ≤ b.N n^(d-ε)

/-- One uniform second moment is used before taking all four bad fibres. -/
theorem critical_saving (h : CriticalData b D T) : WitnessSaving b T 1 := by
  obtain ⟨z,hz,_,hm⟩ := use_moment b D h.moment h.p h.d
  obtain ⟨H,hH,hkeep⟩ := diagonal_limit b D T h.rich
  have hd := (del_scale b D T h hH z).lt h.pairs (by linarith)
  have hcost := ((power b (1/3-z/2)).mul h.p.sq).strict (c:=1-z/4) (by linarith)
  refine ⟨z/4,by linarith,?_⟩
  filter_upwards [hm,hkeep,hd,hcost,h.legal,b.pos] with n hm' hk hd' hc he hn
  let A := limited D T n (H n)
  let t := b.N n^((1:ℝ)/3-z/2)
  have ha : ∀ e ∈ A, Legal (D n) e ∧ Truncated (D n) (H n) e :=
    fun e h₁ => ⟨he _ (mem_filter.mp h₁).1,(mem_filter.mp h₁).2⟩
  obtain ⟨S,hs,hdel,hf⟩ := critical_prune (D n) ha (rpow_nonneg hn.le _) hm'
    (show 0<t from rpow_pos_of_pos hn _)
  have hh : 4*(A \ S).card < (T n).card := by
    have hlt : 4*((A \ S).card:ℝ) < ((T n).card:ℝ) := by
      dsimp only [t] at hdel
      linarith
    exact_mod_cast hlt
  rw [card_sdiff_of_subset hs] at hh
  change 3*(T n).card ≤ 4*A.card at hk
  exact ⟨S,Subset.trans hs (filter_subset _ _),by omega,fun a s i => (hf a s i).trans hc⟩

structure LargeData (r s κ e G : ℝ) : Prop where
  range : Large.Range r s κ e G
  x : AtMost b (fun n => Fintype.card (X n)) 2
  u : AtMost b (fun n => (D n).u) 1
  d : AtMost b (fun n => (D n).d) r
  p : AtMost b (fun n => (D n).p) s
  pairs : AtLeast b (fun n => (T n).card) (Large.pairs κ e G)
  legal : ∀ᶠ n in atTop, ∀ E ∈ T n, Legal (D n) E
  rich : ∀ f : ℝ, Large.sigma r s κ < f → f ≠ s → keepAt b D T f
  moment : Large.critical r s κ e → uniformMoment b D

variable {r s κ e G : ℝ}

theorem noncritical_saving (h : LargeData b D T r s κ e G) (hn : ¬Large.critical r s κ e) :
    WitnessSaving b T (Large.avg κ e G) := by
  obtain ⟨f,hf,hfs,_,hgap⟩ := Large.choose_threshold h.range hn
  let ε := (Large.avg κ e G - (r+f+2*s))/2
  have he : 0 < ε := by unfold ε; linarith
  have hc := ((h.d.mul (fixed_limit b f)).mul h.p.sq).strict (c:=Large.avg κ e G - ε)
    (by unfold ε; linarith)
  refine ⟨ε,he,?_⟩
  filter_upwards [h.rich f hf hfs,hc,h.legal] with n hk hcost hleg
  let H := ⌊b.N n^f⌋₊
  let A := limited D T n H
  have ha : ∀ E ∈ A, Legal (D n) E ∧ Truncated (D n) H E :=
    fun E h₁ => ⟨hleg _ (mem_filter.mp h₁).1,(mem_filter.mp h₁).2⟩
  change 3*(T n).card ≤ 4*A.card at hk
  exact ⟨A,filter_subset _ _,by omega,fun a j i => (ordinary_cost (D n) ha a j i).trans hcost⟩

theorem witness_saving (h : LargeData b D T r s κ e G) :
    WitnessSaving b T (Large.avg κ e G) := by
  by_cases hc : Large.critical r s κ e
  · obtain ⟨_,hp,ha,hs,_⟩ := Large.critical_data h.range hc
    rw [ha]
    apply critical_saving b D T
    refine ⟨h.x,h.u,by rw [← hc.1]; exact h.d,by rw [← hc.2.1]; exact h.p,
      by rw [← hp]; exact h.pairs,h.legal,?_,h.moment hc⟩
    intro f hf hf'
    exact h.rich f (hs.trans_lt hf) (ne_of_lt (hf'.trans_eq hc.2.1.symm))
  · exact noncritical_saving b D T h hc

end Turaudit.Pairing
