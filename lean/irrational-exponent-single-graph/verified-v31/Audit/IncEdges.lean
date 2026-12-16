module

public import Audit.Affine
public import Audit.Target

/-! The affine incidence estimate counts edges of a simple graph.
A factor 1/8 lower bound suffices, without any asymptotic error term. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Inc
open Finset SimpleGraph
open scoped Classical

variable {P L : Type*} [Fintype P] [Fintype L]

theorem incidence_edges (I : P → L → Prop) :
    (∑ l, ∑ x, if I x l then (1:ℝ) else 0) ≤ ((graph I).edgeFinset.card:ℝ) := by
  let p := fun z : L × P => I z.2 z.1
  have he : (∑ l, ∑ x, if I x l then (1:ℝ) else 0) =
      ((univ.filter p).card:ℝ) := by
    rw [← sum_boole,Fintype.sum_prod_type]
  rw [he,Nat.cast_le]
  let f : L × P → Sym2 (P ⊕ L) := fun z => s(Sum.inl z.2,Sum.inr z.1)
  apply card_le_card_of_injOn f
  · intro z hz
    rw [mem_coe,mem_edgeFinset,show f z = _ from rfl,mem_edgeSet]
    exact (mem_filter.mp hz).2
  · rintro ⟨x,y⟩ _ ⟨u,v⟩ _ h
    simpa only [f,Sym2.eq_iff,Sum.inl.injEq,Sum.inr.injEq,reduceCtorEq,and_false,
      or_false,Prod.mk.injEq,and_comm] using h

theorem small_error {q M m I : ℝ} (hq : 0 < q) (hM : 0 < M)
    (hm : M ≤ 4*m) (hs : 16*q^3 ≤ M^2) (he : (I-M*m/q)^2 ≤ q*M*m) :
    M^2/(8*q) ≤ I := by
  have hmp : 0 < m := by linarith
  have ha : 4*q^3 ≤ M*m := by nlinarith
  have hb : q*M*m ≤ (M*m/(2*q))^2 := by
    field_simp
    nlinarith
  have hc := he.trans hb
  have hd : M*m/q = 2*(M*m/(2*q)) := by ring
  rw [hd] at hc
  have hi : M*m/(2*q) ≤ I := by
    have hv : 0 ≤ M*m/(2*q) := by positivity
    nlinarith
  apply le_trans _ hi
  field_simp
  linarith

end Turaudit.Inc

namespace Turaudit.Affine
open Finset SimpleGraph
open scoped Classical
variable {K : Type*} [Field K] (P L : Finset (K × K))

def G := Inc.graph (fun (x : P) (l : L) => On x.val l.val)

theorem edge_lower : (∑ l ∈ L, hit P l) ≤ ((G P L).edgeFinset.card : ℝ) := by
  rw [sum_subtype L (p:=fun l => l ∈ L) (fun _ => Iff.rfl)]
  unfold hit
  simp_rw [sum_subtype P (p:=fun x => x ∈ P) (fun _ => Iff.rfl)]
  exact Inc.incidence_edges (fun (x : P) (l : L) => On x.val l.val)

def coded := (G P L).map (Fintype.equivFin (P ⊕ L)).toEmbedding

theorem coded_lower [Fintype K] (hp : 0 < P.card)
    (hl : P.card ≤ 4*L.card) (hq : 16*Fintype.card K^3 ≤ P.card^2) :
    (P.card:ℝ)^2/(8*Fintype.card K) ≤ ((coded P L).edgeFinset.card:ℝ) := by
  have hl' : (P.card:ℝ) ≤ 4*L.card := by exact_mod_cast hl
  have hq' : 16*(Fintype.card K:ℝ)^3 ≤ (P.card:ℝ)^2 := by exact_mod_cast hq
  have hp' : (0:ℝ) < P.card := by exact_mod_cast hp
  have h := Inc.small_error (by positivity) hp' hl' hq' (mixing P L)
  have hh : (coded P L).edgeFinset.card = (G P L).edgeFinset.card := by
    unfold coded
    rw [← card_edgeFinset_map (Fintype.equivFin (P ⊕ L)).toEmbedding (G P L)]
    congr 1
    ext e
    simp only [mem_edgeFinset]
  rw [hh]
  exact h.trans (edge_lower P L)

end Turaudit.Affine
