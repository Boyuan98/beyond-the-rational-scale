module

public import Audit.PolyExtension

/-! A list of at most d nonzero polynomials of degree at most d gives at most d squared candidates in one splitting field. Repeated roots do not enlarge the list. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.PolyName
open Finset Polynomial Local
open scoped Classical
variable {Ω : Type*} {Γ : Set (Ω → Prop)} {u v b d : ℕ}
    {R : Type} [Field R] {K : Ω → Type} [∀ ω, Field (K ω)]
    {θ : ∀ ω, R → K ω} {σ : ∀ ω, K ω ≃+* K ω}
variable {E : Type} [Field E] {χ : ∀ ω, E → K ω} {ι : R →+* E}

def pool (ι : R →+* E) (S : Finset R[X]) :=
  S.biUnion (fun p => (p.map ι).roots.toFinset)

theorem card_pool {S : Finset R[X]} (hS : S.card≤d)
    (hs : ∀ p∈S, p.natDegree≤d) (ι : R →+* E) :
    (pool ι S).card≤d*d := by
  refine card_biUnion_le.trans ((sum_le_sum (g:=fun _ => d) ?_).trans ?_)
  · exact fun p hp => (Multiset.toFinset_card_le _).trans
      ((Polynomial.card_roots' _).trans (natDegree_map_le.trans (hs p hp)))
  simpa using Nat.mul_le_mul_right d hS

def rootsCost (d : ℕ) := 1+1+(d+1)*1+rootCost d

theorem Across.root (h : Across Γ ι θ χ) {p : R[X]} (hp : p.natDegree≤d)
    (hn : p≠0) (hs : (p.map ι).Splits) :
    Witness Γ (rootsCost d) (fun ω => ∀ x, (via (θ ω) p).eval x=0 →
      ∃ z∈(p.map ι).roots.toFinset, χ ω z=x) := by
  have hm := Polynomial.map_ne_zero hn (f:=ι)
  apply ((h.polynomial hp).both (roots h.large hs hm (natDegree_map_le.trans hp))).map
  intro ω hw x he
  rw [←hw.1] at he
  obtain ⟨z,hz,hx⟩ := hw.2 x he
  exact ⟨z,by rw [Multiset.mem_toFinset,mem_roots hm,IsRoot.def];exact hz,hx⟩

theorem Across.pool (h : Across Γ ι θ χ) {S : Finset R[X]} (hc : S.card≤d)
    (hp : ∀ p∈S, p.natDegree≤d) (hn : ∀ p∈S, p≠0)
    (hs : ∀ p∈S, (p.map ι).Splits) :
    Witness Γ (d*rootsCost d) (fun ω => ∀ x, Root (θ ω) x S →
      ∃ z∈PolyName.pool ι S, χ ω z=x) := by
  have hw := join_witnesses S
    (fun p ω => ∀ x, (via (θ ω) p).eval x=0 →
      ∃ z∈(p.map ι).roots.toFinset, χ ω z=x)
    (fun p he => h.root (hp p he) (hn p he) (hs p he))
  apply (hw.weaken (Nat.mul_le_mul_right _ hc)).map
  rintro ω h₀ x ⟨p,he,hx⟩
  obtain ⟨z,hz,ha⟩ := h₀ p he x hx
  exact ⟨z,mem_biUnion.mpr ⟨p,he,hz⟩,ha⟩

end Turaudit.PolyName
