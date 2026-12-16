module

public import Audit.QEBlock

/-! A zero pattern on a finite family of polynomial tests is constant off a uniformly bounded set. A finite definable fibre must choose a genuinely nonzero equation. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.QE
open Finset Polynomial
open scoped Classical
variable {R : Type} [CommRing R] {P : Env R[X] → Prop}

def finiteAt (P : Env R[X] → Prop) (w : Env R) :=
  {x : w.K | P (w.adjoin x)}.Finite

def exception (S : Finset R[X]) (w : Env R) :=
  S.biUnion (fun p => (p.map w.φ).roots.toFinset)

theorem exception_card (S : Finset R[X]) (w : Env R) :
    (exception S w).card≤∑ p∈S, p.natDegree := by
  apply card_biUnion_le.trans
  exact sum_le_sum (fun p _ =>
    (Multiset.toFinset_card_le _).trans ((card_roots' _).trans natDegree_map_le))

theorem in_exception (S : Finset R[X]) (w : Env R) (x : w.K) :
    x∈exception S w ↔ ∃ p∈S, p.map w.φ≠0 ∧ (p.map w.φ).eval x=0 := by
  rw [exception,mem_biUnion]
  apply exists_congr
  intro p
  apply and_congr_right
  intro _
  rw [Multiset.mem_toFinset]
  by_cases hn : p.map w.φ=0
  · simp [hn]
  simp only [mem_roots hn,IsRoot.def,hn,ne_eq,not_false_eq_true,true_and]

theorem hit_exception (S : Finset R[X])
    (hs : ∀ x y, Agrees S x y → (P x ↔ P y)) (w : Env R)
    (hf : finiteAt P w) (x : w.K) (hx : P (w.adjoin x)) : x∈exception S w := by
  unfold finiteAt at hf
  obtain ⟨y,_,hy⟩ := (Set.infinite_univ (α:=w.K)).exists_notMem_finset
    (exception S w ∪ Set.Finite.toFinset hf)
  rw [mem_union,not_or,Set.Finite.mem_toFinset] at hy
  by_contra hn
  apply hy.2
  apply (hs _ _ ?_).mp hx
  intro p hp
  rw [Env.adjoin_eq,Env.adjoin_eq]
  by_cases hz : p.map w.φ=0
  · rw [hz,eval_zero,eval_zero]; exact Iff.rfl
  exact iff_of_false
    (fun he => hn ((in_exception S w x).mpr ⟨p,hp,hz,he⟩))
    (fun he => hy.1 ((in_exception S w y).mpr ⟨p,hp,hz,he⟩))

theorem Visible.fibre {P : Env R[X] → Prop} (h : Visible P) :
    ∃ S : Finset R[X], ∀ (w : Env R) (_ : finiteAt P w) (x : w.K),
      P (w.adjoin x) → ∃ p∈S, p.map w.φ≠0 ∧ (p.map w.φ).eval x=0 := by
  obtain ⟨S,hs⟩ := h
  exact ⟨S,fun w hf x hx => (in_exception S w x).mp (hit_exception S hs w hf x hx)⟩

end Turaudit.QE
