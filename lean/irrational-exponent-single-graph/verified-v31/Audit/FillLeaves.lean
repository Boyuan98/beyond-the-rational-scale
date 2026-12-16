module

public import Audit.FillRoots

/-! Every inserted leaf avoids the whole set of variables already reserved, all line roots, and every occupied field of other leaves. Old pairs need satisfy only the original conditions. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.ForestFill
open SimpleGraph Finset Transport Boards Routing Selector LeafSupply
open scoped Classical
variable {A X E P L W : Type*} {n : ℕ} {D : Specs n A X} {t : Wire.Forest X E P L}
    {B : Wire.Family D t} {i : Fin n} {f : E → Leaf W} {u : X → W} {y : P → W} {r : L → W}
variable [Fintype W] {G : SimpleGraph W} {q K : ℕ} {s : UnitScale} {T : Tables s G q}
    {N h : ℝ} {R Z Y M : Finset W} {a : W}
variable {p : Plan (Routing.comp T K N) N} {x : X → ↥p.W} {V : Finset (↥p.W)}
variable [Fintype X] [Fintype E] [Fintype P] [Fintype L]
variable {v : X → W} {r' : L → W} {y' : P → W} {g : E → Leaf W}

def Separate (T : Tables s G q) (b c : Leaf W) :=
  ∀ d d', fields T d b≠fields T d' c

structure Fresh (t : Wire.Forest X E P L) (T : Tables s G q)
    (R : Finset W) (a : W) (v : X → W) (y : P → W) (r : L → W)
    (e : E) (b : Leaf W) : Prop where
  mem : b∈leaves T R a
  root : ∀ j, t.root e=some j → G.Adj (y j) (main T b)
  vars : ∀ d j, fields T d b≠v j
  lines : ∀ d l, fields T d b≠r l

theorem attached (hc : Room X E P L N) (hs : Stock T N R a Y M)
    (hp : Points B i T Y y' r') {e : E} (he : B.leaf e≠i) :
    ∃ z∈Y, ∀ j, t.root e=some j → y' j=z := by
  cases h : t.root e with
  | none =>
    obtain ⟨z,hz,_⟩ := hc.pick hs.points (F:=∅) (by simp)
    exact ⟨z,hz,by simp⟩
  | some j =>
    have hh : B.point j≠i := by rw [← B.leaf_owner e j h];exact he
    exact ⟨y' j,hp.fresh _ hh,fun j' hj => congrArg y' (Option.some.inj hj).symm⟩

theorem put_leaves (hc : Room X E P L N) (hs : Stock T N R a Y M)
    (hp : Points B i T Y y' r') (v : X → W) (f : E → Leaf W) :
    ∃ g : E → Leaf W, (∀ e, B.leaf e=i → g e=f e) ∧ ∀ e, B.leaf e≠i →
      Fresh t T R a v y' r' e (g e) ∧ ∀ j, e≠j → Separate T (g e) (g j) := by
  apply extend (fun e => B.leaf e=i) _ (Separate T) (fun _ _ h d d' => (h d' d).symm)
  intro e he g
  obtain ⟨z,hz,ha⟩ := attached hc hs hp he
  have hv : (used v ∪ taken T g ∪ used r').card ≤ cost X E P L := by
    apply (card_union_le _ _).trans
    apply (Nat.add_le_add (card_union_le _ _) (few _)).trans
    have h₁ := few v
    have h₂ := taken_small (T:=T) (f:=g)
    unfold cost
    omega
  obtain ⟨b,hb,hu,hf⟩ := hs.leaves z hz _ (hc.bound hv)
  have h₁ := fun d => not_or.mp (mt mem_union.mpr (hf d))
  have h₂ := fun d => not_or.mp (mt mem_union.mpr (h₁ d).1)
  refine ⟨b,⟨hb,?_,fun d => absent (h₂ d).1,fun d => absent (h₁ d).2⟩,?_⟩
  · intro j hj
    rw [ha j hj]
    exact hu.onLine
  · intro j d d' h
    exact (h₂ d).2 (h.symm ▸ (show fields T d' (g j) ∈ taken T g from in_taken j d'))

end Turaudit.ForestFill
