import Mathlib.Combinatorics.SimpleGraph.Extremal.Basic
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-!
# The fixed simple graph H₅₈
False and true index the two rows. A block in `Fin 57` represents
one of the first 57 steps, and the extra unit represents the last step.
The final Boolean in a witness distinguishes the two witnesses.
-/

namespace KWZ
open SimpleGraph Finset

def NoIsolates {V : Type*} (H : SimpleGraph V) : Prop := ∀ x, ∃ y, H.Adj x y

theorem free_map_of_noIsolates {V W X : Type*} {H : SimpleGraph V} {G : SimpleGraph W}
    (h : NoIsolates H) (hg : H.Free G) (i : W ↪ X) : H.Free (G.map i) := by
  rintro ⟨φ⟩
  have exists_preimage : ∀ v : V, ∃ u : W, i u = φ v := by
    intro v
    obtain ⟨w, hv⟩ := h v
    obtain ⟨a, b, _, ha, _⟩ := (map_adj i G _ _).mp (φ.toHom.map_adj hv)
    exact ⟨a, ha⟩
  choose ψ hψ using exists_preimage
  have inj : Function.Injective ψ := by
    intro a b hab
    apply φ.injective
    change φ a = φ b
    rw [← hψ, ← hψ, hab]
  apply hg
  refine ⟨⟨⟨ψ, ?_⟩, inj⟩⟩
  intro a b hab
  apply (map_adj_apply (f := i)).mp
  rw [hψ, hψ]
  exact φ.toHom.map_adj hab

theorem padded_bound {V W X : Type*} [Fintype W] [Fintype X] [DecidableEq X]
    {H : SimpleGraph V} {G : SimpleGraph W} [DecidableRel G.Adj]
    (h : NoIsolates H) (hg : H.Free G) (i : W ↪ X) :
    #G.edgeFinset ≤ extremalNumber (Fintype.card X) H := by
  rw [← card_edgeFinset_map i G]
  exact card_edgeFinset_le_extremalNumber (free_map_of_noIsolates h hg i)

theorem monotone_ex {V : Type*} {H : SimpleGraph V} (h : NoIsolates H) :
    Monotone (fun n => extremalNumber n H) := by
  classical
  intro n m hnm
  change extremalNumber n H ≤ extremalNumber m H
  rw [← Fintype.card_fin n, extremalNumber_le_iff]
  intro G _ hg
  let i : Fin n ↪ Fin m := ⟨Fin.castLE hnm, Fin.castLE_injective hnm⟩
  simpa only [Fintype.card_fin] using padded_bound h hg i

namespace Fixed

abbrev Point := (Bool × Fin 58) ⊕ (Fin 57 ⊕ Bool)
abbrev Block := Fin 57 ⊕ Unit
abbrev Witness := Bool × Block × Bool
abbrev Vertex := Point ⊕ Witness

def row (r : Bool) (i : Fin 58) : Point := .inl (r, i)
def shared (i : Fin 57) : Point := .inr (.inl i)
def close (r : Bool) : Point := .inr (.inr r)

def left (r : Bool) : Block → Point
  | .inl i => row r i.castSucc
  | .inr _ => row r (Fin.last 57)

def right (r : Bool) : Block → Point
  | .inl i => row r i.succ
  | .inr _ => row r 0

def label (r : Bool) : Block → Point
  | .inl i => shared i
  | .inr _ => close r

def belongs (p : Point) (w : Witness) : Prop :=
  p = left w.1 w.2.1 ∨ p = right w.1 w.2.1 ∨ p = label w.1 w.2.1

def incident : Vertex → Vertex → Prop
  | .inl p, .inr w => belongs p w
  | .inr w, .inl p => belongs p w
  | _, _ => False

def H : SimpleGraph Vertex where
  Adj := incident
  symm a b := by cases a <;> cases b <;> exact id
  loopless a := by cases a <;> exact id

instance : DecidableRel H.Adj := by
  intro a b
  change Decidable (incident a b)
  cases a <;> cases b <;> simp only [incident, belongs] <;> infer_instance

theorem block_ne (r : Bool) (b : Block) :
    left r b ≠ right r b ∧ left r b ≠ label r b ∧ right r b ≠ label r b := by
  cases b with
  | inl i => simp [left, right, label, row, shared, Fin.ext_iff]
  | inr _ => simp [left, right, label, row, close, Fin.ext_iff]

def points : Finset Vertex := univ.image Sum.inl
def witnesses : Finset Vertex := univ.image Sum.inr

theorem sides : H.IsBipartiteWith (↑points) (↑witnesses) := by
  constructor
  · rw [Set.disjoint_left]
    intro a
    cases a <;> simp [points, witnesses]
  · intro a b
    cases a <;> cases b <;> simp [points, witnesses, H, incident]

theorem bipartite : H.IsBipartite := sides.isBipartite

theorem noIsolates : NoIsolates H := by
  rintro ((⟨r,i⟩ | (i | r)) | ⟨r,b,c⟩)
  · by_cases hi : i.val < 57
    · let j : Fin 57 := ⟨i.val,hi⟩
      exact ⟨.inr (r,.inl j,false), Or.inl rfl⟩
    · have he : i = Fin.last 57 := Fin.ext (by simp; omega)
      subst i
      exact ⟨.inr (r,.inr (),false), Or.inl rfl⟩
  · exact ⟨.inr (false,.inl i,false), Or.inr (Or.inr rfl)⟩
  · exact ⟨.inr (r,.inr (),false), Or.inr (Or.inr rfl)⟩
  · exact ⟨.inl (left r b), Or.inl rfl⟩

theorem card_point : Fintype.card Point = 175 := by
  simp [Point, Fintype.card_sum, Fintype.card_prod]
theorem card_witness : Fintype.card Witness = 232 := by
  simp [Witness, Block, Fintype.card_sum, Fintype.card_prod]
theorem card_vertex : Fintype.card Vertex = 407 := by
  rw [Fintype.card_sum, card_point, card_witness]

theorem witness_degree (w : Witness) : H.degree (.inr w) = 3 := by
  obtain ⟨r,b,c⟩ := w
  obtain ⟨hlr,hll,hrl⟩ := block_ne r b
  have hs : H.neighborFinset (.inr (r,b,c)) =
      ({.inl (left r b), .inl (right r b), .inl (label r b)} : Finset Vertex) := by
    ext v
    cases v <;> simp [H, incident, belongs]
  rw [← card_neighborFinset_eq_degree, hs]
  simp [hlr,hll,hrl]

theorem card_edges : #H.edgeFinset = 696 := by
  rw [← isBipartiteWith_sum_degrees_eq_card_edges' sides]
  unfold witnesses
  rw [sum_image (Function.Injective.injOn Sum.inr_injective)]
  simp [witness_degree]

theorem has_cycle : ¬ H.IsAcyclic := by
  let x : Vertex := .inl (row false 0)
  let z : Vertex := .inl (shared 0)
  let p : Vertex := .inr (false,.inl 0,false)
  let q : Vertex := .inr (false,.inl 0,true)
  have xp : H.Adj x p := Or.inl rfl
  have pz : H.Adj p z := Or.inr (Or.inr rfl)
  have zq : H.Adj z q := Or.inr (Or.inr rfl)
  have qx : H.Adj q x := Or.inl rfl
  intro ha
  apply ha (.cons xp (.cons pz (.cons zq (.cons qx .nil))))
  rw [Walk.cons_isCycle_iff, Walk.isPath_def]
  simp [x,z,p,q,row,shared]

noncomputable def ex (n : ℕ) := extremalNumber n H

theorem ex_mono : Monotone ex := monotone_ex noIsolates

end Fixed
end KWZ
