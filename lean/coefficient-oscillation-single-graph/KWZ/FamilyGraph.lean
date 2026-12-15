import KWZ.Graph
import KWZ.Slots

/-!
# The whole family. The forbidden graph H m has row length m+1.
The parameter m is the number of shared labels.
-/
namespace KWZ.Family
open SimpleGraph Finset
open KWZ.Fixed (Site)

abbrev Point (m : ℕ) := (Bool × Fin (m+1)) ⊕ (Fin m ⊕ Bool)
abbrev Block (m : ℕ) := Fin m ⊕ Unit
abbrev Witness (m : ℕ) := Bool × Block m × Bool
abbrev Vertex (m : ℕ) := Point m ⊕ Witness m

variable {m : ℕ}

def row (r : Bool) (i : Fin (m+1)) : Point m := .inl (r, i)
def shared (i : Fin m) : Point m := .inr (.inl i)
def close (r : Bool) : Point m := .inr (.inr r)

def left (r : Bool) : Block m → Point m
  | .inl i => row r i.castSucc
  | .inr _ => row r (Fin.last m)

def right (r : Bool) : Block m → Point m
  | .inl i => row r i.succ
  | .inr _ => row r 0

def label (r : Bool) : Block m → Point m
  | .inl i => shared i
  | .inr _ => close r

def belongs (p : Point m) (w : Witness m) : Prop :=
  p = left w.1 w.2.1 ∨ p = right w.1 w.2.1 ∨ p = label w.1 w.2.1

def incident : Vertex m → Vertex m → Prop
  | .inl p, .inr w => belongs p w
  | .inr w, .inl p => belongs p w
  | _, _ => False

def H (m : ℕ) : SimpleGraph (Vertex m) where
  Adj := incident
  symm a b := by cases a <;> cases b <;> exact id
  loopless a := by cases a <;> exact id

instance : DecidableRel (H m).Adj := by
  intro a b
  change Decidable (incident a b)
  cases a <;> cases b <;> simp only [incident, belongs] <;> infer_instance

theorem same_witness : H 57 = Fixed.H := by
  ext a b
  rcases a with (_|⟨r,(_|_),c⟩) <;> rcases b with (_|⟨t,(_|_),d⟩) <;> rfl

theorem block_ne [NeZero m] (r : Bool) (b : Block m) :
    left r b ≠ right r b ∧ left r b ≠ label r b ∧ right r b ≠ label r b := by
  cases b with
  | inl i => simp [left, right, label, row, shared, Fin.ext_iff]
  | inr _ => simp [left, right, label, row, close, Fin.ext_iff,NeZero.ne m]

def points (m : ℕ) : Finset (Vertex m) := univ.image Sum.inl
def witnesses (m : ℕ) : Finset (Vertex m) := univ.image Sum.inr

theorem sides (m : ℕ) : (H m).IsBipartiteWith (↑(points m)) (↑(witnesses m)) := by
  constructor
  · rw [Set.disjoint_left]
    intro a
    cases a <;> simp [points, witnesses]
  · intro a b
    cases a <;> cases b <;> simp [points, witnesses, H, incident]

theorem bipartite (m : ℕ) : (H m).IsBipartite := (sides m).isBipartite

theorem noIsolates (m : ℕ) : NoIsolates (H m) := by
  rintro ((⟨r,i⟩ | (i | r)) | ⟨r,b,c⟩)
  · by_cases hi : i.val < m
    · let j : Fin m := ⟨i.val,hi⟩
      exact ⟨.inr (r,.inl j,false), Or.inl rfl⟩
    · have he : i = Fin.last m := Fin.ext (by simp; omega)
      subst i
      exact ⟨.inr (r,.inr (),false), Or.inl rfl⟩
  · exact ⟨.inr (false,.inl i,false), Or.inr (Or.inr rfl)⟩
  · exact ⟨.inr (r,.inr (),false), Or.inr (Or.inr rfl)⟩
  · exact ⟨.inl (left r b), Or.inl rfl⟩

theorem card_point (m : ℕ) : Fintype.card (Point m) = 3*(m+1)+1 := by
  simp [Point, Fintype.card_sum, Fintype.card_prod]
  omega
theorem card_witness (m : ℕ) : Fintype.card (Witness m) = 4*(m+1) := by
  simp [Witness, Block, Fintype.card_sum, Fintype.card_prod]
  omega
theorem card_vertex (m : ℕ) : Fintype.card (Vertex m) = 7*(m+1)+1 := by
  rw [Fintype.card_sum, card_point, card_witness]
  omega

theorem witness_degree [NeZero m] (w : Witness m) : (H m).degree (.inr w) = 3 := by
  obtain ⟨r,b,c⟩ := w
  obtain ⟨hlr,hll,hrl⟩ := block_ne r b
  have hs : (H m).neighborFinset (.inr (r,b,c)) =
      ({.inl (left r b), .inl (right r b), .inl (label r b)} : Finset (Vertex m)) := by
    ext v
    cases v <;> simp [H, incident, belongs]
  rw [← card_neighborFinset_eq_degree, hs]
  simp [hlr,hll,hrl]

theorem card_edges (m : ℕ) [NeZero m] : #(H m).edgeFinset = 12*(m+1) := by
  rw [← isBipartiteWith_sum_degrees_eq_card_edges' (sides m)]
  unfold witnesses
  rw [sum_image (Function.Injective.injOn Sum.inr_injective)]
  simp only [witness_degree,sum_const,card_univ,card_witness,smul_eq_mul]
  omega

theorem has_cycle (m : ℕ) [NeZero m] : ¬ (H m).IsAcyclic := by
  let x : Vertex m := .inl (row false 0)
  let z : Vertex m := .inl (shared 0)
  let p : Vertex m := .inr (false,.inl 0,false)
  let q : Vertex m := .inr (false,.inl 0,true)
  have xp : (H m).Adj x p := Or.inl rfl
  have pz : (H m).Adj p z := Or.inr (Or.inr rfl)
  have zq : (H m).Adj z q := Or.inr (Or.inr rfl)
  have qx : (H m).Adj q x := Or.inl rfl
  intro ha
  apply ha (.cons xp (.cons pz (.cons zq (.cons qx .nil))))
  rw [Walk.cons_isCycle_iff, Walk.isPath_def]
  simp [x,z,p,q,row,shared]

noncomputable def ex (m n : ℕ) := extremalNumber n (H m)
theorem ex_mono (m : ℕ) : Monotone (ex m) := monotone_ex (noIsolates m)
theorem H_ne_bot (m : ℕ) [NeZero m] : H m ≠ ⊥ := by
  intro he
  exact has_cycle m (he.symm ▸ isAcyclic_bot)

end KWZ.Family
