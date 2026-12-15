import KWZ.Graph
import Mathlib.Tactic.DeriveFintype

/-! # A common embedding interface for the two uses of H₅₈ -/
namespace KWZ.Fixed
open SimpleGraph

inductive Site where
  | point (row : Bool)
  | extra (shared : Bool)
  | proofAt (row which : Bool)
deriving DecidableEq, Fintype

def index : Block → Fin 58
  | .inl i => i.castSucc
  | .inr _ => Fin.last 57

def next : Block → Fin 58
  | .inl i => i.succ
  | .inr _ => 0

def pivot (r : Bool) : Block → Bool
  | .inl _ => true
  | .inr _ => r

def encode : Vertex → Fin 58 × Site
  | .inl (.inl (r,i)) => (i,.point r)
  | .inl (.inr (.inl i)) => (i.castSucc,.extra true)
  | .inl (.inr (.inr r)) => (Fin.last 57,.extra r)
  | .inr (r,b,c) => (index b,.proofAt r c)

lemma index_injective : Function.Injective index := by
  rintro (i|⟨⟩) (j|⟨⟩) <;> simp [index,Fin.ext_iff] <;> omega

theorem encode_injective : Function.Injective encode := by
  have hi (i : Fin 57) : i.castSucc ≠ (57:Fin 58) := by
    intro h
    have hx : i.val = 57 := congrArg Fin.val h
    omega
  rintro ((⟨r,i⟩ | (i | r)) | ⟨r,b,c⟩) ((⟨t,j⟩ | (j | t)) | ⟨t,d,e⟩) <;>
    simp [encode,index_injective.eq_iff,hi, fun i => (hi i).symm] <;> try grind

lemma index_link (b : Block) :
    (index b).val + 1 = (next b).val ∨
    ((index b).val + 1 = 58 ∧ (next b).val = 0) := by
  cases b <;> simp [index,next]

variable {X : Type*} {G : SimpleGraph X}

def Covers (G : SimpleGraph X) (f : Fin 58 → Site → X) : Prop :=
  ∀ (b : Block) (r c : Bool),
    G.Adj (f (index b) (.point r)) (f (index b) (.proofAt r c)) ∧
    G.Adj (f (next b) (.point r)) (f (index b) (.proofAt r c)) ∧
    G.Adj (f (index b) (.extra (pivot r b))) (f (index b) (.proofAt r c))

theorem embed_slots {f : Fin 58 → Site → X} (hg : Covers G f)
    (hi : ∀ i j s t, f i s = f j t → i = j ∧ s = t) : ¬ H.Free G := by
  let F := fun x : Vertex => f (encode x).1 (encode x).2
  have inj : Function.Injective F := by
    intro x y h
    obtain ⟨h₁,h₂⟩ := hi _ _ _ _ h
    exact encode_injective (Prod.ext h₁ h₂)
  have hp (p : Point) (w : Witness) (hw : belongs p w) : G.Adj (F (.inl p)) (F (.inr w)) := by
    obtain ⟨r,b,c⟩ := w
    have ha := hg b r c
    rcases hw with hp|hp|hp <;> subst p
    · cases b <;> exact ha.1
    · cases b <;> exact ha.2.1
    · cases b <;> exact ha.2.2
  intro hf
  apply hf
  refine ⟨⟨⟨F,?_⟩,inj⟩⟩
  rintro (p|w) (q|u) hh
  · exact False.elim hh
  · exact hp _ _ hh
  · exact (hp _ _ hh).symm
  · exact False.elim hh

end KWZ.Fixed
