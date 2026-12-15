import KWZ.FamilyGraph

/-! # Active slots of a general row length -/
namespace KWZ.Family
open SimpleGraph
open KWZ.Fixed (Site)
variable {m : ℕ}

def index : Block m → Fin (m+1)
  | .inl i => i.castSucc
  | .inr _ => Fin.last m

def next : Block m → Fin (m+1)
  | .inl i => i.succ
  | .inr _ => 0

def pivot (r : Bool) : Block m → Bool
  | .inl _ => true
  | .inr _ => r

def encode : Vertex m → Fin (m+1) × Site
  | .inl (.inl (r,i)) => (i,.point r)
  | .inl (.inr (.inl i)) => (i.castSucc,.extra true)
  | .inl (.inr (.inr r)) => (Fin.last m,.extra r)
  | .inr (r,b,c) => (index b,.proofAt r c)

lemma index_injective : Function.Injective (index (m := m)) := by
  rintro (i|⟨⟩) (j|⟨⟩) <;> simp [index,Fin.ext_iff] <;> omega

theorem encode_injective : Function.Injective (encode (m := m)) := by
  have hi (i : Fin m) : i.castSucc ≠ Fin.last m := Fin.castSucc_ne_last i
  rintro ((⟨r,i⟩ | (i | r)) | ⟨r,b,c⟩) ((⟨t,j⟩ | (j | t)) | ⟨t,d,e⟩) <;>
    simp [encode,index_injective.eq_iff,hi, fun i => (hi i).symm] <;> try grind

lemma index_link (b : Block m) :
    (index b).val + 1 = (next b).val ∨
    ((index b).val + 1 = m+1 ∧ (next b).val = 0) := by
  cases b <;> simp [index,next]

variable {X : Type*} {G : SimpleGraph X}

def Covers (G : SimpleGraph X) (f : Fin (m+1) → Site → X) : Prop :=
  ∀ (b : Block m) (r c : Bool),
    G.Adj (f (index b) (.point r)) (f (index b) (.proofAt r c)) ∧
    G.Adj (f (next b) (.point r)) (f (index b) (.proofAt r c)) ∧
    G.Adj (f (index b) (.extra (pivot r b))) (f (index b) (.proofAt r c))

def Active (i : Fin (m+1)) (s : Site) := s = .extra false → i = Fin.last m

lemma active_encode (v : Vertex m) : Active (encode v).1 (encode v).2 := by
  rintro h
  rcases v with ((⟨r,i⟩|(i|r))|⟨r,b,c⟩)
  · simp [encode] at h
  · simp [encode] at h
  · rfl
  · simp [encode] at h

theorem embed_slots {f : Fin (m+1) → Site → X} (hg : Covers G f)
    (hi : ∀ i j s t, Active i s → Active j t → f i s = f j t → i = j ∧ s = t) : ¬ (H m).Free G := by
  let F := fun x : Vertex m => f (encode x).1 (encode x).2
  have inj : Function.Injective F := by
    intro x y h
    obtain ⟨h₁,h₂⟩ := hi _ _ _ _ (active_encode x) (active_encode y) h
    exact encode_injective (Prod.ext h₁ h₂)
  have hp (p : Point m) (w : Witness m) (hw : belongs p w) : G.Adj (F (.inl p)) (F (.inr w)) := by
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

end KWZ.Family
