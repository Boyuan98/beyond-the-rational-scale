module

public import Audit.VectorNormal
public import Audit.CertJoint
public import Audit.Consistency

/-! The inverse of the common model-to-coordinate frame is the point projectivity in §2.1. The line action uses its inverse transpose. A field name is just a function value, with no homomorphism assumption. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Suitable
open Finset Vectors Symbols Catalog Matrix
open scoped Classical
variable {K P L : Type} [Field K] {M : Model} {C : Set Model} {b : ℕ}
    {x : P → Vec K} {j : L → Vec K}
    {S S' : Finset P} {T T' : Finset L} {F F' : Finset (Fact K)}

structure Assignment (K : Type) (M : Model) where
  φ : K → M.K
  U : M.V ≃ₗ[M.K] Vec M.K

def Assignment.point (a : Assignment K M) (v : Vec K) :=
  ∃ y, Rel (via a.φ v) (a.U (M.r.pt y))

def Assignment.line (a : Assignment K M) (v : Vec K) :=
  ∃ l, Rel (via a.φ v) (covector a.U (M.r.ln l))

def Fulfills (a : Assignment K M) (x : P → Vec K) (j : L → Vec K)
    (S : Finset P) (T : Finset L) (F : Finset (Fact K)) :=
  (∀ i∈S, a.point (x i)) ∧ (∀ l∈T, a.line (j l)) ∧ (∀ f∈F, f.holds a.φ)

def Feasible (C : Set Model) (x : P → Vec K) (j : L → Vec K)
    (S : Finset P) (T : Finset L) (F : Finset (Fact K)) :=
  ∃ M∈C, ∃ a : Assignment K M, Fulfills a x j S T F

def Compatible (C : Set Model) (b : ℕ) (x : P → Vec K) (j : L → Vec K) :=
  ∀ (S : Finset P) (T : Finset L) (F : Finset (Fact K)), S.card≤b → T.card≤b → F.card≤b → Feasible C x j S T F

theorem Feasible.down (h : Feasible C x j S T F)
    (hs : S'⊆S) (ht : T'⊆T) (hf : F'⊆F) : Feasible C x j S' T' F' := by
  obtain ⟨M,hm,a,hx,hj,hf'⟩ := h
  exact ⟨M,hm,a,fun i hi => hx i (hs hi),fun l hl => hj l (ht hl),fun f h => hf' f (hf h)⟩

def undo (a : Assignment K M.dual) : Assignment K M :=
  ⟨a.φ,Vectors.reverse (V:=M.V) (K:=M.K) a.U⟩

theorem dual {a : Assignment K M.dual} (h : Fulfills a x j S T F) :
    Fulfills (undo a) j x T S F := by
  refine ⟨?_,?_,h.2.2⟩
  · intro l hl
    obtain ⟨y,hy⟩ := h.2.1 l hl
    exact ⟨y,hy⟩
  intro i hi
  obtain ⟨y,hy⟩ := h.1 i hi
  refine ⟨y,?_⟩
  exact Eq.mpr (congrArg (fun v : Vec M.K => Rel (via (undo a).φ (x i)) v)
    (reverse_covector (V:=M.V) (K:=M.K) a.U (M.r.ln y))) hy

theorem orient (h : ∀ (S : Finset P) (T : Finset L) (F : Finset (Fact K)), S.card≤2*b → T.card≤2*b → F.card≤2*b →
    Feasible C x j S T F ∨ Feasible C j x T S F) :
    Compatible C b x j ∨ Compatible C b j x := by
  by_contra he
  have ⟨h₁,h₂⟩ := not_or.mp he
  unfold Compatible at h₁ h₂
  push Not at h₁ h₂
  obtain ⟨S,T,F,hs,ht,hf,hx⟩ := h₁
  obtain ⟨T',S',F',ht',hs',hf',hj⟩ := h₂
  rcases h (S∪S') (T∪T') (F∪F')
    ((card_union_le _ _).trans (by omega)) ((card_union_le _ _).trans (by omega))
    ((card_union_le _ _).trans (by omega)) with g|g
  · exact hx (g.down subset_union_left subset_union_left subset_union_left)
  exact hj (g.down subset_union_right subset_union_right subset_union_right)

end Turaudit.Suitable
