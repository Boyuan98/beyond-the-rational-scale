module

public import Audit.Seed

/-! §9.4. Any one selected test can activate the same ordinary graph H.
Inputs: the fixed seed vertices, routes on values, and local quantitative
estimates for single words. No simultaneous-success hypothesis. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Wire
open Selector Finset SimpleGraph
open scoped Classical
variable {n : ℕ} {A X E P L V Q M W C : Type*}
  {D : Specs n A X} {t : Forest X E P L} {J : Q → M → Prop}
  {U : Table J} {k : Stable n A X E → Q} {y : P → Q} {r : L → M}
  {K : ℕ} {B : Alphabet V Q}
  [Fintype A] [Fintype X] [Fintype E] [Fintype P] [Fintype L]

theorem room (k : Stable n A X E → Q) (y : P → Q) :
    (load ∅ k y).card + Fintype.card (Pool n A X) ≤
      2*Fintype.card (Vertices n A X E P L) := by
  have h₁ := space (∅ : Finset Q) k y (L:=L) (by simp)
  have h₂ : Fintype.card (Pool n A X) ≤ Fintype.card (Stable n A X E) :=
    Fintype.card_le_of_injective _ code_injective
  have h₃ : Fintype.card (Stable n A X E) ≤ Fintype.card (Vertices n A X E P L) := by
    simp only [Vertices,Point,Line,Fintype.card_sum,Fintype.card_congr
      (roster (n:=n) (A:=A) (X:=X) (E:=E)),All]
    omega
  omega

variable {O : Q → Type*} [∀ x, Fintype (O x)] {c : ∀ x, O x → Bool → Q} [Nonempty Q]

theorem Seed.place (h : Seed D t U k y r)
    (H₀ : Offers D t U K B O c)
    (size : 2*Fintype.card (Vertices n A X E P L) ≤ K) (supply : enough B K)
    (f : Port n A X → V) (hf : Satisfies D (comparable B K) f)
    (right : ∀ i, ¬ privateOnly (.inl i) → k (.right (.inl i)) = B.val (f i)) :
    H D t ⊑ Inc.graph J := by
  obtain ⟨v,p,hv,hp,hn,hl⟩ := allocate B K D f hf supply (load ∅ k y) ((room k y).trans size)
  have hk : ∀ z s, p z ≠ k s := fun z s e => hn z
    (mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨s,mem_univ _,e.symm⟩)))
  have hy : ∀ z a, p z ≠ y a := fun z a e => hn z
    (mem_union_right _ (mem_image.mpr ⟨a,mem_univ _,e.symm⟩))
  have hb : ∀ a : Hidden n A X, J (endpoint p a) (U.fr .B) :=
    fun a => (H₀.at_pos hl (.inr a)).1
  have fixed := h.fixed hp hk hy hb (H₀.at_colour hl)
  have rv : ∀ i, ¬ privateOnly i → k (.right i) = B.val (v i) := by
    rintro (i|j) e
    · rw [hv]
      exact right i e
    · exact False.elim (e trivial)
  exact H₀.complete (by omega) hl fixed (join_right p rv) (join_colour p)

variable [Fintype W]

/-- The seed already includes the frame, the planted trees, the distinct
right variables and the three fresh visible switch values h,s₀,sₙ. -/
theorem assemble (seed : Seed D t U k y r)
    (H₀ : Offers D t U K B O c)
    (size : 2*Fintype.card (Vertices n A X E P L) ≤ K) (supply : enough B K)
    (R : Routes W V C (comparable B K)) (i : Fin n) (h : W) (x : X → W)
    (occurs : ∀ a, D.test a=i → Known R (D.kind a) (x ∘ D.arg a))
    (base : k (.right (.inl .h)) = B.val (R.base h))
    (first : k (.right (.inl (.s 0))) = B.val (R.U false h))
    (last : k (.right (.inl (.s (Fin.last n)))) = B.val (R.U true h))
    (vars : ∀ z, k (.right (.inl (.var z))) = B.val (R.base (x z))) :
    H D t ⊑ Inc.graph J := by
  obtain ⟨s,z,hs,hs',_,net⟩ := activate R D i h x occurs
  obtain ⟨f,hf,hbase,hstate,hvar,_⟩ := compile net
  apply seed.place H₀ size supply f hf
  rintro (_|j|a|⟨a,b⟩|⟨a,b⟩|⟨a,b,d⟩) he
  · rw [hbase];exact base
  · simp only [privateOnly] at he
    by_cases e : j.val=0
    · have ej : j=0 := Fin.ext e
      rw [ej,hstate]
      simpa [hs] using first
    · have ej : j=Fin.last n := Fin.ext (by simp;by_contra h'; exact he ⟨e,h'⟩)
      rw [ej,hstate]
      simpa [hs'] using last
  · rw [hvar]; exact vars a
  all_goals exact False.elim (he trivial)

end Turaudit.Wire
