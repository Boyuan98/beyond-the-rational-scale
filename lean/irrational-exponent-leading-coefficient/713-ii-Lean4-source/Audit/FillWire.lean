module

public import Audit.LocalPath

/-! From fixed trees, right vertices, link colours and the one-use
replacement estimates to the simultaneous ordinary graph embedding.
K need not be larger than the number of vertices in H at this stage. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Wire
open Selector Finset SimpleGraph
open scoped Classical
variable {n : ℕ} {A X E P L Q M : Type*}
  {D : Specs n A X} {t : Forest X E P L} {J : Q → M → Prop}
  {U : Table J} {k : Stable n A X E → Q} {y : P → Q} {r : L → M}

structure Fixed (D : Specs n A X) (t : Forest X E P L) (U : Table J)
    (k : Stable n A X E → Q) (y : P → Q) (r : L → M) : Prop where
  inj : Function.Injective k
  yinj : Function.Injective y
  rinj : Function.Injective r
  apart : ∀ i j, k i ≠ y j
  off : ∀ f j, U.fr f ≠ r j
  frame : ∀ i f, takes D (stable i) f → J (k i) (U.fr f)
  valid : ∀ e b, leafImage t k e b ∈ U.tab
  leaf : ∀ e b j, U.line (leafImage t k e b) ≠ r j
  root : ∀ e p, t.root e = some p → J (y p) (U.line (leafImage t k e false))
  parent : ∀ p j, t.parent p = some j → J (y p) (r j)

structure Private (D : Specs n A X) (U : Table J) (k : Stable n A X E → Q)
    (c : Pos n A X → Bool → Q) : Prop where
  frame : ∀ i b f, takes D (Index.priv (E:=E) i b) f → J (c i b) (U.fr f)
  explicit : ∀ p, (c (expose p) false,k (.right p),c (expose p) true) ∈ U.tab

theorem combined (h : Fixed D t U k y r) (c : Pos n A X → Bool → Q) (hc : Private D U k c)
    (g : Use n A X → Piece → Q)
    (hg : ∀ u, ready D t U k u (c (source D u)) (c (target D u)) (g u)) :
    (∀ i f, takes D i f → J (assignment k c g i) (U.fr f)) ∧
    ∀ o, map3 (assignment k c g) (triple D t o) ∈ U.tab := by
  constructor
  · intro i f
    obtain ⟨w,rfl⟩ := (roster (n:=n) (A:=A) (X:=X) (E:=E)).symm.surjective i
    change takes D (put w) f → J (assignment k c g (put w)) (U.fr f)
    rcases w with s|⟨p,b⟩|⟨u,z⟩
    · rw [put,assigned_stable]; exact h.frame s f
    · exact hc.frame p b f
    · rw [put,assigned_part]; exact (hg u).1 z f
  · rintro (⟨e,b⟩|p|⟨u,i,b⟩|⟨u,i,j⟩)
    · rw [assigned_leaf]; exact h.valid e b
    · rw [assigned_explicit]; exact hc.explicit p
    · rw [← local_coord]; exact (hg u).2.1 i b
    · rw [← local_step]; exact (hg u).2.2 i j

variable [Fintype A] [Fintype X] [Fintype E] [Fintype P]

theorem finish (h : Fixed D t U k y r) (S : Finset Q) (mark : U.reserves r S)
    (c : Pos n A X → Bool → Q) (hc : Private D U k c)
    (g : Use n A X → Piece → Q)
    (hg : ∀ u, ready D t U k u (c (source D u)) (c (target D u)) (g u))
    (hi : Function.Injective (Sum.elim (Function.uncurry c) (Function.uncurry g)))
    (hn : ∀ z, Sum.elim (Function.uncurry c) (Function.uncurry g) z ∉ load S k y) :
    Placed D t U S (assignment k c g) y r := by
  obtain ⟨hf,hv⟩ := combined h c hc g hg
  let w := Sum.elim (Function.uncurry c) (Function.uncurry g)
  have apart : ∀ i z, k i ≠ w z := by
    intro i z e
    apply hn z
    exact mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨i,mem_univ _,e⟩))
  have ha : Function.Injective (assignment k c g) :=
    (sum_inj h.inj hi apart).comp (roster (n:=n) (A:=A) (X:=X) (E:=E)).injective
  refine ⟨ha,h.yinj,h.rinj,?_,h.off,mark,?_,hf,hv,?_,?_,h.parent⟩
  · intro i j
    unfold assignment
    rw [Function.comp_apply]
    cases role i with
    | inl s => exact h.apart s j
    | inr z =>
      intro e
      exact hn z (mem_union_right _ (mem_image.mpr ⟨j,mem_univ _,e.symm⟩))
  · intro i hf'
    obtain ⟨z,hz⟩ := (flex_iff i).mp hf'
    rw [assignment,Function.comp_apply,hz]
    exact fun e => hn z (mem_union_left _ (mem_union_left _ e))
  · rintro (⟨e,b⟩|p|⟨u,i,b⟩|⟨u,i,j⟩) ho l
    · rw [assigned_leaf]; exact h.leaf e b l
    all_goals exact False.elim ho
  · intro e p he
    rw [assigned_leaf]
    exact h.root e p he

variable [Fintype L] [Nonempty Q]

theorem fill (h : Fixed D t U k y r) (K : ℕ)
    (size : Fintype.card (Vertices n A X E P L) ≤ K)
    (O : Pos n A X → Type*) [∀ i, Fintype (O i)] [∀ i, Nonempty (O i)]
    (c : ∀ i, O i → Bool → Q)
    (key : ∀ i b, Function.Injective (fun z => c i z b))
    (apart : ∀ i z, Function.Injective (c i z))
    (hc : ∀ f : ∀ i, O i, Private D U k (fun i => c i (f i)))
    (many : ∀ i, Sample.budget (Pos n A X) (Use n A X) * (4+2*K) ≤ Fintype.card (O i))
    (rare : ∀ u, Sample.small (Sample.budget (Pos n A X) (Use n A X))
      (fun z : O (source D u) × O (target D u) =>
        ¬ Sample.valid K (ready D t U k u (c _ z.1) (c _ z.2)))) :
    H D t ⊑ Inc.graph J := by
  obtain ⟨S,hs,mark⟩ := U.reserve r
  have sz := (space S k y hs).trans size
  have hm : ∀ i, Sample.budget (Pos n A X) (Use n A X) * (4+2*(load S k y).card)
      ≤ Fintype.card (O i) := fun i => (Nat.mul_le_mul_left _ (by omega)).trans (many i)
  obtain ⟨f,g,hg,hi,hn⟩ := Sample.realize K (load S k y) _ _ (distinct_uses D) c
    key apart (ready D t U k) sz hm rare
  exact ⟨(finish h S mark _ (hc f) g hg hi hn).copy⟩

end Turaudit.Wire
