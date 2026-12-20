module

public import Audit.WordDensity

/-! Colour each edge's requested locations. Blockers may contain its own endpoints or the five indices; those locations will be excluded by the cyclic walk itself. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Transport
open SimpleGraph Finset Boards Wire
open scoped Classical
variable {W : Type*} [Fintype W] {G : SimpleGraph W} {q K m : ℕ}
    {s : UnitScale} {T : Tables s G q} {i : Bool} {x y z a b : W}
variable {w : Spell W} {p r : Track W}
variable {e f : Arrow W} {S R : Finset (Arrow W)}
variable {N b₀ ρ : ℝ}
variable {F : Arrow W → Finset W} {c : W → Fin 3}

def sites (e : Arrow W) := ends e ∪ label e

def paint (e : Arrow W) (B : Finset W) (c : W → Fin 3) : Prop :=
  (∀ x ∈ ends e, c x=0) ∧ (∀ x ∈ label e, c x=1) ∧
    (∀ x ∈ B, x ∉ sites e → c x=2)

omit [Fintype W] in
theorem request (he : Clear e) {B : Finset W} (hb : B.card ≤ K) :
    FinCount.localRequest (paint e B) (K+9) := by
  let f : W → Fin 3 := fun x => if x ∈ ends e then 0 else if x ∈ label e then 1 else 2
  refine ⟨B ∪ sites e,f,?_,?_⟩
  · exact (card_union_le _ _).trans (Nat.add_le_add hb
      ((card_union_le _ _).trans (Nat.add_le_add (ends_size e) (label_size e))))
  intro g hg
  refine ⟨?_,?_,?_⟩
  · intro x hx
    rw [hg x (mem_union_right _ (mem_union_left _ hx))]
    simp [f,hx]
  · intro x hx
    have hn : x ∉ ends e := Finset.disjoint_left.mp he.clear.symm hx
    rw [hg x (mem_union_right _ (mem_union_right _ hx))]
    simp [f,hx,hn]
  · intro x hx hn
    have he : x ∉ ends e := fun h => hn (mem_union_left _ h)
    have hl : x ∉ label e := fun h => hn (mem_union_right _ h)
    rw [hg x (mem_union_left _ hx)]
    simp [f,he,hl]

def Painted (S : Finset (Arrow W)) (F : Arrow W → Finset W) (c : W → Fin 3) :=
  ∀ e ∈ S, paint e (F e) c

theorem colour (hs : ∀ e ∈ S, Clear e) (hb : ∀ e ∈ S, (F e).card ≤ K) :
    ∃ (R : Finset (Arrow W)) (c : W → Fin 3),
      R ⊆ S ∧ Painted R F c ∧ S.card ≤ R.card * 3^(K+9) := by
  obtain ⟨c,hc⟩ := FinCount.colour S (fun e => paint e (F e))
    (fun e he => request (hs e he) (hb e he))
  rw [Fintype.card_fin] at hc
  exact ⟨_,c,filter_subset _ _,fun _ h => (on_filter.mp h).2,hc⟩

omit [Fintype W] in
theorem Painted.separate (h : Painted S F c) (he : e∈S) (hf : f∈S) :
    Disjoint (ends e) (label f) := by
  rw [Finset.disjoint_left]
  intro x hx hy
  exact (show (0:Fin 3)≠1 by decide) (((h e he).1 x hx).symm.trans ((h f hf).2.1 x hy))

omit [Fintype W] in
theorem Painted.block (h : Painted S F c) (he : e∈S) (hf : f∈S)
    (hx : x∈sites f) (ho : x∉sites e) : x∉F e := by
  intro hb
  have ha := (h e he).2.2 x hb ho
  rcases mem_union.mp hx with hx|hx
  · exact (show (0:Fin 3)≠2 by decide) (((h f hf).1 x hx).symm.trans ha)
  · exact (show (1:Fin 3)≠2 by decide) (((h f hf).2.1 x hx).symm.trans ha)

end Turaudit.Transport
