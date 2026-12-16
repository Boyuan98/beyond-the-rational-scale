module

public import Audit.NeighbourMarks

/-! §11.4. Build F from a set of good vertices and a supply of pairs
on fresh common lines. For convenience reserve an entire fork for
each old point and retain only its first endpoint. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Glue
open Finset SimpleGraph
open scoped Classical
variable {U V P L W : Type*} [Fintype P] [Fintype L] [Fintype U] [Fintype V]
    (B : Block U V) (I : P → L → Prop) {G : SimpleGraph W}

def fork (G : SimpleGraph W) (good : W → Prop) (z : Fin 3 → W) :=
  good (z 0) ∧ good (z 1) ∧ G.Adj (z 0) (z 2) ∧ G.Adj (z 1) (z 2)

def indexFork : (Hub P L ⊕ L) → (P ⊕ L) × Fin 3
  | .inl (.inl p) => (.inl p,0)
  | .inl (.inr (l,false)) => (.inr l,0)
  | .inl (.inr (l,true)) => (.inr l,1)
  | .inr l => (.inr l,2)

omit [Fintype P] [Fintype L] in
theorem indexFork_inj : Function.Injective (indexFork (P:=P) (L:=L)) := by
  rintro ((p|⟨l,(_|_)⟩)|l) ((q|⟨j,(_|_)⟩)|j) <;> simp [indexFork]

theorem reserve_forks [Nonempty W] (good : W → Prop)
    (many : Sample.valid (avoidSize B I) (fork G good))
    (extend : ∀ t : Fin 3 → W, Function.Injective t → (∀ i, good (t i)) →
      Available (triple B) G (avoidSize B I) t) : final (triple B) I ⊑ G := by
  have budget : (∅ : Finset W).card + Fintype.card (P ⊕ L)*Fintype.card (Fin 3) ≤
      avoidSize B I := by
    have h := reserve_room (triple B) I
    simp only [card_empty,Fintype.card_fin,avoidSize]
    omega
  obtain ⟨g,hg,hi,_⟩ := Sample.place _ ∅ (fun _ : P ⊕ L => fork G good) budget (fun _ => many)
  let f := Function.uncurry g ∘ (indexFork (P:=P) (L:=L))
  have inj : Function.Injective f := hi.comp indexFork_inj
  have old : ∀ x j, spoke x j → G.Adj (f (.inl x)) (f (.inr j)) := by
    rintro (x|⟨l,b⟩) j he
    · exact False.elim he
    change l=j at he
    subst l
    cases b
    · exact (hg (.inr j)).2.2.1
    · exact (hg (.inr j)).2.2.2
  have av : ∀ e, Available (triple B) G (avoidSize B I) (fun i => f (.inl (pins I e i))) := by
    intro e
    apply extend
    · exact fun i j h => pins_inj I e (Sum.inl.inj (inj h))
    · intro i
      fin_cases i
      · exact (hg (.inl e.val.1)).1
      · exact (hg (.inr e.val.2)).1
      · exact (hg (.inr e.val.2)).2.1
  obtain ⟨q,_⟩ := placement f inj old av ∅ (by rw [card_empty,zero_add];unfold avoidSize Count;omega)
  exact ⟨q⟩

end Turaudit.Glue
