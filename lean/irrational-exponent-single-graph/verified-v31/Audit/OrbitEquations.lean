module

public import Audit.OrbitEnergy

/-! For H mutually distinct orbits with prescribed values over the known field, each of the 117 coefficient rows loses H parameters. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.OrbitRows
open Finset Level Freedom
open scoped Classical
variable {F K H : Type} [Field F] [Field K] [Algebra F K] {k n : ℕ} [Fintype H]

def Known (D : IntermediateField F K) (x : Level.Blocks k K) :=
  ∀ i, (x i).1 ∈ D ∧ (x i).2 ∈ D

def restrictTo (D : IntermediateField F K) (x : Level.Blocks k K) (h : Known D x) : Level.Blocks k D :=
  fun i => (⟨_,(h i).1⟩,⟨_,(h i).2⟩)

theorem tuple_coe (D : IntermediateField F K) (x : Level.Blocks k K) (h : Known D x) (t : Fin k) :
    algebraMap D K ∘ tuple (restrictTo D x h) t=tuple x t := by
  rw [tuple_map]
  rfl

def Apart [NeZero k] (x : H → Level.Blocks k K) :=
  ∀ i j u, tuple (x i) u = tuple (x j) 0 → i=j

theorem constrain [CharZero K] [NeZero k] (s : Finset K) (x : H → Level.Blocks k K)
    (hx : ∀ j, Known (span F s) (x j)) (hd : Apart x)
    (a : Param k n → K) (hn : Fintype.card H * k≤n)
    (i : Fin 117) (ha : ∀ j, energy a (x j) i ∈ span F s) :
    Fintype.card H ≤ Fintype.card (Word (Coord k) n) ∧
    Cost F s (Fintype.card (Word (Coord k) n)-Fintype.card H)
      (Set.range (fun w : Word (Coord k) n => a (i,w))) := by
  let D := span F s
  let y := fun j => restrictTo D (x j) (hx j)
  have hg (j : H) (t : Fin k) : algebraMap D K ∘ tuple (y j) t=tuple (x j) t :=
    tuple_coe .. 
  have hi : LinearIndependent D (fun j => row (n:=n) (tuple (y j))) := by
    apply independent _ 0 (by rwa [Fintype.card_fin])
    intro l j u h
    exact hd l j u (by rw [←hg l u,←hg j 0,h])
  apply equations s _ _ hi
  intro j
  apply Eq.mpr (congrArg (fun z => z∈D) ?_) (ha j)
  unfold energy
  apply sum_congr rfl
  intro w _
  change algebraMap D K (row (tuple (y j)) w)*a (i,w)=_
  rw [row_map]
  simp only [hg]

end Turaudit.OrbitRows
