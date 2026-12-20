module

public import Audit.SliceAvoid

/-! Only seven k-tuples and the common level are shared. Each new masked input needs at most 117 generators, even when it repeats entries. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Slice
open Finset Level Freedom OrbitRows
open scoped Classical
variable {k n : ℕ} {K F : Type} [Field K] [Field F] [Algebra F K]

theorem count_aux (k : ℕ) : Fintype.card (Aux k)=7*k+117 := by
  simp [Aux,Axis]
  ring

theorem coordinate_known (D : IntermediateField F K) {d : Frame k K} {u : Fin k → K}
    (hd : ∀ i, d i ∈ D) (hu : ∀ j, u j ∈ D) : Known D (imageOf d u) := by
  have h (j : Fin k) (l : Fin 3) : atLine d u j l∈D :=
    add_mem (hd _) (mul_mem (hu _) (hd _))
  exact fun j => ⟨div_mem (h j _) (h j _),div_mem (h j _) (h j _)⟩

theorem place_known (D : IntermediateField F K) {c : Fin k → K} {v : Fin 117 → K}
    (hc : ∀ j, c j ∈ D) (hv : ∀ j, v j ∈ D) (m : Mask k) (i : Fin k) :
    place m c v i ∈ D := by
  rw [place]
  cases m i
  · exact hc i
  exact hv _

theorem generator {N : ℕ} (F : Type) [Field F] [Algebra F K]
    {a : Param k n → K} {b : Aux k → K} {m : Mask k} (x : Fin N → Fin k → K)
    (y : Fin N → Unit → K) (hp : ∀ i, trial a b m (x i) (y i)) :
    ∃ s : Finset K, s.card≤7*k+117+N*117 ∧
      (∀ i, Known (span F s) (imageOf (b ∘ Sum.inl) (x i))) ∧
      (∀ j i, energy a (imageOf (b ∘ Sum.inl) (x j)) i∈span F s) ∧
      ∀ i, Function.uncurry y i ∈ span F s := by
  choose v hv using fun i => (hp i).1.2
  let s := vals b ∪ vals (Function.uncurry v)
  have hb (i) : b i∈span F s := mem F (mem_union_left _ (mem_vals b i))
  have ht (i j) : v i j∈span F s :=
    mem F (mem_union_right _ (mem_vals (Function.uncurry v) (i,j)))
  have hu (i j) : x i j ∈ span F s := by
    rw [hv i]
    exact place_known _ (fun _ => hb _) (ht i) _ _
  refine ⟨s,?_,fun i => coordinate_known _ (fun _ => hb _) (hu i),?_,?_⟩
  · apply (card_union_le _ _).trans
    simpa only [count_aux,Fintype.card_prod,Fintype.card_fin] using
      Nat.add_le_add (card_vals b) (card_vals (Function.uncurry v))
  · intro j i
    rw [(hp j).1.1.2]
    exact hb _
  rintro ⟨i,⟨⟩⟩
  obtain ⟨j,hj⟩ := (hp i).2
  change y i () ∈ span F s
  rw [hj]
  exact hu i j

end Turaudit.Slice
