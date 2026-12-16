module

public import Audit.FibreRecover

/-! The omitted coefficient rows are recovered by interpolation after each pinned output is recovered. Coefficients shared with the base field cost no new generators. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Fibre
open Finset Freedom OrbitRows Slice
open scoped Classical
variable {k n m b : ℕ} {K F : Type} [Field K] [Field F] [Algebra F K]
    {p : Coef k b m → K} {J T : Finset (Fin k)} {x : Fin m → Fin k → K}
    {y : Fin m → Unit → K} {c : Fin k → K}

theorem generate [IsAlgClosed K] {a : Param k n → K} {d : Frame k K} {t : Fin 117 → K}
    (h : Good a) (hd : Proper d)
    (ha : ∀ D : IntermediateField F K, ∀ i, a i∈D)
    (hD : ∀ D : IntermediateField F K, ∀ i, d i∈D)
    (ht : ∀ D : IntermediateField F K, ∀ i, t i∈D)
    (hT : T.card≤117) (hi : ∀ j∈J, Function.Injective (fun i => x i j))
    (hx : ∀ i, record (Box (Fits a d t p) J c) (x i) (y i)) :
    ∀ w, Sum.elim (Function.uncurry y) p w ∈ span F (vals (entries J T p c x)) := by
  let f := entries J T p c x
  let s := vals f
  let D := span F s
  have hv (i) : f i∈D := mem F (mem_vals f i)
  have hu (i j) : x i j∈D := by
    by_cases hj : j∈J
    · exact hv (.inr (.inl (i,⟨j,hj⟩)))
    rw [(hx i).1.2 j hj]
    exact hv (.inl ⟨j,mem_sdiff.mpr ⟨mem_univ _,hj⟩⟩)
  have hp (r j l) (hj : j∉J) : p (r,j,l) ∈ D :=
    hv (.inr (.inr (.inl (r,⟨j,mem_sdiff.mpr ⟨mem_univ _,hj⟩⟩,l))))
  have he (i r j) : run p (x i) r j∈D := by
    apply fill s h hd (ha D) (hD D) (ht D) hT ((hx i).1.1 r) _ j
    intro z hz
    by_cases hj : z∈J
    · exact hv (.inr (.inr (.inr (i,r,⟨z,mem_sdiff.mpr ⟨hj,hz⟩⟩))))
    exact eval_mem D (fun l => p (r,z,l)) _ (fun l => hp _ _ l hj) (hu _ _)
  rintro (⟨i,⟨⟩⟩|⟨r,j,l⟩)
  · obtain ⟨j,hj⟩ := (hx i).2
    change y i () ∈ D
    rw [hj]
    exact hu i j
  by_cases hj : j∈J
  · exact interpolation s (fun l => p (r,j,l)) _ (hi j hj)
      (fun i => hu i j) (fun i => he i r j) l
  exact hp _ _ _ hj

end Turaudit.Fibre
