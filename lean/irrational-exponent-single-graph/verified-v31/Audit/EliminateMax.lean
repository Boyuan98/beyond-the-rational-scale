module

public import Audit.EliminatePadding

/-! Maximise the number of equation rows in an invertible padded matrix. For one additional equation the evaluated determinant vanishes, but replacing its row by any vector not annihilating B can give a nonzero minor. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Eliminate
open Finset Matrix
open scoped Classical
variable {K : Type} [Field K] {v : ℕ}

theorem swap_row (A : Fin v → Row v K) (t : Tag v) (i j : Fin v) (hj : t j≠none)
    (e : Row v K) :
    (pad (changeTag t i j) A).updateRow j e =
      ((pad t A).updateRow i e).submatrix (Equiv.swap i j) id := by
  ext l r
  by_cases hlj : l=j
  · subst l
    simp
  by_cases hli : l=i
  · subst l
    obtain ⟨m,hm⟩ := Option.ne_none_iff_exists'.mp hj
    simp [updateRow_apply,changeTag,hlj,Ne.symm hlj,pad,hm]
  simp [updateRow_apply,changeTag,hlj,hli,pad,Equiv.swap_apply_of_ne_of_ne hli hlj]

theorem maximum (A : Fin v → Row v K) :
    ∃ t : Tag v, (pad t A).det≠0 ∧
      ∀ t' : Tag v, (active t).card < (active t').card → (pad t' A).det=0 := by
  let s := univ.filter (fun t : Tag v => (pad t A).det≠0)
  have hs : s.Nonempty := ⟨some,by simp [s,pad_unit]⟩
  obtain ⟨t,ht,hmax⟩ := s.exists_max_image (fun t => (active t).card) hs
  refine ⟨t,(mem_filter.mp ht).2,fun t' ht' => ?_⟩
  by_contra hn
  exact ht'.not_ge (hmax t' (mem_filter.mpr ⟨mem_univ _,hn⟩))

theorem singular (hv : 0<v) (A e : Fin v → Row v K) (B : Row v K)
    (ha : ∀ i, A i ⬝ᵥ B=0) (he : ∀ i, e i ⬝ᵥ B≠0) :
    ∃ (t : Tag v) (j : Fin v), t j=none ∧
      (pad t A).det=0 ∧ ((pad t A).updateRow j (e j)).det≠0 := by
  obtain ⟨t,ht,hmax⟩ := maximum A
  have hne : ∀ i, pad t A i ⬝ᵥ B≠0 → t i≠none := by
    intro i hi h
    exact hi ((congrArg (fun r => r ⬝ᵥ B) (eq_row h A)).trans (ha i))
  obtain ⟨j,hj,_⟩ := exchange ht (he ⟨0,hv⟩)
  obtain ⟨i,hi,h⟩ := exchange ht (he j)
  refine ⟨changeTag t i j,j,by simp [changeTag],
    hmax _ (more (hne i hi) (hne j hj)),?_⟩
  rw [swap_row _ _ _ _ (hne j hj)]
  exact permute h _

end Turaudit.Eliminate
