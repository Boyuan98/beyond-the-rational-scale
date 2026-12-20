module

public import Audit.BasisRows

/-! For simultaneous equations choose a single fixed-length list of actual input indices. Padding is by repetition only. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.BasisTest
open Finset Module Submodule MvPolynomial
open scoped Classical
variable {K I H X Y : Type} [Field K]

theorem pad {s : Finset I} {N : ℕ} (hs : s.card≤N) (i₀ : I) :
    ∃ f : Fin N → I, ∀ i∈s, ∃ j, f j=i := by
  let g : ↥s ↪ Fin N := Function.Embedding.nonempty_of_card_le
    (by rwa [Fintype.card_coe,Fintype.card_fin]) |>.some
  let f := Function.extend g Subtype.val (fun _ => i₀)
  exact ⟨f,fun i hi => ⟨g ⟨i,hi⟩,g.injective.extend_apply _ _ _⟩⟩

theorem sample [Fintype H] (p : H → Pattern X Y) :
    ∃ N : ℕ, ∀ {K I : Type} [Field K] (x : I → X → K) (_ : I),
      ∃ f : Fin N → I, ∀ y : Y → K,
        (∀ i j, specialized (x (f i)) y (p j)=0) →
        ∀ i j, specialized (x i) y (p j)=0 := by
  refine ⟨∑ j, (p j).support.card,?_⟩
  intro K I _ x i₀
  choose t ht he using fun j => one (p j) x
  have hs := card_biUnion_le.trans (sum_le_sum (s:=univ) (fun j _ => ht j))
  obtain ⟨f,hf⟩ := pad hs i₀
  refine ⟨f,?_⟩
  intro y hy i j
  apply he j y _ i
  intro l hl
  obtain ⟨v,rfl⟩ := hf l (mem_biUnion.mpr ⟨j,mem_univ _,hl⟩)
  exact hy v j

end Turaudit.BasisTest
