module

public import Audit.RateExtract

/-! One common increasing subsequence for any finite set of positive, polynomially bounded counts. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.PowScale
open Filter Real Topology
open scoped Classical
variable {b : Base} {u v w : ℕ → ℕ} {a c d : ℝ} {j : ℕ}
variable {A : Type*} {f : A → ℕ → ℕ}

theorem extractOn (h : ∀ i, UpperRate b (f i) a)
    (hp : ∀ i, ∀ᶠ j in atTop, 0 < f i j) (U : Finset A) :
    ∃ (φ : ℕ → ℕ) (hφ : StrictMono φ), ∀ i ∈ U, ∃ r : ℝ, Rate (b.sub hφ) (f i ∘ φ) r := by
  induction U using Finset.induction_on with
  | empty => exact ⟨id,strictMono_id,fun i hi => False.elim (Finset.notMem_empty i hi)⟩
  | @insert i U _ ih =>
    obtain ⟨φ,hφ,hr⟩ := ih
    obtain ⟨ψ,hψ,c,hc⟩ := ((h i).subseq hφ).extract (hφ.tendsto_atTop.eventually (hp i))
    refine ⟨_,hφ.comp hψ,?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact ⟨_,hc⟩
    · obtain ⟨r,hh⟩ := hr j hj
      exact ⟨r,hh.subseq hψ⟩

theorem extractAll [Fintype A] (h : ∀ i, UpperRate b (f i) a)
    (hp : ∀ i, ∀ᶠ j in atTop, 0 < f i j) :
    ∃ (φ : ℕ → ℕ) (hφ : StrictMono φ) (r : A → ℝ), ∀ i, Rate (b.sub hφ) (f i ∘ φ) (r i) := by
  obtain ⟨φ,hφ,hr⟩ := extractOn h hp Finset.univ
  choose r hs using fun i => hr i (Finset.mem_univ i)
  exact ⟨φ,hφ,r,hs⟩

end Turaudit.PowScale
