module

public import Audit.PerturbScale

/-! Select one labelled polynomial system in the recovered field and extend consistency by its finite-fibre assertion. This step precedes all requests on the resulting rich set. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Perturb
open Finset Matrix Fibre Slice OrbitRows
open scoped Classical
open Local Filter
variable {k n b m D Z u l : ℕ} {Ω : Type*}
    {Γ : Set (Ω → Prop)} {R : Type} [Field R] [Fintype R]
    {K : Ω → Type} [∀ ω, Field (K ω)] {θ : ∀ ω, R → K ω}
    {A : ∀ ω, Gate k n (K ω)} {V : Finset R}
variable [NeZero k]

def need (k b m D Z u l : ℕ) :=
  detectCost Z u+(Z+1)*budget k b m D u l

theorem Access.prepare (h : Access Γ θ A V u)
    (hm : 1<m) (hd : Detects k n Z) (hs : Search k n b m D)
    (hp : ∀ ω, D<ringChar (K ω)) (hz : Z<V.card)
    (he : Enough k b (Fintype.card (Attempt k b m D)) (Fintype.card R))
    (hv : (Fintype.card R:ℝ)^(beta k)≤V.card)
    (hc : Cons Γ (need k b m D Z u l)) :
    ∃ (Δ : Set (Ω → Prop)) (p : Rows b m R), Γ ⊆ Δ ∧ Cons Δ l ∧
      accepted A θ p∈Δ ∧ Fintype.card R<(rich V p).card^(3*k) ∧
      ∃ ζ, (fun ω => (A ω).σ (θ ω ζ)≠θ ω ζ)∈Δ := by
  obtain ⟨ζ,hζ⟩ := h.pin (b:=budget k b m D u l) hd hz hc
  obtain ⟨ho,ht⟩ := he V.card hv
  obtain ⟨p,hp'⟩ := simultaneous hm ζ V ho
  let E := fun ω => (A ω).σ (θ ω ζ)≠θ ω ζ
  have he : Γ ⊆ insert E Γ := Set.subset_insert _ _
  obtain ⟨v,hv'⟩ := (h.extend he).choose hs hp p ζ
    (old (Set.mem_insert _ _) (by decide)) hζ
  exact ⟨_,_,he.trans (Set.subset_insert _ _),hv',Set.mem_insert _ _,ht _ (hp' v),
    ζ,Set.mem_insert_of_mem _ (Set.mem_insert _ _)⟩

omit [NeZero k] in
theorem prerequisites (hk : 10^40<k) (hb : b*117+1=k) (m D Z : ℕ) :
    ∀ᶠ q : ℕ in atTop, Enough k b (Fintype.card (Attempt k b m D)) q ∧
      ∀ v : ℕ, (q:ℝ)^(beta k)≤v → Z<v := by
  have ht := (tendsto_rpow_atTop (scale_exponents hk).1).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [enough (by omega) hb (Fintype.card (Attempt k b m D)),
    ht.eventually (eventually_gt_atTop (Z:ℝ))] with q he hq
  exact ⟨he,fun v hv => Nat.cast_lt.mp (lt_of_lt_of_le hq hv)⟩

end Turaudit.Perturb
