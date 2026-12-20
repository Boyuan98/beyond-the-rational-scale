module

public import Audit.OrbitCombine
public import Audit.ProjectCounting

/-! The formula is independent of the assignment. The one witness of movement chosen before the polynomial trials ensures that the recovered automorphism is nontrivial. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.OrbitRead
open Finset Fibre Slice OrbitRows Perturb Local
open scoped Classical
open Project PlaneModel Vectors
variable {k n b m u l : ℕ} [NeZero k] {Y : Condition k}
    {R I J : Type} [Field R] [Fintype R] {x : I → Vec R} {j : J → Vec R}
    {Γ : Set (Scene Y R → Prop)} {V : Finset R}
    {A : ∀ w : Scene Y R, Gate k n w.T.K}

theorem observes (hk : 1<k)
    (h : Access Γ (K:=fun w => w.T.K) (fun w => w.φ) A V u)
    (hr : ∀ w, (A w).σ=Outer.rot w.T)
    (p : Rows b m R) (hp : accepted A (fun w => w.φ) p∈Γ)
    (ht : Fintype.card R<(rich V p).card^(3*k)) :
    Observes (query k n b m (3*k)) Γ (charge b m (3*k) u) := by
  obtain ⟨v,a,ha⟩ := packets ht
  refine ⟨a,fun w => pack (A w) (Perturb.named w.φ p) (w.φ ∘ v),?_⟩
  intro y
  apply (named_output hk h p hp v (a y) (ha y).1).map
  intro w hw
  rw [hr w,(ha y).2] at hw
  exact hw

def Seen (Y : Condition k) (x : I → Vec R) (j : J → Vec R) (l : ℕ) :=
  ∃ (Γ : Set (Scene Y R → Prop)) (τ : R ≃+* R),
    base Y x j ⊆ Γ ∧ Cons Γ l ∧ Named Γ τ ∧ τ^k=1 ∧ ∃ z, τ z≠z

omit [NeZero k] [Fintype R] in
theorem seen (hs : base Y x j ⊆ Γ) (hr : ∀ w, (A w).σ=Outer.rot w.T)
    (hm : ∃ ζ, (fun w => (A w).σ (w.φ ζ)≠w.φ ζ)∈Γ)
    (τ : R ≃+* R) (hc : Cons (Γ ∪ Set.range (action Y τ)) (l+Outer.budget k+2)) :
    Seen Y x j l := by
  have hs' := hs.trans (Set.subset_union_left (t:=Set.range (action Y τ)))
  have hn : Named (Γ ∪ Set.range (action Y τ)) τ := Project.named
  refine ⟨_,τ,hs',hc.reduce (by omega),hn,(phase hs' hn).period (hc.reduce (by omega)),?_⟩
  obtain ⟨ζ,hζ⟩ := hm
  refine ⟨ζ,fun e => ?_⟩
  have hw := (old (Set.mem_union_left _ hζ) (by decide : 1≤1)).both (hn ζ)
  obtain ⟨w,hw,hτ⟩ := hw.realize hc (by omega)
  unfold action at hτ
  rw [e] at hτ
  rw [hr w] at hw
  exact hw hτ

end Turaudit.OrbitRead
