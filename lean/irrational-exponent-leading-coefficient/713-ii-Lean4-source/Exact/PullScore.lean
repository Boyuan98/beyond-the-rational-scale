module

public import Exact.Pull

/-! Transport of the level polynomials through individually budgeted assignment tests. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Exact
open Finset Matrix Vectors PlaneModel Project Local Projective Level
open scoped Classical


namespace Pull
variable {k n m p b h : ℕ} [NeZero k] {R I J : Type} [Field R] {Y : Condition k}
    {x : I → Vec R} {j : J → Vec R} {τ : R ≃+* R}
    {Γ : Set (Scene Y R → Prop)} {V : Vec R ≃ₗ[R] Vec R}

omit [NeZero k] in
theorem pay (f : System k) :
    ∃ L : ℕ, ∀ {R I J : Type} [Field R] {Y : Condition k} {x : I → Vec R} {j : J → Vec R}
      {τ : R ≃+* R} {Γ : Set (Scene Y R → Prop)}, base Y x j ⊆ Γ → Named Γ τ →
      ∀ z : R × R, ∀ i : Fin 117, Witness Γ L (fun w =>
        w.φ (score f (twist τ z) i)=score f (twist (Outer.rot w.T) (viaPair w.φ z)) i) := by
  choose L hL using (fun i => QE.paid.{1} (f i))
  refine ⟨1+k+k*(univ.sup L)+(k*(3*k)),?_⟩
  intro R I J _ Y x j τ Γ hs ht z i
  let a (t : Fin k) := flatten (shift t (twist τ z))
  have h := ((field hs).sum univ (fun t => QE.value (a t) (f i))).both
    (Witness.each fun t => (hL i (field hs) (a t)).weaken (le_sup (mem_univ i)))
  rw [card_univ,Fintype.card_fin] at h
  apply (h.both (named_cycle hs ht z)).map
  intro w hw
  apply hw.1.1.trans
  apply sum_congr rfl
  intro t _
  rw [hw.1.2 t]

  have he : w.φ ∘ a t = flatten (shift t (twist (Outer.rot w.T) (viaPair w.φ z))) := by
    funext l
    rcases l with ⟨u,e⟩
    cases e
    · exact congrFun (congrFun hw.2 (t+u)) 0
    exact congrFun (congrFun hw.2 (t+u)) 1
  rw [he]

omit [NeZero k] in
theorem same_score (f : System k) :
    ∃ C : ℕ, ∀ {R I J : Type} [Field R] {x : I → Vec R} {j : J → Vec R}
      {τ : R ≃+* R} {V : Vec R ≃ₗ[R] Vec R} {p : ℕ} {Γ : Set (Scene (same f p) R → Prop)},
      base (same f p) x j ⊆ Γ → Named Γ τ → Witness Γ 1 (common _ V) →
      Cons Γ C → ∀ i r : I,
        score f (twist τ (coords V (x i)))=score f (twist τ (coords V (x r))) := by
  obtain ⟨L,hL⟩ := pay f
  refine ⟨(29+L)+(29+L)+1,?_⟩
  intro R I J _ x j τ V p Γ hs ht hv hc i r
  funext l
  have h (i : I) := (named hs hv hc (by omega) i).both (hL hs ht (coords V (x i)) l)
  apply (field hs).reflect hc (u:=(29+L)+(29+L)) _ le_rfl
  apply ((h i).both (h r)).map
  rintro w ⟨⟨hi,ei⟩,hr,er⟩
  obtain ⟨t,hw⟩ := w.ok.2
  rw [ei,er,hw _ hi,hw _ hr]

end Pull
end Turaudit.Exact
