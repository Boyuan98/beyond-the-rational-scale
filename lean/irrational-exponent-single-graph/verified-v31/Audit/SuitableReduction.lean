module

public import Audit.CertLocated

/-! A graph-theoretic reduction uniform in the entire class of finite field planes. Its upper implication requires only the model-side counting theorem. Model existence or a distribution result for primes is not required for this implication. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Suitable
open Finset Vectors Symbols Catalog Matrix
open scoped Classical
open SimpleGraph Filter
set_option exponentiation.threshold 50000
variable {k b J p₀ : ℕ} {c : ℝ} {C : Set Model}

abbrev obstruction (hk : Admissible k) (C : Set Model) (b : ℕ) :=
  forbidden hk C (Certificate.allowance b)

theorem threshold (b : ℕ) : 3≤Certificate.allowance b := by
  unfold Certificate.allowance
  omega

theorem shape_aux {U V P L : Type} [Fintype U] [Fintype V] [Fintype P] [Fintype L]
    (B : Glue.Block U V) (I : P → L → Prop)
    (h : Shape (Glue.final (Glue.triple B) I)) : Shape (labelGraph B I) :=
  Core.shape_numbered h

theorem free_aux {U V P L : Type} [Fintype U] [Fintype V] [Fintype P] [Fintype L]
    (B : Glue.Block U V) (I : P → L → Prop) {M : Model}
    (h : (Glue.final (Glue.triple B) I).Free (Inc.graph (PG.onLine M.r))) :
    (labelGraph B I).Free (Inc.graph (PG.onLine M.r)) :=
  Core.free_numbered.mpr h

theorem shape (hk : Admissible k) (C : Set Model) (b : ℕ) :
    Shape (obstruction hk C b) := by
  let ha := Wire.legal_of_k k (by have := hk.1; omega)
  exact shape_aux (Glue.small ha) _ (Wire.shape ha (rooted (list C (Certificate.allowance b))) _)

theorem free (hk : Admissible k) (b : ℕ) {M : Model} (hm : M∈C) :
    (obstruction hk C b).Free (Inc.graph (PG.onLine M.r)) := by
  let ha := Wire.legal_of_k k (by have := hk.1;omega)
  obtain ⟨h₁,h₂⟩ := rejected hm (Certificate.allowance b)
  exact free_aux (Glue.small ha) _ (M:=M) (Wire.avoids_F ha (book C (Certificate.allowance b))
    (positive C (threshold b)) M.r M.dim (fun _ _ => Iff.rfl) h₁ h₂)

theorem upper (h : Mass.Law.{0,0} k) (hk : Admissible k)
    (hd : Counting k (records C b)) : Upper (ex (obstruction hk C b)) (alpha k) := by
  let ha := Wire.legal_of_k k (by have := hk.1;omega)
  have hl : 2*k-1+1=2*k := by have := hk.1;omega
  let m := Certificate.allowance b
  let t := list C m
  exact h.upper_two hk.1 ha hl (I:=Wire.incidence (claims t) (trees t))
    ⟨(.inl .v,.inl .A),Or.inl rfl⟩ (Catalog.connected C m) hd
    (GeoMix.plane hk.1 (recognize (Certificate.read C (le_refl m))))

theorem reduction : ∀ᶠ k : ℕ in atTop, ∀ hk : Admissible k, ∀ (C : Set Model) (b : ℕ),
    Shape (obstruction hk C b) ∧
    (∀ M∈C, (obstruction hk C b).Free (Inc.graph (PG.onLine M.r))) ∧
    (Counting k (records C b) → Upper (ex (obstruction hk C b)) (alpha k)) := by
  filter_upwards [Mass.eventually_law.{0,0}] with k h
  exact fun hk C b => ⟨shape hk C b,fun _ hm => free hk b hm,upper h hk⟩

theorem choose (K : ℕ) :
    ∃ k, K<k ∧ ∃ hk : Admissible k,
      ∀ (C : Set Model) (b J p₀ : ℕ) (c : ℝ), 0<J → 0<c →
        Supply (models C) k J p₀ c → Counting k (records C b) →
        Core.Outcome (obstruction hk C b) k := by
  obtain ⟨k,hk,ha,hl⟩ := Mass.choose.{0,0} K
  refine ⟨k,hk,ha,?_⟩
  intro C b J p₀ c hJ hc hs hd
  exact Catalog.result hl ha (threshold b) hJ hc hs (Certificate.read C (le_refl _)) hd

end Turaudit.Suitable
