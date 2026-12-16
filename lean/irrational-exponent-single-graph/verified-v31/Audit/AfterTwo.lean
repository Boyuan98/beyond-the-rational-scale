module

public import Audit.AfterCleaning
public import Audit.CleanTwo

/-! The numerical hypotheses on a cleaned host can always be taken with threshold two. This does not assume any separate mass estimate. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Wire
open Core Glue Selector
open scoped Classical
variable {P L A E X : Type} [Fintype P] [Fintype L] [Fintype A] [Fintype E] [Fintype X]
    {a n k J p₀ : ℕ} {c : ℝ} {R : Relation} {D : Specs n A X} {t : Forest X E P L}

theorem after_two (hlaw : Turaudit.Mass.Law.{0,0} k) (hk : 10^40 < k)
    (ha : R0.Legal a) (hl : a+1=2*k) (B : Family D t) (hn : 0<n) (hJ : 0<J) (hc : 0<c)
    (s : Supply (fieldModels B) k J p₀ c)
    (hcount : Counting k R) (hp : Plane (numbered (H D t)) k 2 R) :
    Fixed (small ha) (incidence D t) k := by
  exact conclude (small ha) (incidence D t) (k:=k) (by omega) hJ hc s
    (fieldModels_free ha B hn) (shape ha B.rooted D)
    (hlaw.upper_two hk ha hl (I:=incidence D t) ⟨(.inl .v,.inl .A),Or.inl rfl⟩
      (connected D t B.rooted) hcount hp)

theorem choose_two (K : ℕ) :
    ∃ k, K<k ∧ Admissible k ∧
      ∀ (P L A E X : Type) [Fintype P] [Fintype L] [Fintype A] [Fintype E] [Fintype X]
        (a n J p₀ : ℕ) (c : ℝ) (R : Relation) (D : Specs n A X) (t : Forest X E P L)
        (ha : R0.Legal a), a+1=2*k → ∀ B : Family D t, 0<n → 0<J → 0<c →
        Supply (fieldModels B) k J p₀ c → Counting k R →
        Plane (numbered (H D t)) k 2 R → Fixed (small ha) (incidence D t) k := by
  obtain ⟨k,hk,hadm,hl⟩ := Turaudit.Mass.choose.{0,0} K
  refine ⟨k,hk,hadm,?_⟩
  intro P L A E X _ _ _ _ _ a n J p₀ c R D t ha he B
  exact after_two hl hadm.1 ha he B

end Turaudit.Wire
