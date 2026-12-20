module

public import Audit.MassCleaning

/-! Choose the arithmetic parameter before the finite selector system. The proof of cleaning supplies the mass estimate for every resulting graph. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Wire
open Core Glue Selector
open scoped Classical
variable {P L A E X : Type} [Fintype P] [Fintype L] [Fintype A] [Fintype E] [Fintype X]
    {a n k J p₀ : ℕ} {c : ℝ} {R : Relation} {D : Specs n A X} {t : Forest X E P L}

theorem after_cleaning (hlaw : Turaudit.Mass.Law.{0,0} k) (hk : 10^40 < k)
    (ha : R0.Legal a) (hl : a+1=2*k) (B : Family D t) (hn : 0<n) (hJ : 0<J) (hc : 0<c)
    (s : Supply (fieldModels B) k J p₀ c)
    (hcount : Counting k R) (hp : PlaneGoal (incidence D t) (small ha) k R) :
    Fixed (small ha) (incidence D t) k :=
  same_graph ha hk hl B hn hJ hc s hcount hp
    (hlaw.mass ha hl (I:=incidence D t) ⟨(.inl .v,.inl .A),Or.inl rfl⟩)

theorem after_at (hlaw : Turaudit.Mass.Law.{0,0} k) (hk : Admissible k)
    (B : Family D t) (hn : 0<n) (hJ : 0<J) (hc : 0<c)
    (s : Supply (fieldModels B) k J p₀ c)
    (hcount : Counting k R)
    (hp : PlaneGoal (incidence D t) (small (legal_of_k k (by have := hk.1;omega))) k R) :
    OneWeak ∧ (UniformWindow k → OneSharp) := by
  have hk' := hk.1
  let ha := legal_of_k k (by omega)
  have h := after_cleaning hlaw hk' ha (by omega) B hn hJ hc s hcount hp
  obtain ⟨hw,hs⟩ := Fixed.at_k _ _ h
  exact ⟨⟨k,hk,hw⟩,fun he => ⟨k,hk,hs he⟩⟩

theorem choose_parameter (K : ℕ) :
    ∃ k, K<k ∧ Admissible k ∧
      ∀ (P L A E X : Type) [Fintype P] [Fintype L] [Fintype A] [Fintype E] [Fintype X]
        (a n J p₀ : ℕ) (c : ℝ) (R : Relation) (D : Specs n A X) (t : Forest X E P L)
        (ha : R0.Legal a), a+1=2*k → ∀ B : Family D t, 0<n → 0<J → 0<c →
        Supply (fieldModels B) k J p₀ c → Counting k R →
        PlaneGoal (incidence D t) (small ha) k R → Fixed (small ha) (incidence D t) k := by
  obtain ⟨k,hk,hadm,hl⟩ := Turaudit.Mass.choose.{0,0} K
  refine ⟨k,hk,hadm,?_⟩
  intro P L A E X _ _ _ _ _ a n J p₀ c R D t ha he B
  exact after_cleaning hl hadm.1 ha he B

end Turaudit.Wire
