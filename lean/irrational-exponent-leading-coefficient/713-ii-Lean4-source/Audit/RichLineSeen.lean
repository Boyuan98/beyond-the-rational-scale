module

public import Audit.RichLineAccess

/-! From the original local point, line and field tests of the common-level class, recover a nonidentity automorphism of period dividing k. The cutoff does not depend on the consistency level needed later. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.RichLine
open Finset Matrix Vectors PlaneModel Project Local
open scoped Classical
open OrbitRead OrbitRows

def Reads {k : ℕ} (Y : Condition k) :=
  ∀ l : ℕ, ∃ L q : ℕ, ∀ (R I J : Type) [Field R] [Fintype R] [Fintype I] [Fintype J]
    (x : I → Vec R) (j : J → Vec R) (i : J),
    q≤Fintype.card R → Faithful x → Faithful j →
    Rich k x j i → Cons (base Y x j) L → Seen Y x j l

theorem reads {k n c : ℕ} [NeZero k] (hk : Admissible k)
    {f : Param k n → ℤ} (hs : Sliced f c) :
    ∃ p : ℕ, ∀ C : ℕ, p≤C → Reads (Level.same (toSystem f) C) := by
  obtain ⟨p,q,h⟩ := selection hk n
  refine ⟨max p c,?_⟩
  intro C hC l
  obtain ⟨L,ht⟩ := h 12 l
  have hg : Sliced f C := fun K _ _ hK => hs K (lt_of_le_of_lt (le_of_max_le_right hC) hK)
  refine ⟨L,q,?_⟩
  intro R I J _ _ _ _ x j i hq hx hj hr hc
  obtain ⟨V,A,ha,hσ,hv⟩ := access hg hx hj hr
  exact ht (Level.high _ (le_of_max_le_left hC)) hq ha hσ hv hc

theorem exists_reads {k : ℕ} [NeZero k] (hk : Admissible k) :
    ∃ (f : Level.System k) (p : ℕ), ∀ C : ℕ, p≤C → Reads (Level.same f C) := by
  let N := 7*k+118
  obtain ⟨f,c,hc⟩ := Slice.specialize k (N*k) N (by unfold N;omega) le_rfl
  exact ⟨toSystem f,reads hk hc⟩

end Turaudit.RichLine
