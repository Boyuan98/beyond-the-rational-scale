module

public import Audit.SeparateInteger
public import Audit.ThinGridCount

/-! A uniform finite grid estimate for simultaneous incidence with any two levels. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Separation
open Finset Level Freedom OrbitRows
open scoped Classical
variable {k n d N : ℕ} {R S K F : Type} [CommRing R] [CommRing S] [Field K] [Field F] [Algebra F K]
variable [NeZero k] {b : Pair k K} {a : Param k n → K}
    {π : Fin d → Coord k} {c : Bool}

theorem estimate (k n d : ℕ) [NeZero k] (hd : 0<d) :
    ∃ B : ℕ, ∀ (K : Type) [Field K] [IsAlgClosed K]
      (a : Param k n → K) (b : Pair k K) (E : Finset K) (S : Finset (Coord k → K)),
      Separates d a → Valid b → 0<E.card →
      (∀ z∈S, ∀ i, z i∈E) → (∀ z∈S, ∀ e, Accept a b z e) →
      S.card≤B*E.card^(d-1) := by
  obtain ⟨D,hD⟩ := bound k n d
  refine ⟨(D+1)^Fintype.card (Coord k),?_⟩
  intro K _ _ a b E S ha hb he hs hh
  apply ThinGrid.bound he hs _ hd
  intro π
  obtain ⟨p,hp,ht,h⟩ := hD K a b ha hb π
  exact ⟨p,hp,ht,fun z hz => h _ ⟨z,hh z hz,rfl⟩⟩

end Turaudit.Separation
