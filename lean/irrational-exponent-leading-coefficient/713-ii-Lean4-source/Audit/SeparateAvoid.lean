module

public import Audit.SeparateAffine

/-! A whole previous orbit, on either side of an accepted pair, forbids only finitely many new inputs. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Separation
open Finset Level Freedom OrbitRows
open scoped Classical
variable {k n d N : ℕ} {R S K F : Type} [CommRing R] [CommRing S] [Field K] [Field F] [Algebra F K]
variable [NeZero k] {b : Pair k K}

def touches (b : Pair k K) (z w : Input k K) :=
  ∃ e e', Meets (read (out b z e)) (read (out b w e'))

theorem touches.symm {z w : Input k K} (h : touches b z w) : touches b w z := by
  obtain ⟨e,e',h⟩ := h
  exact ⟨e',e,h.symm⟩

theorem fixed_finite (h : InputFree b) (w : Input k K) (e e' : Bool) :
    {z | Open (out b z e) ∧ Meets (read (out b z e)) (read (out b w e'))}.Finite := by
  apply Set.Finite.of_finite_image (f:=fun z => read (out b z e))
  · apply (finite_meets (read (out b w e'))).subset
    rintro _ ⟨z,hz,rfl⟩
    exact hz.2
  exact fun _ hz _ hw => inject h hz.1 hw.1

theorem blocked (h : InputFree b) (s : Finset (Input k K)) :
    {z | (∀ e, Open (out b z e)) ∧ ∃ w∈s, touches b z w}.Finite := by
  have ht := s.finite_toSet.biUnion fun w _ => Set.finite_iUnion fun e =>
    Set.finite_iUnion fun e' => fixed_finite h w e e'
  apply ht.subset
  rintro z ⟨hz,w,hw,e,e',he⟩
  exact Set.mem_iUnion₂.mpr ⟨w,hw,Set.mem_iUnion₂.mpr ⟨e,e',hz e,he⟩⟩

end Turaudit.Separation
