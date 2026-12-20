module

public import Audit.QEParameters

/-! Arbitrary finite existential and universal blocks. Repeated use leaves a bounded system of zero tests on the original coefficients alone. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.QE
open Finset Polynomial
open scoped Classical
variable {R : Type} [CommRing R] {I : Type}

def Definable (P : Family R I) :=
  ∀ (S : Type) [CommRing S] (ι : R →+* S) (a : I → S),
    Visible (fun w : Env S => P w.K (w.φ.comp ι) (w.φ ∘ a))

variable {P : Family R I} (h : Definable P)
include h

theorem Definable.block (J : Finset I) :
    ∀ (S : Type) [CommRing S] (ι : R →+* S) (a : I → S), Visible (partialEval P J ι a) := by
  induction J using Finset.induction_on with
  | empty =>
    intro S _ ι a
    apply (h S ι a).iff
    intro w
    constructor
    · exact fun hp => ⟨_,fun _ _ => rfl,hp⟩
    rintro ⟨y,hy,hp⟩
    rw [show y=w.φ ∘ a from funext fun i => hy _ (notMem_empty i)] at hp
    exact hp
  | @insert i J _ ih =>
    intro S _ ι a
    exact (ih S[X] (Polynomial.C.comp ι) (slot a i)).exists.iff (step_iff P J i ι a)

theorem Definable.some [Finite I] :
    Visible (fun w : Env R => ∃ y, P w.K w.φ y) := by
  let : Fintype I := Fintype.ofFinite _
  apply (h.block univ R (RingHom.id R) (fun _ => 0)).iff
  intro w
  exact ⟨fun ⟨y,_,h⟩ => ⟨y,h⟩, fun ⟨y,h⟩ => ⟨y,by simp,h⟩⟩

theorem Definable.every [Finite I] :
    Visible (fun w : Env R => ∀ y, P w.K w.φ y) := by
  have hn : Definable (R:=R) (I:=I) (fun K _ _ ι a => ¬P K ι a) :=
    fun S _ ι a => (h S ι a).not
  exact hn.some.not.iff (fun w => by simp)

end Turaudit.QE
