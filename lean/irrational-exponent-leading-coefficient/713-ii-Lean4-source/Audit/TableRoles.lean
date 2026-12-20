module

public import Audit.TableEntry

/-! Each frame role carries its own set of indices. These sets are pairwise disjoint and avoid both named base points. -/
@[expose] public section
set_option autoImplicit false
set_option exponentiation.threshold 50000
noncomputable section
namespace Turaudit.Boards
open SimpleGraph Finset Wire
open scoped Classical
variable {W : Type*} [Fintype W] {G : SimpleGraph W} {D d q : ℕ}
variable {s : UnitScale}
variable {T : Tables s G q} {j l x y a b z : W} {i r : Bool}
variable {f g : Wire.Frame}

def Tables.index (T : Tables s G q) (j : W) : Wire.Frame → W
 | .A => T.P.left j
 | .B => T.P.right j
 | .C => T.P.atLine j 2
 | .D => T.B.mark j

def Tables.indices (T : Tables s G q) (f : Wire.Frame) :=
  T.B.pool.image fun j => T.index j f

theorem Tables.index_mem : x ∈ T.indices f ↔ ∃ j ∈ T.B.pool, T.index j f=x := mem_image

theorem Tables.index_has (hj : j ∈ T.B.pool) (f : Wire.Frame) : T.index j f ∈ T.indices f :=
  Tables.index_mem.mpr ⟨j,hj,rfl⟩

theorem Tables.on_frame (h : x ∈ T.indices f) : G.Adj x (T.frame f) := by
  obtain ⟨j,hj,rfl⟩ := Tables.index_mem.mp h
  cases f
  · exact T.P.on_axis (T.B.sub hj) 0
  · exact T.P.on_axis (T.B.sub hj) 1
  · exact T.P.on_axis (T.B.sub hj) 2
  · exact T.B.on_line hj

theorem Tables.index_bound (T : Tables s G q) (f : Wire.Frame) :
    (T.indices f).card ≤ G.degree (T.frame f) := by
  rw [← card_neighborFinset_eq_degree]
  exact card_le_card fun _ hx => (G.mem_neighborFinset _ _).mpr (Tables.on_frame hx).symm

theorem Tables.separate (hx : x ∈ T.indices f) (hy : y ∈ T.indices g) (hne : f≠g) :
    x≠y := by
  obtain ⟨j,hj,rfl⟩ := Tables.index_mem.mp hx
  obtain ⟨l,hl,rfl⟩ := Tables.index_mem.mp hy
  have hj' := T.B.sub hj
  have hl' := T.B.sub hl
  cases f <;> cases g <;> first
    | exact False.elim (hne rfl)
    | exact T.P.disjoint hj' hl' (by decide)
    | exact T.B.no_axis hj hl' _
    | exact Ne.symm (T.B.no_axis hl hj' _)

theorem Tables.not_special (hx : x ∈ T.indices f) : x ≠ T.P.v ∧ x ≠ T.B.origin := by
  obtain ⟨j,hj,rfl⟩ := Tables.index_mem.mp hx
  have h (i : Fin 3) : T.P.atLine j i ≠ T.P.v ∧ T.P.atLine j i ≠ T.B.origin :=
    ⟨(T.P.arm j (T.B.sub hj) i).points.ne.symm,T.B.not_origin hj i⟩
  cases f
  · exact h 0
  · exact h 1
  · exact h 2
  exact ⟨fun he => T.B.off hj 0 (by rw [← show T.index j .D=T.B.mark j from rfl,he];exact T.base.1),
    T.B.no_axis hj T.B.valid 1⟩

end Turaudit.Boards
