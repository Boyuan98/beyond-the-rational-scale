module

public import Audit.NoMoves
public import Audit.UpperBridge

/-! Match the failure count in the first core with ordered moves in
one vertex type. No implicit change of sides or loss of multiplicities. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Low
open Finset SimpleGraph FinCount
open scoped Classical
variable {W U V : Type*} [Fintype W] (B : Glue.Block U V) (G : SimpleGraph W) (K : ℕ)

def star (e : Move W) := ∀ b, G.Adj e.w (point e b)

def moves (W : Type*) [Fintype W] : Finset (Move W) :=
  (univ : Finset ((Bool → W) × W × W)).image fun u => ⟨u.1,u.2.1,u.2.2⟩

theorem move_mem (e : Move W) : e ∈ moves W :=
  mem_image.mpr ⟨(e.r,e.z,e.w),mem_univ _,rfl⟩

def losses := (moves W).filter fun e => star G e ∧ ¬Glue.Available B G K (ends e)

def first (e : Move W) := (e.w,e.r false)

theorem in_losses {e : Move W} :
    e ∈ losses B G K ↔ star G e ∧ ¬Glue.Available B G K (ends e) := by
  rw [losses,mem_filter,and_iff_right (move_mem e)]

def shoot (x j : W) (u : Glue.samples G j × Glue.samples G j) : Move W :=
  ⟨fun b => if b then u.1.val else x,u.2.val,j⟩

theorem shoot_inj (x j : W) : Function.Injective (shoot G x j) := by
  intro a b h
  have hr : a.1.val=b.1.val := congrFun (congrArg Step.r h) true
  have hz : a.2.val=b.2.val := congrArg Step.z h
  exact Prod.ext (Subtype.ext hr) (Subtype.ext hz)

theorem count_at {x j : W} (ha : G.Adj j x) :
    Glue.failed B G K j x = (slice (losses B G K) first (j,x)).card := by
  unfold Glue.failed
  apply card_bij (fun a _ => shoot G x j a)
  · intro a h
    refine mem.mpr ⟨(in_losses _ _ _).mpr ⟨?_,(mem_filter.mp h).2⟩,rfl⟩
    rintro (_|(_|_))
    · exact (G.mem_neighborFinset _ _).mp a.2.property
    · exact ha
    · exact (G.mem_neighborFinset _ _).mp a.1.property
  · exact fun _ _ _ _ h => shoot_inj _ _ _ h
  · intro e he
    obtain ⟨hh,hf⟩ := mem.mp he
    obtain ⟨hs,hb⟩ := (in_losses _ _ _).mp hh
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj hf
    subst j
    subst x
    let y : Glue.samples G e.w := ⟨e.r true,(G.mem_neighborFinset _ _).mpr (hs (some true))⟩
    let z : Glue.samples G e.w := ⟨e.z,(G.mem_neighborFinset _ _).mpr (hs none)⟩
    refine ⟨(y,z),mem_filter.mpr ⟨mem_univ _,hb⟩,?_⟩
    have hx : (fun b : Bool => if b then y.val else e.r false)=e.r := by
      funext b;cases b <;> rfl
    unfold shoot
    rw [hx]

theorem failures_eq : Core.failures B G K = (losses B G K).card := by
  have hi : ∀ e ∈ losses B G K, first e ∈ Core.incidences G := fun _ he =>
    mem_filter.mpr ⟨mem_univ _,((in_losses _ _ _).mp he).1 (some false)⟩
  unfold Core.failures
  rw [FinCount.split hi]
  apply sum_congr rfl
  rintro ⟨j,x⟩ h
  exact count_at B G K (mem_filter.mp h).2

end Turaudit.Low
