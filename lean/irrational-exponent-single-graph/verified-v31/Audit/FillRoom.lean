module

public import Audit.FillActive

/-! A common exclusion budget for all partial replacements. Its threshold depends only on the sizes of the fixed finite tests. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.ForestFill
open SimpleGraph Finset Transport Boards Routing Selector LeafSupply
open scoped Classical
open Filter
variable {A X E P L W : Type*} {n : ℕ} {D : Specs n A X} {t : Wire.Forest X E P L}
    {B : Wire.Family D t} {i : Fin n} {f : E → Leaf W} {u : X → W} {y : P → W} {r : L → W}
variable [Fintype W] {G : SimpleGraph W} {q K : ℕ} {s : UnitScale} {T : Tables s G q}
    {N h : ℝ} {R Z Y M : Finset W} {a : W}
variable {p : Plan (Routing.comp T K N) N} {x : X → ↥p.W} {V : Finset (↥p.W)}
variable [Fintype X] [Fintype E] [Fintype P] [Fintype L]

def cost (X E P L : Type*) [Fintype X] [Fintype E] [Fintype P] [Fintype L] :=
  Fintype.card X + Fintype.card E*6 + Fintype.card P + Fintype.card L

def Room (X E P L : Type*) [Fintype X] [Fintype E] [Fintype P] [Fintype L] (N : ℝ) :=
  6*(cost X E P L:ℝ) < threshold N

theorem eventual_room (X E P L : Type*) [Fintype X] [Fintype E] [Fintype P] [Fintype L] :
    ∀ᶠ v : ℕ in atTop, Room X E P L (Real.sqrt v) := by
  have hx := Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  exact hx.eventually ((tendsto_rpow_atTop (by norm_num : 0<(2:ℝ)/5)).eventually
    (eventually_gt_atTop (6*(cost X E P L:ℝ))))

theorem Room.bound (h : Room X E P L N) {m : ℕ} (hm : m≤cost X E P L) :
    6*(m:ℝ)<threshold N :=
  lt_of_le_of_lt (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hm) (by norm_num : (0:ℝ)≤6)) h

theorem Room.simple (h : Room X E P L N) {m : ℕ} (hm : m≤cost X E P L) :
    (m:ℝ)<threshold N := by linarith [h.bound hm,Nat.cast_nonneg (α:=ℝ) m]

theorem Room.pick (h : Room X E P L N) {Q : Type*} {U F : Finset Q}
    (hu : threshold N ≤ (U.card:ℝ)) (hf : F.card ≤ cost X E P L) :
    ∃ z∈U, z∉F := by
  by_contra! he
  have hs : U ⊆ F := fun z hz => he z hz
  exact (h.simple hf).not_ge (hu.trans (Nat.cast_le.mpr (card_le_card hs)))

def used {I Q : Type*} [Fintype I] (f : I → Q) := univ.image f

theorem present {I Q : Type*} [Fintype I] (f : I → Q) (j : I) : f j∈used f :=
  on_image.mpr ⟨j,mem_univ _,rfl⟩

theorem few {I Q : Type*} [Fintype I] (f : I → Q) : (used f).card ≤ Fintype.card I :=
  card_image_le.trans_eq card_univ

theorem absent {I Q : Type*} [Fintype I] {f : I → Q} {z : Q}
    (h : z∉used f) (j : I) : z≠f j := fun he => h (he.symm ▸ present f j)

def taken (T : Tables s G q) (f : E → Leaf W) := used fun z : E × Fin 6 => fields T z.2 (f z.1)

theorem taken_small : (taken T f).card ≤ Fintype.card E*6 := by
  unfold taken
  exact (few _).trans_eq (by rw [Fintype.card_prod,Fintype.card_fin])

theorem in_taken (e : E) (d : Fin 6) : fields T d (f e) ∈ taken T f :=
  present (fun z : E × Fin 6 => fields T z.2 (f z.1)) (e,d)

end Turaudit.ForestFill
