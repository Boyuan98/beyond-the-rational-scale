module

public import Audit.PlaneSupply
public import Audit.SuitableReduction

/-! The obstacle depends on k, the geometric condition and a local test budget. Its lower bounds need no counting or high-codegree assumption. The ordinary prime estimate applies to the enlarged model class. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.PlaneModel
open Finset Module Catalog Vectors Matrix SimpleGraph
open scoped Classical
open Suitable
variable {k p₀ : ℕ} {Y : Condition k}

abbrev fixed (hk : Admissible k) (Y : Condition k) (b : ℕ) :=
  obstruction hk (classOf Y) b

theorem avoids (hk : Admissible k) (b : ℕ) :
    ∀ n G, models (classOf Y) n G → (fixed hk Y b).Free G := by
  rintro n G ⟨M,hm,hG⟩ hf
  exact free hk b hm (hf.trans hG)

variable (h : Abundant Y p₀) (hk : Admissible k) (b : ℕ)
include h

theorem Abundant.blocks :
    Blocks (ex (fixed hk Y b)) k 6 p₀ (1/8) := by
  apply blocks_of_model_supply (shape hk (classOf Y) b)
  intro j hj p hp
  obtain ⟨n,G,hn,hG,he⟩ := h.supply hk j hj p hp
  exact ⟨n,G,hn,avoids hk b n G hG,he⟩

theorem Abundant.losses :
    ∀ δ : ℝ, 0<δ → Lower (ex (fixed hk Y b)) (alpha k-δ) :=
  lower_all_losses (by have := hk.1;omega) (by decide) (by norm_num) (h.blocks hk b)

theorem Abundant.sharp (hw : UniformWindow k) :
    Lower (ex (fixed hk Y b)) (alpha k) :=
  lower_sharp (by have := hk.1;omega) (by decide) (by norm_num) (h.blocks hk b) hw

theorem Abundant.ordinary (hw : Aux.OrdinaryPNT) :
    Lower (ex (fixed hk Y b)) (alpha k) :=
  Aux.lower (by have := hk.1;omega) (by decide) (by norm_num)
    (shape hk (classOf Y) b) (h.extended hk) (avoids hk b) hw

end Turaudit.PlaneModel
