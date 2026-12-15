import KWZ.Splice
import KWZ.LongCycle

/-! # A forbidden graph rules out too many mismatched short trials -/
namespace KWZ.Short
open SimpleGraph Uniform
noncomputable section

variable {X : Type} [Fintype X] [Nonempty X] {G : SimpleGraph X} {m : ℕ} {z ε : ℝ}

theorem rare (hg : Family.ScaleData m G z) (hp : 0 < ε)
    (hb : (↑(m-1):ℝ)^2 * (4*6*2^40) < ε*z) : rate (spoiled G) ≤ ε := by
  by_contra! hr
  have hl := hg.long
  obtain ⟨r,hr'⟩ := hg.odd
  let p := m-2
  have hm : m = p+2 := by unfold p;omega
  have hk : m-1 = 2*(r-1)+2 := by omega
  obtain ⟨c,hc⟩ := many_spoiled hg hp hk (by omega) hb hr
  rw [show m-1 = p+1 by omega] at hc
  obtain ⟨a,v,e,hv⟩ := trail_of_cycle hc
  exact hv.embeds (by omega) (hm ▸ hg.free)

end
end KWZ.Short
