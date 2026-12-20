module

public import Exact.Arcs

/-! A one-sided cut whose recovered portion keeps almost all incident edges. Both the starting set and the degree weights refer to the full ordinary host. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Exact
open SimpleGraph Finset LeafSupply Pairing Core Transport
open scoped Classical

variable {W : Type} [Fintype W] {G : SimpleGraph W} {U Z : Finset W} {x : W}
    {θ M : ℝ} {k n : ℕ}

def penalty (G : SimpleGraph W) (θ : ℝ) (U : Finset W) (x : W) :=
  if x∈U then (1-θ)*(G.degree x:ℝ) else 0
def margin (θ : ℝ) := θ^3/16
theorem margin_pos (h : 0<θ) : 0<margin θ := by unfold margin;positivity

namespace Trim

def bias (G : SimpleGraph W) (θ : ℝ) (U : Finset W) :=
  θ*vol G U - arcs G U U

theorem more (G : SimpleGraph W) (θ : ℝ) (hx : x∉U) :
    bias G θ (insert x U) =
      bias G θ U + θ*G.degree x - 2*((near G U x).card:ℝ) := by
  have ha (T : Finset W) : arcs G (insert x U) T =
      ((near G T x).card:ℝ)+arcs G U T := by
    rw [arcs,arcs,choice_sum,choice_sum,sum_insert hx]
  have he : near G (insert x U) x=near G U x := by
    ext y
    rw [near_iff,near_iff,mem_insert]
    by_cases h : y=x
    · simp [h]
    · simp [h]
  unfold bias vol
  rw [sum_insert hx,ha,he,arcs_symm G U (insert x U),ha]
  ring

theorem choice (G : SimpleGraph W) (Z : Finset W) (hu : θ≤1) :
    ∃ U⊆Z, 2*arcs G U U≤θ*vol G U ∧ θ*vol G Z≤3*vol G U := by
  obtain ⟨U,hu',hb⟩ := exists_max_image Z.powerset (bias G θ) ⟨∅,mem_powerset.mpr (empty_subset _)⟩
  have hs := mem_powerset.mp hu'
  have hd (x) (hx : x∈U) : 2*((near G U x).card:ℝ) ≤ θ*G.degree x := by
    have h := hb (U.erase x) (mem_powerset.mpr ((erase_subset _ _).trans hs))
    have he := more G θ (notMem_erase x U)
    rw [insert_erase hx] at he
    have hf : near G (U.erase x) x=near G U x := by
      ext y
      rw [near_iff,near_iff,mem_erase]
      by_cases h : y=x
      · simp [h]
      · simp [h]
    rw [hf] at he
    linarith
  have hl (x) (hx : x∈Z \ U) : θ*G.degree x ≤ 2*((near G U x).card:ℝ) := by
    obtain ⟨hz,hx'⟩ := mem_sdiff.mp hx
    have h := hb (insert x U) (mem_powerset.mpr (insert_subset hz hs))
    rw [more _ _ hx'] at h
    linarith
  refine ⟨U,hs,?_,?_⟩
  · rw [arcs,choice_sum,vol,mul_sum,mul_sum]
    exact sum_le_sum hd
  have hh : θ*vol G (Z \ U)≤2*arcs G (Z \ U) U := by
    rw [arcs,choice_sum,vol,mul_sum,mul_sum]
    exact sum_le_sum hl
  rw [arcs_symm] at hh
  have hm : arcs G U (Z \ U) ≤ vol G U :=
    (arcs_le le_rfl (Subset.rfl) (subset_univ _)).trans_eq (all_arcs _ _)
  rw [vol_partition G hs]
  nlinarith [mul_le_mul_of_nonneg_right hu (vol_nonneg G U)]

theorem reservoir (G : SimpleGraph W) (Z : Finset W) (hθ : 0<θ) (hu : θ≤1)
    (hZ : θ*M ≤ vol G Z) (hM : 0≤M) :
    ∃ U⊆Z, ∃ L : Finset W, Disjoint U L ∧ 2*margin θ*M + ∑ x,penalty G θ U x ≤
      (edges (G.between U L):ℝ) := by
  obtain ⟨U,hs,hd,hl⟩ := choice G Z hu
  refine ⟨U,hs,univ \ U,disjoint_sdiff_self_right,?_⟩
  have he : ∑ x,penalty G θ U x = (1-θ)*vol G U := by
    unfold penalty vol
    rw [←sum_filter,show univ.filter (fun x => x∈U)=U by ext;simp,mul_sum]
  have hh : θ^3*M ≤ 3*(θ*vol G U) := by
    have ht := mul_le_mul_of_nonneg_left hZ hθ.le
    have hv := mul_le_mul_of_nonneg_left (ht.trans hl) hθ.le
    linarith
  rw [he,cut_count G disjoint_sdiff_self_right]
  unfold margin
  linarith [arcs_left G U,show 0≤θ^3*M by positivity]

end Trim
end Turaudit.Exact
