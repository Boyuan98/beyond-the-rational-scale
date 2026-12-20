module

public import Exact.Reservoir
public import Exact.Clearance

/-! Return the local chart to the original vertex set with all directional losses accounted for. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Exact
open SimpleGraph Finset LeafSupply Pairing Core Transport PlaneModel Real Filter
open scoped Classical

variable {V W : Type} [Fintype V] [Fintype W] {H : SimpleGraph V} {G : SimpleGraph W}
    {S T : Finset V} {J : SimpleGraph W} {θ u t : ℝ} {k B n b : ℕ}

def dust (n : ℕ) := (n:ℝ)*threshold (sqrt n)
def noise (n : ℕ) := (n:ℝ)^(1.255:ℝ)

theorem dust_small {θ : ℝ} (hk : 240≤k) (ht : 0<θ) :
    ∀ᶠ n : ℕ in atTop, dust n + noise n ≤ θ*mass k n := by
  have ha := alpha_large hk
  have hp : 0<θ/2 := by positivity
  filter_upwards [eventually_gt_atTop 0,dominates 1 hp (by linarith : (1.2:ℝ)<alpha k),
    dominates 1 hp (by linarith : (1.255:ℝ)<alpha k)] with n hn h₁ h₂
  have he : dust n=(n:ℝ)^(1.2:ℝ) := by
    unfold dust LeafSupply.threshold
    rw [Real.sqrt_eq_rpow,← Real.rpow_mul (Nat.cast_nonneg n),mul_comm,
      ←Real.rpow_add_one (by positivity : (n:ℝ)≠0)]
    norm_num
  rw [he]
  unfold noise mass
  linarith

omit [Fintype V] [Fintype W] in
theorem arcs_map (H : SimpleGraph V) (S T : Finset V) (f : V ↪ W) :
    arcs H S T ≤ arcs (H.map f) (S.map f) (T.map f) := by
  let g := Prod.map f f
  apply Nat.cast_le.mpr
  have hg : Function.Injective g := fun _ _ h => Prod.ext (f.injective (congrArg Prod.fst h)) (f.injective (congrArg Prod.snd h))
  apply card_le_card_of_injOn g _ hg.injOn
  rintro ⟨x,y⟩ h
  obtain ⟨hx,hy,hxy⟩ := mem_ends.mp h
  exact mem_ends.mpr ⟨mem_map_of_mem _ hx,mem_map_of_mem _ hy,map_adj_apply.mpr hxy⟩

omit [Fintype W] in
theorem line_charge (H : SimpleGraph V) (S : Finset V) (ht : 0≤t) :
    vol H S ≤ arcs H S (lines H S t) + (Fintype.card V:ℝ)*t := by
  rw [←all_arcs,arcs_symm H S univ,arcs_partition H _ (subset_univ (lines H S t)),
    arcs_symm H (lines H S t) S]
  apply add_le_add_right
  have hx : arcs H (univ \ lines H S t) S ≤ ((univ \ lines H S t).card:ℝ)*t :=
    choice_le (fun x hx => (lt_of_not_ge (mt line_iff.mpr (mem_sdiff.mp hx).2)).le)
  exact hx.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_univ _)) ht)

theorem recovery (H : SimpleGraph V) (G : SimpleGraph W) (f : V ↪ W)
    (hn : Fintype.card V≤n) (hs : ∀ x∈S,(1-θ)*(G.degree (f x):ℝ)≤H.degree x)
    (ht : T=lines H S (threshold (sqrt n))) :
    (1-θ)*vol G (S.map f) ≤ arcs (H.map f) (S.map f) (T.map f) + dust n := by
  have hl : (1-θ)*vol G (S.map f)≤vol H S := by
    rw [vol,vol,sum_map,mul_sum]
    exact sum_le_sum hs
  apply hl.trans
  rw [ht]
  have hp : 0≤threshold (sqrt n) := by unfold LeafSupply.threshold;positivity
  exact (line_charge H S hp).trans (add_le_add (arcs_map _ _ _ _)
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) hp))

structure Patch (k B : ℕ) (θ : ℝ) (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) where
  H : SimpleGraph (Fin n)
  T : Finset (Fin n)
  d : Bool
  sub : H≤G
  off : Disjoint S T
  large : fraction k (margin θ)*n ≤ S.card
  kept : (1-θ)*vol G S ≤ arcs H S T + dust n
  plane : View k B n (margin θ) H S T d

end Turaudit.Exact
