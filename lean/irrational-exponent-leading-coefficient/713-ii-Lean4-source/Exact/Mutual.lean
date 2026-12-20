module

public import Exact.Capture

/-! Exclusion of every dense mutual cut between sources of the same role. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Exact
open SimpleGraph Finset LeafSupply Pairing Core Transport PlaneModel Real Filter
open scoped Classical

set_option exponentiation.threshold 50000
variable {k B n b w : ℕ} {θ ε : ℝ} {Y : Condition k}
    {G : SimpleGraph (Fin n)} {S T : Finset (Fin n)}

namespace Patch
def shared (A : Patch k B θ G S) (D : Patch k B θ G T) :=
  arcs (A.H ⊓ D.H) (S ∩ D.T) (T ∩ A.T)

theorem rare (hk : Admissible k) (law : Mass.Law.{0,0} k) (hs : Strong Y b B)
    (hθ : 0<θ) (hε : 0<ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (G : SimpleGraph (Fin n)), Capped hk Y b G →
      ∀ S T : Finset (Fin n), ∀ (A : Patch k B θ G S) (D : Patch k B θ G T),
        A.d=D.d → shared A D ≤ ε*mass k n := by
  have hv : 0<ε/2 := by positivity
  filter_upwards [eventually_gt_atTop 0,Trim.clearance hk Y b law hv,
    View.collision hk.1 (margin_pos hθ) hv hs] with n hn hc hcl
  intro G hg S T A D he
  let X := S∩D.T
  let Z := T∩A.T
  let K := A.H ⊓ D.H
  let J := K.between X Z
  have hd : Disjoint X Z := A.off.mono inter_subset_left inter_subset_right
  have hj : J≤G := between_le.trans (inf_le_left.trans A.sub)
  by_contra! hh
  have hJ : 2*(ε/2)*mass k n + ∑ _ : Fin n,(0:ℝ) ≤ (edges J:ℝ) := by
    rw [sum_const_zero,add_zero,show 2*(ε/2)=ε by ring]
    unfold J
    rw [cut_count K hd]
    exact hh.le
  obtain ⟨w,H,f,hH,_⟩ := hc G J _ hg hj (between_isBipartite (disjoint_coe.mpr hd))
    (fun _ => le_rfl) hJ
  have hv' := mul_pos hv (degree_pos k hn)
  have ha := cut f hd (fun x => Nat.cast_pos.mp (hv'.trans_le (hH.2.2.2.2.1 x)))
  let P := fun x => f x∈X
  have ha' : View.Inside H P (emb f) A.H S A.T :=
    ⟨ha.split,fun x h => (mem_inter.mp (ha.src x h)).1,
      fun x h => (mem_inter.mp (ha.dst x h)).2,fun _ _ h => (ha.adj h).1⟩
  have hd' : View.Inside H (fun x => ¬P x) (emb f) D.H T D.T :=
    ⟨ha.flip.split,fun x h => (mem_inter.mp (ha.dst x h)).1,
      fun x h => (mem_inter.mp (ha.src x (not_not.mp h))).2,fun _ _ h => (ha.adj h).2⟩
  have hh' : View k B n (margin θ) D.H T D.T A.d := he.symm ▸ D.plane
  exact hcl A.d w H P (emb f) hH A.H D.H S A.T T D.T A.plane hh' ha' hd'

end Patch
end Turaudit.Exact
