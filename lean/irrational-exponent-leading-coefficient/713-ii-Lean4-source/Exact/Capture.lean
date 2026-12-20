module

public import Exact.Patch

/-! One-sided capture in an ordinary host and exclusion of every dense mutual cut between sources of the same role. -/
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
def emb {H : SimpleGraph (Fin w)} (f : H.Copy G) : Fin w ↪ Fin n := ⟨f,f.injective⟩

theorem cut {H : SimpleGraph (Fin w)} (f : H.Copy (G.between S T))
    (hs : Disjoint S T) (hp : ∀ x,0<H.degree x) :
    View.Inside H (fun x => f x∈S) (emb f) G S T := by
  refine ⟨?_,fun x h => h,?_,fun x y h => (f.toHom.map_adj h).1⟩
  · intro x y h
    change f x∈S ↔ f y∉S
    rcases (f.toHom.map_adj h).2 with h|h
    · exact iff_of_true h.1 (disjoint_left.mp hs.symm h.2)
    · exact iff_of_false (disjoint_left.mp hs.symm h.1) (not_not.mpr h.2)
  intro x hx
  obtain ⟨y,hy⟩ := (degree_pos_iff_exists_adj H x).mp (hp x)
  exact ((f.toHom.map_adj hy).2.resolve_left (fun h => hx h.1)).1

theorem capture (hk : Admissible k) (law : Mass.Law.{0,0} k) (hs : Strong Y b B)
    (hθ : 0<θ) (hθ' : θ≤1) :
    ∀ᶠ n : ℕ in atTop, ∀ (G : SimpleGraph (Fin n)), Capped hk Y b G →
      ∀ Z : Finset (Fin n), θ*mass k n≤vol G Z →
        ∃ S⊆Z, Nonempty (Patch k B θ G S) := by
  have hu := margin_pos hθ
  filter_upwards [eventually_gt_atTop 0,Trim.clearance hk Y b law hu,Shore.wide hk.1 hu hs]
    with n hn hc hw
  intro G hg Z hz
  obtain ⟨U,hu',L,hd,he⟩ := Trim.reservoir G Z hθ hθ' hz (mass_pos k hn).le
  let J := G.between U L
  have hp (x) : 0≤penalty G θ U x := by
    unfold penalty
    split
    · exact mul_nonneg (sub_nonneg.mpr hθ') (by positivity)
    · exact le_rfl
  obtain ⟨w,H,f,hH,hf⟩ := hc G J _ hg between_le (between_isBipartite (disjoint_coe.mpr hd)) hp he
  have hv := mul_pos hu (degree_pos k hn)
  have ha := cut f hd (fun x => Nat.cast_pos.mp (hv.trans_le (hH.2.2.2.2.1 x)))
  obtain ⟨S,T,d,hS,hT,hL,hg',⟨A⟩⟩ := hw w H _ ha.split hH
  have h₁ : S.map (emb f) ⊆ Z := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_map.mp hx
    exact hu' (hS y hy)
  have h₂ : Disjoint S T := disjoint_left.mpr (fun {_} hx hy => hT _ hy (hS _ hx))
  have h₃ : H.map (emb f) ≤ G := by
    intro x y h
    obtain ⟨a,b,h',rfl,rfl⟩ := (map_adj _ _ _ _).mp h
    exact ha.adj h'
  have h₄ (x) (hx : x∈S) : (1-θ)*(G.degree (emb f x):ℝ)≤H.degree x := by
    have h := hf x
    unfold penalty at h
    rw [ite_eq_left (hS x hx)] at h
    exact le_trans (le_add_of_nonneg_left hv.le) h
  have h₅ : Fintype.card (Fin w) ≤ n := (Fintype.card_fin w).trans_le hH.1
  exact ⟨_,h₁,⟨H.map (emb f),T.map (emb f),d,h₃,(Finset.disjoint_map _).mpr h₂,
    by rw [card_map];exact hg',recovery H G (emb f) h₅ h₄ hL,A.map _⟩⟩

end Patch
end Turaudit.Exact
