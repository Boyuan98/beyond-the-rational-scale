module

public import Audit.CleanPad

/-! Expose the quantifiers for a drawing on at most n vertices. The returned ordinary graph has an actual injective copy in the given host. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Core
open SimpleGraph Finset Glue Filter Real
open scoped Classical
universe u
variable {W : Type*} [Fintype W] {m n k T : ℕ} {Q : SimpleGraph (Fin m)} {F : SimpleGraph W}

def Draw (F : SimpleGraph W) (Q : SimpleGraph (Fin m)) (k T n : ℕ) : Prop :=
  ∀ (J : SimpleGraph (Fin n)) (E : ℝ), (n:ℝ)^(alpha k) ≤ E →
    E/4 ≤ (edges J:ℝ) → F.Free J → J.IsBipartite →
    (∀ x, J.degree x ≤ Cap.cap n (degreePower k)) →
    ∃ v : ℕ, ∃ G : SimpleGraph (Fin v), G ⊑ J ∧ CleanHost Q k T n (E/(8*n)) G

def SubgraphBound (F : SimpleGraph W) (Q : SimpleGraph (Fin m)) (k T n : ℕ) : Prop :=
  ∀ (Z : Type u) [Fintype Z] (J : SimpleGraph Z) (E : ℝ), Fintype.card Z ≤ n →
    (n:ℝ)^(alpha k) ≤ E → E/4 ≤ (edges J:ℝ) → F.Free J → J.IsBipartite →
    (∀ x, J.degree x ≤ Cap.cap n (degreePower k)) →
    ∃ v : ℕ, ∃ G : SimpleGraph (Fin v), G ⊑ J ∧ E/16 ≤ (edges G:ℝ) ∧
      CleanHost Q k T n (E/(8*n)) G

omit [Fintype W] in
theorem Draw.general (h : Draw F Q k T n) (s : Shape F) (hn : 0<n) :
    SubgraphBound.{u} F Q k T n := by
  intro Z _ J E hc he he' hf hb hd
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le (α:=Z) (β:=Fin n) (by simpa using hc)
  obtain ⟨v,G,hG,hq⟩ := h (J.map f) E he (by rwa [edges_map])
    (free_map s.no_isolates hf f) (Colorable.map f hb) (fun x => by
      simpa only [← SimpleGraph.ncard_neighborSet] using degree_bound_map f hd x)
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hp := (Real.rpow_pos_of_pos hn' _).trans_le he
  refine ⟨v,G,unpad f hG (by positivity) hq,?_,hq⟩
  have ha : (n:ℝ)*(E/(8*n))/2 = E/16 := by field_simp; norm_num
  rw [← ha]
  exact hq.2.2.2.1

theorem draw_cleaning (h : ∀ᶠ n in atTop, Draw F Q k T n) :
    Cleaning (numbered F) Q k T := by
  filter_upwards [h] with n hn
  intro J E he he' hf hb hd
  obtain ⟨v,G,_,hq⟩ := hn J E he he' (free_numbered.mp hf) hb hd
  exact ⟨v,G,hq⟩

end Turaudit.Core
