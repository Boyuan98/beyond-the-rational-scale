module

public import Audit.MatchGreedy

/-! One finite comparison criterion, with all numerical assumptions explicit. Only the heavy branch uses the matching property of a word. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Matching
open Finset Pairing Transport
open scoped Classical
variable {V W : Type*} {K : ℕ} {U : V × V → Finset (Spell W)} {E : Finset (V × V)}
    {x y z a b : V × V} {S : Finset W} {w u v t : Spell W} {H L R : ℝ}
variable {B r t j M : ℝ}

structure Scale (H L R B r t j M : ℝ) (K : ℕ) : Prop where
  light : 0<L
  risk : 0≤B
  family : 1≤r
  split : 1≤t
  edges : 0<j
  goal : 0≤M
  heavy : 4*(K+12:ℝ)*H^2 < R
  hit : 12*(K+8:ℝ)*H^3 ≤ B*L
  first : 16*H^2*r ≤ j
  second : 128*(H^2)^3*t ≤ j^2
  small : 4*B ≤ t
  few : 12*H^2*B < r*t
  last : M*(2*H) ≤ r

theorem Control.obtain_clique [Fintype V] (h : Control U E H) (hs : Scale H L R B r t j M K)
    (hc : j ≤ ((choices E (near U E L)).card:ℝ)) :
    ∃ I ⊆ E, r ≤ (I.card:ℝ) ∧ Clique U K I := by
  have hr := zero_le_one.trans hs.family
  have ht := zero_le_one.trans hs.split
  apply drc (h.local_ok hs.light hs.hit) hs.light hs.risk hs.family hs.split hs.edges
    hc _ _ hs.small
  · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h.count (by norm_num)) hs.risk) hs.few
  · exact (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h.count (by norm_num)) hr).trans hs.first
  · exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Nat.cast_nonneg _) h.count 3) (by norm_num)) ht).trans hs.second

theorem Control.extract [Fintype V] (h : Control U E H) (hs : Scale H L R B r t j M K)
    (hv : (Fintype.card V:ℝ) ≤ H) (hu : ∀ w, Independent (users U E w))
    (he : H^4*(H^4*L+j*R+H^5*M) < ((choices E U).card:ℝ)^2) :
    ∃ Y ⊆ E, M ≤ (Y.card:ℝ) ∧ Independent Y ∧ Clique U K Y := by
  have hr := (show 0 ≤ 4*(K+12:ℝ)*H^2 by positivity).trans hs.heavy.le
  rcases h.either hs.light.le hr hs.goal he with ⟨a,_,ha⟩|hc
  · have hf : partners U E R a ⊆ users U E a.2 := by
      intro y hy
      obtain ⟨⟨he,_⟩,hw⟩ := partner_mem.mp hy
      exact on_filter.mpr ⟨he,hw⟩
    exact ⟨_,hf.trans (filter_subset _ _),ha,(hu _).sub hf,h.hub hs.heavy a⟩
  obtain ⟨I,hi,hr,hq⟩ := h.obtain_clique hs hc
  obtain ⟨Y,hy,hd,hj⟩ := greedy I
  refine ⟨Y,hy.trans hi,?_,hj,hq.sub hy⟩
  have hh : (I.card:ℝ) ≤ (Y.card:ℝ)*(2*(Fintype.card V:ℝ)) := by exact_mod_cast hd
  exact (mul_le_mul_iff_left₀ (mul_pos (by norm_num : (0:ℝ)<2) h.pos)).mp
    (hs.last.trans (hr.trans (hh.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hv (by norm_num)) (Nat.cast_nonneg _)))))

end Turaudit.Matching
