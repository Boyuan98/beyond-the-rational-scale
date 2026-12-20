module

public import Audit.Scale
public import Audit.SharpCover
public import Audit.LogRate

/-! The reduction in §2.3.  The three substantive inputs below are
propositions supplied as hypotheses, not proofs of §§3–14.  In particular
the same H, F, class of models, and incidence relation occur throughout. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit
open SimpleGraph Filter Real Topology
open scoped Classical

def cod {V : Type*} [Fintype V] (G : SimpleGraph V) (x y : V) :=
  Fintype.card (G.commonNeighbors x y)

def heavy {V : Type*} [Fintype V] (G : SimpleGraph V) (T : ℕ) : ℕ :=
  ∑ x, ∑ y, if x ≠ y ∧ T ≤ cod G x y then cod G x y else 0

/-- Only the graph reduct of each model occurs in the lower-bound route. -/
abbrev GraphClass := ∀ m : ℕ, SimpleGraph (Fin m) → Prop

def Supply (M : GraphClass) (k J p₀ : ℕ) (c : ℝ) : Prop :=
  ∀ j : ℕ, J ≤ j → ∀ p : ℕ, GoodPrime k p₀ (period k j) p →
    ∃ m : ℕ, ∃ G : SimpleGraph (Fin m), m ≤ 4 * size k j p ∧ M m G ∧
      c * (size k j p : ℝ)^alphaJ k j ≤ (G.edgeFinset.card : ℝ)

def CleanHost {m : ℕ} (H : SimpleGraph (Fin m)) (k T n : ℕ) (h : ℝ)
    {v : ℕ} (G : SimpleGraph (Fin v)) : Prop :=
  v ≤ n ∧ H.Free G ∧ G.IsBipartite ∧ (n:ℝ)*h/2 ≤ G.edgeFinset.card ∧
    (∀ x, h ≤ G.degree x) ∧ (∀ x, G.degree x ≤ Cap.cap n (degreePower k)) ∧
    (heavy G T:ℝ) < (Real.sqrt n)^(4-delta k)

def Plane {m : ℕ} (H : SimpleGraph (Fin m)) (k T : ℕ) (R : Relation) : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ h : ℝ, (n:ℝ)^(minPower k) ≤ h →
    ∀ (v : ℕ) (G : SimpleGraph (Fin v)), CleanHost H k T n h G → Recovered R n h

def Cleaning {m l : ℕ} (F : SimpleGraph (Fin m)) (H : SimpleGraph (Fin l)) (k T : ℕ) :
    Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ (J : SimpleGraph (Fin n)) (E : ℝ),
    (n:ℝ)^(alpha k) ≤ E → E/4 ≤ J.edgeFinset.card → F.Free J → J.IsBipartite →
    (∀ x, J.degree x ≤ Cap.cap n (degreePower k)) →
      ∃ v : ℕ, ∃ G : SimpleGraph (Fin v), CleanHost H k T n (E/(8*n)) G

variable {m l k J p₀ T : ℕ} {M : GraphClass} {R : Relation} {c : ℝ}
  {H : SimpleGraph (Fin l)} {F : SimpleGraph (Fin m)}

theorem supply_transfer (hs : Supply M k J p₀ c)
    (hh : ∀ v G, M v G → H.Free G)
    (hf : ∀ v G, M v G → F ⊑ G → H ⊑ G) : ModelSupply F k J p₀ c := by
  intro j hj p hp
  obtain ⟨v,G,hw,hM,he⟩ := hs j hj p hp
  exact ⟨v,G,hw,fun h => hh v G hM (hf v G hM h),he⟩

theorem bounded_of_inputs (hk : 10^40 < k) (hcount : Counting k R)
    (hp : Plane H k T R) (hclean : Cleaning F H k T) :
    ∀ᶠ n in atTop, Cap.BoundedAt F (alpha k) (degreePower k) n := by
  filter_upwards [eventually_gt_atTop 0, hp, hclean, no_large_recovery hk hcount]
    with n hn hpn hcn hbad
  intro G hfree hb hd
  by_contra! he
  let E := 4*(G.edgeFinset.card:ℝ)
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hE : (n:ℝ)^(alpha k) ≤ E := by
    unfold E; linarith [show (0:ℝ) < (n:ℝ)^(alpha k) by positivity]
  obtain ⟨v,B,hB⟩ := hcn G E hE (by unfold E; linarith) hfree hb hd
  have hlarge : 2*(n:ℝ)^(alpha k - 1) < E/(8*n) := by
    rw [rpow_sub hn',rpow_one]
    unfold E
    field_simp
    linarith
  have hmin : (n:ℝ)^(minPower k) ≤ E/(8*n) := by
    have hs := (scale_exponents hk).2.2.1
    have hu := rpow_le_rpow_of_exponent_le (by exact_mod_cast hn : (1:ℝ) ≤ n) hs.le
    linarith [show (0:ℝ) < (n:ℝ)^(alpha k - 1) by positivity]
  exact hbad _ hlarge (hpn _ hmin v B hB)

theorem upper_of_inputs (hk : 10^40 < k) (hF : Shape F) (hcount : Counting k R)
    (hp : Plane H k T R) (hclean : Cleaning F H k T) : Upper (ex F) (alpha k) :=
  Cap.ordinary_upper hF (alpha_bounds (by omega : 119 ≤ k)).1
    (scale_exponents hk).2.2.2.1 (bounded_of_inputs hk hcount hp hclean)

/-- A single fixed concrete problem. No quantifier over n occurs before the choice of graphs. -/
structure Inputs (k : ℕ) (M : GraphClass) (R : Relation)
    {m l : ℕ} (F : SimpleGraph (Fin m)) (H : SimpleGraph (Fin l)) : Prop where
  shape : Shape F
  models : ∃ J p₀ : ℕ, ∃ c : ℝ, 0 < J ∧ 0 < c ∧ Supply M k J p₀ c
  count : Counting k R
  exclude : ∀ v G, M v G → H.Free G
  plane : Plane H k (1000*m) R
  force : ∀ v G, M v G → F ⊑ G → H ⊑ G
  clean : Cleaning F H k (1000*m)

theorem Inputs.weak (h : Inputs k M R F H) (hk : 10^40 < k) :
    WeakRate (ex F) (alpha k) ∧ Tendsto (rate (ex F)) atTop (𝓝 (alpha k)) := by
  obtain ⟨_,_,_,hJ,hc,hs⟩ := h.models
  have hu := upper_of_inputs hk h.shape h.count h.plane h.clean
  have hw := weak_from_models (by omega : 119 ≤ k) hJ hc h.shape
    (supply_transfer hs h.exclude h.force) hu
  exact ⟨hw,rate_tendsto hw⟩

theorem Inputs.sharp (h : Inputs k M R F H) (hk : 10^40 < k) (hw : UniformWindow k) :
    Lower (ex F) (alpha k) ∧ Upper (ex F) (alpha k) := by
  obtain ⟨_,_,_,hJ,hc,hs⟩ := h.models
  have hm := supply_transfer hs h.exclude h.force
  exact ⟨lower_sharp (by omega : 119 ≤ k) hJ hc (blocks_of_model_supply h.shape hm) hw,
    upper_of_inputs hk h.shape h.count h.plane h.clean⟩

theorem conditional_paper
    (h : ∀ᶠ k : ℕ in atTop, k.Prime → k ≡ 1 [MOD 117] →
      ∃ (M : GraphClass) (R : Relation) (m l : ℕ) (F : SimpleGraph (Fin m))
        (H : SimpleGraph (Fin l)), Inputs k M R F H)
    (hprime : ∀ k : ℕ, 10^40 < k → UniformWindow k) : PaperGoal := by
  obtain ⟨K,hK⟩ := eventually_atTop.mp h
  refine ⟨max K (10^40),?_⟩
  intro k hk hp hr
  obtain ⟨M,R,m,l,F,H,hi⟩ := hK k ((le_max_left _ _).trans hk.le) hp hr
  have hbig := (le_max_right _ _).trans_lt hk
  exact ⟨m,F,hi.shape,hi.sharp hbig (hprime k hbig)⟩

end Turaudit
