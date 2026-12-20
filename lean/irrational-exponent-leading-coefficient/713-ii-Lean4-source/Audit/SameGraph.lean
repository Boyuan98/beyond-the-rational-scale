module

public import Audit.FieldModels

/-! One graph outside both limiting processes. The weak and sharp
conclusions retain their different analytic dependencies. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Core
open SimpleGraph Filter Topology Glue
open scoped Classical

structure Outcome {v : ℕ} (F : SimpleGraph (Fin v)) (k : ℕ) : Prop where
  shape : Shape F
  irrational : Irrational (alpha k)
  upper : Upper (ex F) (alpha k)
  weak : WeakRate (ex F) (alpha k)
  log_limit : Tendsto (rate (ex F)) atTop (𝓝 (alpha k))
  exclude : ∀ q : ℚ, ¬ (Lower (ex F) q ∧ Upper (ex F) q)
  strict : UniformWindow k → Lower (ex F) (alpha k)

theorem Outcome.at_k {k v : ℕ} {F : SimpleGraph (Fin v)} (h : Outcome F k) :
    WeakAt k ∧ (UniformWindow k → SharpAt k) :=
  ⟨⟨v,F,h.shape,h.weak⟩,fun hw => ⟨v,F,h.shape,h.strict hw,h.upper⟩⟩

variable {P L U V : Type*} [Fintype P] [Fintype L] [Fintype U] [Fintype V]
    (B : Block U V) (I : P → L → Prop) {k J p₀ : ℕ} {c : ℝ} {M : GraphClass}

def Fixed (k : ℕ) := Outcome (numbered (final (triple B) I)) k

theorem Fixed.at_k (h : Fixed B I k) : WeakAt k ∧ (UniformWindow k → SharpAt k) :=
  Outcome.at_k h

theorem conclude (hk : 119 ≤ k) (hJ : 0 < J) (hc : 0 < c) (s : Supply M k J p₀ c)
    (hf : ∀ v G, M v G → (final (triple B) I).Free G)
    (hs : Shape (final (triple B) I)) (hu : UpperGoal I B k) : Fixed B I k := by
  have supply : ModelSupply (numbered (final (triple B) I)) k J p₀ c := by
    intro j hj p hp
    obtain ⟨v,G,hv,hm,he⟩ := s j hj p hp
    exact ⟨v,G,hv,free_numbered.mpr (hf v G hm),he⟩
  have shape := shape_numbered hs
  have hw := weak_from_models hk hJ hc shape supply hu
  exact ⟨shape,alpha_irrational (show 0 < k by omega),hu,hw,rate_tendsto hw,
    no_rational_theta hk hJ hc shape supply hu,
    lower_sharp hk hJ hc (blocks_of_model_supply shape supply)⟩

end Turaudit.Core

namespace Turaudit.Wire
open Core Glue Selector
open scoped Classical
variable {P L A E X : Type*} [Fintype P] [Fintype L] [Fintype A] [Fintype E] [Fintype X]
    {a n k J p₀ : ℕ} {c : ℝ} {R : Relation} {D : Specs n A X} {t : Forest X E P L}

theorem same_graph (ha : R0.Legal a) (hk : 10^40 < k) (hl : a+1=2*k)
    (B : Family D t) (hn : 0<n) (hJ : 0<J) (hc : 0<c)
    (s : Supply (fieldModels B) k J p₀ c)
    (hcount : Counting k R)
    (hp : PlaneGoal (incidence D t) (small ha) k R)
    (hm : Mass ha (incidence D t) k) :
    Fixed (small ha) (incidence D t) k :=
  conclude (small ha) (incidence D t) (k:=k) (by omega) hJ hc s
    (fieldModels_free ha B hn) (shape ha B.rooted D)
    (upper ha hk hl D t B.rooted hcount hp hm)

theorem at_parameter (hk : Admissible k) (B : Family D t) (hn : 0<n)
    (hJ : 0<J) (hc : 0<c) (s : Supply (fieldModels B) k J p₀ c)
    (hcount : Counting k R)
    (hp : PlaneGoal (incidence D t) (small (legal_of_k k (by have := hk.1;omega))) k R)
    (hm : Mass (legal_of_k k (by have := hk.1;omega)) (incidence D t) k) :
    OneWeak ∧ (UniformWindow k → OneSharp) := by
  have hk' := hk.1
  let ha := legal_of_k k (by omega)
  have h := same_graph ha hk' (by omega) B hn hJ hc s hcount hp hm
  obtain ⟨hw,hs⟩ := Fixed.at_k _ _ h
  exact ⟨⟨k,hk,hw⟩,fun ha => ⟨k,hk,hs ha⟩⟩

end Turaudit.Wire
