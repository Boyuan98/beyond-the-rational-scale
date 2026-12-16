module

public import Audit.SmallHit
public import Audit.ZeroBound

/-! Label the multigraph by pairs of ordinary fixed-base steps. Multiple tokens may have the same two steps, as needed for the auxiliary x' in §12.3. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Small
open Finset SimpleGraph Pairing Filter PowScale Real Topology
open scoped Classical
abbrev Single (W : Type*) := Low.Step W W
abbrev Twin (W : Type*) := Single W × Single W
variable {W E : Type*} {S T : Finset E} {p : E → Twin W} {q Q n m : ℕ}
    {A : Option Bool → W} {v : W} {b : Bool} {s : W × W} {ρ : ℝ}

def atSide (p : E → Twin W) (b : Bool) (t : E) :=
  ((p t).1.r b,(p t).2.r b)

def atZ (p : E → Twin W) (t : E) := (p t).1.z

def arm (p : E → Twin W) (k : Bool) (t : E) : Single W :=
  if k then (p t).2 else (p t).1

def witness (p : E → Twin W) (k : Bool) (t : E) := (arm p k t).w
def other (p : E → Twin W) (b k : Bool) (t : E) := (arm p k t).r (!b)

structure Legal (T : Finset (Single W)) (S : Finset E) (p : E → Twin W) : Prop where
  joined : ∀ e ∈ S, p e ∈ Low.live T

structure Tests (S : Finset E) (p : E → Twin W) (q : ℕ) : Prop where
  centre : ∀ b, Limit S (atSide p b) (atZ p) q
  wit : ∀ b k, Limit S (atSide p b) (witness p k) q
  next : ∀ b k, Limit S (atSide p b) (other p b k) q

def network (p : E → Twin W) : Darts.Table (W × W) E (W ⊕ W) W where
  loc b := atSide p b
  lab t := {.inl (atZ p t),.inr (witness p false t),.inr (witness p true t)}
  tag s := {s.1,s.2}
  w _ := 1

theorem project {L : Finset (Single W)} (h : Legal L S p) (A : Option Bool → W) (v : W)
    (hs : T ⊆ S) (hl : Darts.Loop (network p) T n) :
    Darts.Loop table (Low.pool v A L) n := by
  obtain ⟨e,d,he,hf,hg,ht⟩ := hl
  refine ⟨fun i => Low.make v A (p (e i)),d,
    fun i => mem_image_of_mem _ (h.joined _ (hs (he i))),?_,hg,ht⟩
  intro i j hi
  obtain ⟨hd,hx⟩ := hf i j hi
  exact ⟨hd,congrArg (Low.pack v A) hx⟩

theorem valid {L : Finset (Single W)} (h : Legal L S p) (A : Option Bool → W) (v : W)
    (he : ∀ e ∈ Low.pool v A L, separated e) (hs : T ⊆ S) :
    Darts.Valid (network p) T :=
  ⟨fun _ _ => zero_lt_one,fun _ ht =>
    he _ (mem_image_of_mem _ (h.joined _ (hs ht)))⟩

end Turaudit.Small
