module

public import Audit.StepColour

/-! Read all seven colours on the pool. The sum-to-host map is the
identity on each side, hence globally injective only on the used vertices. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Low
open Finset Pairing SimpleGraph
open scoped Classical
variable {W : Type*} {n K : ℕ} {G : SimpleGraph W} {hn : R0.Legal n}
    {A : Frame W} {T : Finset (Move W)} {χ : W → Tint} {v : W} {e : Edge W W}

def fold : W ⊕ W → W := Sum.elim id id

def paint (χ : W → Tint) : Paint W W where
  row w := match χ w with
    | some (.inl b) => b
    | _ => none
  col w := match χ w with
    | some (.inr (some a)) => which a
    | _ => .witness

structure Correct (χ : W → Tint) (e : Edge W W) : Prop where
  z : χ e.z=some (.inl none)
  r : ∀ a b, χ (e.row a b)=some (.inl (some a))
  w : ∀ b, χ (e.wit b)=some (.inr none)
  base : ∀ a, χ (bases e a)=some (.inr (some a))

theorem correct (ht : ∀ t ∈ T, shading hn G K A t χ) (he : e ∈ pool v A T) :
    Correct χ e := by
  obtain ⟨_,hb,hr,_⟩ := at_pool _ _ _ he
  exact ⟨(ht _ (hr false)).1 (.inl none),fun a b => (ht _ (hr b)).1 (.inl (some a)),
    fun b => (ht _ (hr b)).1 (.inr none),by
      rw [hb]
      exact fun a => (ht _ (hr false)).1 (.inr (some a))⟩

theorem painted (ht : ∀ t ∈ T, shading hn G K A t χ) (he : e ∈ pool v A T) :
    Painted (paint χ) e := by
  have hc := correct ht he
  obtain ⟨_,_,_,hp,hw⟩ := at_pool _ _ _ he
  refine ⟨?_,?_,?_,?_,hp,hw⟩
  · simp [paint,hc.z]
  · intro a b; simp [paint,hc.r]
  · intro a; simp [paint,hc.base]
  · intro a; simp [paint,hc.w]

theorem Correct.red_all (h : Correct χ e) : Red fold (red χ) e := by
  constructor
  · exact fun q => by cases h.z.symm.trans q
  · exact fun a b q => by cases (h.r a b).symm.trans q
  · exact fun a q => by cases (h.base a).symm.trans q
  · exact fun a q => by cases (h.w a).symm.trans q

theorem guard (ht : ∀ t ∈ T, shading hn G K A t χ) (he : e ∈ pool v A T) :
    Guard hn G K fold (red χ) e :=
  (ht _ ((at_pool _ _ _ he).2.2.1 false)).2

theorem side_colour {S : Finset (Edge W W)} (ht : ∀ e ∈ S, Correct χ e)
    {p : W ⊕ W} (hp : Used S p) :
    (match p with
    | .inl x => ∃ a, χ x = some (.inl a)
    | .inr i => ∃ b, χ i = some (.inr b)) := by
  cases hp with
  | row he a b => exact ⟨_,(ht _ he).r _ _⟩
  | z he => exact ⟨_,(ht _ he).z⟩
  | base he a => exact ⟨_,(ht _ he).base _⟩
  | wit he a => exact ⟨_,(ht _ he).w _⟩

theorem distinct_sides {S : Finset (Edge W W)} (ht : ∀ e ∈ S, Correct χ e)
    {x y : W} (hx : Used S (.inl x)) (hy : Used S (.inr y)) : x ≠ y := by
  intro h
  obtain ⟨_,ha⟩ := side_colour ht hx
  obtain ⟨_,hb⟩ := side_colour ht hy
  cases ha.symm.trans ((congrArg χ h).trans hb)

theorem panel [Fintype W] (G : SimpleGraph W) {S : Finset (Edge W W)}
    (ht : ∀ e ∈ S, Correct χ e) : Panel (fun x => G.neighborFinset x) G fold S := by
  refine ⟨?_,fun _ _ h => (G.mem_neighborFinset _ _).mp h⟩
  rintro (x|j) (y|k) hx hy he
  · exact congrArg Sum.inl (show x=y from he)
  · exact False.elim (distinct_sides ht hx hy he)
  · exact False.elim (distinct_sides ht hy hx he.symm)
  · exact congrArg Sum.inr (show j=k from he)

end Turaudit.Low
