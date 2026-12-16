module

public import Audit.FillPatch

/-! The two ends of one leaf differ by Latin uniqueness. Ends of distinct new leaves are disjoint by construction. Old variables are unchanged. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.ForestFill
open SimpleGraph Finset Transport Boards Routing Selector LeafSupply
open scoped Classical
variable {A X E P L W : Type*} {n : ℕ} {D : Specs n A X} {t : Wire.Forest X E P L}
    {B : Wire.Family D t} {i : Fin n} {f : E → Leaf W} {u : X → W} {y : P → W} {r : L → W}
variable [Fintype W] {G : SimpleGraph W} {q K : ℕ} {s : UnitScale} {T : Tables s G q}
    {N h : ℝ} {R Z Y M : Finset W} {a : W}
variable {p : Plan (Routing.comp T K N) N} {x : X → ↥p.W} {V : Finset (↥p.W)}
variable {v w : X → W} {r' : L → W} {y' : P → W} {g : E → Leaf W}

theorem Patch.tips (hp : Patch B i T R a v y' r' f g)
    {z z' : E × Bool} (hz : B.leaf z.1≠i) (he : tip g z=tip g z') : z=z' := by
  have h₁ := hp.fresh _ hz
  by_cases hd : z.1=z'.1
  · have h₂ := right_ne h₁.1.mem
    rcases z with ⟨e,b⟩
    rcases z' with ⟨j,c⟩
    change e=j at hd
    subst j
    cases b <;> cases c
    · rfl
    · exact (h₂ he).elim
    · exact (h₂ he.symm).elim
    · rfl
  rw [tip_field T,tip_field T g z'] at he
  exact (h₁.2 _ hd _ _ he).elim

theorem Patch.inj (hp : Patch B i T R a v y' r' f g) (hv : Function.Injective v) :
    Function.Injective (replace B i v g) := by
  intro j k he
  rcases which B i v g j with hj|⟨z,hz,rfl,hj⟩ <;>
    rcases which B i v g k with hk|⟨w,hw,rfl,hk⟩ <;> rw [hj,hk] at he
  · exact hv he
  · exact (hp.avoid hw _ he.symm).elim
  · exact (hp.avoid hz _ he).elim
  · exact congrArg (slot t) (hp.tips hz he)

theorem Patch.inj_field (hp : Patch B i T R a v y' r' f g) (d : Fin 6)
    (hh : Set.InjOn (fields T d ∘ f) {e | B.leaf e=i}) :
    Function.Injective (fields T d ∘ g) := by
  intro e j he
  change fields T d (g e)=fields T d (g j) at he
  by_contra hn
  have h₁ : B.leaf e=i := of_not_not fun h => (hp.fresh e h).2 _ hn d d he
  have h₂ : B.leaf j=i := of_not_not fun h => (hp.fresh j h).2 _ (Ne.symm hn) d d he.symm
  rw [hp.keep e h₁,hp.keep j h₂] at he
  exact hn (hh h₁ h₂ he)

def lefts (a : W) (g : E → Leaf W) (e : Option E) := e.elim a (first ∘ g)

theorem Patch.firsts (hp : Patch B i T R a v y' r' f g) (hd : Active B i T R a u f y r) :
    Function.Injective (lefts a g) := by
  have hf : Function.Injective (first ∘ g) := hp.inj_field 0 hd.firsts
  rintro (_|e) (_|j) he
  · rfl
  · exact (first_ne (hp.site hd j) he.symm).elim
  · exact (first_ne (hp.site hd e) he).elim
  · exact congrArg some (hf he)

end Turaudit.ForestFill
