module

public import Exact.Exclude

/-! Reindexing a chart and restricting its two lists of vectors to a genuine subgraph. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Exact
open SimpleGraph Finset Matrix Vectors
open scoped Classical

variable {k B n : ℕ} {u : ℝ} {d : Bool} {I J R V W : Type}
    {G : SimpleGraph W} {H : SimpleGraph V} {S T : Finset W}
section
variable [Field R] {x : I → Vec R} {j : J → Vec R}

theorem Sparse.restrict (h : Sparse x B) {f : V → I} (hf : Function.Injective f) :
    Sparse (x ∘ f) B := by
  intro l hl S he
  rw [← card_image_of_injective S hf]
  apply h l hl
  intro i hi
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
  exact he _ hj

theorem Pencils.restrict (h : Pencils j B) (f : W → J) : Pencils (j ∘ f) B := by
  obtain ⟨A,h₁,h₂,h₃⟩ := h
  exact ⟨A,h₁,h₂,fun i => h₃ (f i)⟩

theorem faithful_restrict (h : Faithful x) {f : V → I} (hf : Function.Injective f) :
    Faithful (x ∘ f) :=
  ⟨fun _ => h.1 _,fun _ _ hr => hf (h.2 _ _ hr)⟩

theorem Rule.reindex [Fintype R] [Fintype J] [Fintype W]
    (h : Rule k B x j) (f : V ≃ I) (g : W ≃ J) : Rule k B (x ∘ f) (j ∘ g) := by
  obtain ⟨ha,a,he,hp,hl⟩ := h
  rw [←Fintype.card_congr g] at ha
  exact ⟨ha,a,he,hp.restrict f.injective,hl.restrict _⟩
end

namespace View

def map (A : View k B n u G S T d) (f : W ↪ V) :
    View k B n u (G.map f) (S.map f) (T.map f) d := by
  let e := equivMap f S
  let g := equivMap f T
  refine ⟨A.R,A.x ∘ e.symm,A.j ∘ g.symm,faithful_restrict A.hp e.symm.injective,
    faithful_restrict A.hl g.symm.injective,?_,A.small,A.scale,
    fun h => (A.direct h).reindex e.symm g.symm,fun h => (A.opposite h).reindex g.symm e.symm⟩
  intro i l ha
  obtain ⟨a,rfl⟩ := e.surjective i
  obtain ⟨b,rfl⟩ := g.surjective l
  simp only [Function.comp_apply,Equiv.symm_apply_apply]
  exact A.inc _ _ (map_adj_apply (f:=f) (a:=a.val) (b:=b.val) |>.mp ha)

def flip (A : View k B n u G S T d) : View k B n u G T S (!d) :=
  ⟨A.R,A.j,A.x,A.hl,A.hp,fun l i h => (dotProduct_comm _ _).trans (A.inc _ _ h.symm),
   A.small,A.scale,fun e => A.opposite (by simpa using e),fun e => A.direct (by simpa using e)⟩

structure Inside (H : SimpleGraph V) (Z : V → Prop) (f : V ↪ W)
    (G : SimpleGraph W) (S T : Finset W) : Prop where
  split : SplitAt H Z
  src : ∀ x,Z x → f x∈S
  dst : ∀ x,¬Z x → f x∈T
  adj : ∀ ⦃x y⦄, H.Adj x y → G.Adj (f x) (f y)

variable {Z : V → Prop} {f : V ↪ W}

theorem Inside.flip (e : Inside H Z f G S T) : Inside H (fun x => ¬ Z x) f G T S :=
  ⟨fun h => not_congr (e.split h), e.dst, fun x h => e.src x (not_not.mp h),e.adj⟩

variable (A : View k B n u G S T d) (e : Inside H Z f G S T)
def vec (y : V) := if h : Z y then A.x ⟨f y,e.src _ h⟩ else A.j ⟨f y,e.dst _ h⟩

theorem inner {y z : V} (h : H.Adj y z) (hy : Z y) : A.vec e y ⬝ᵥ A.vec e z=0 := by
  rw [vec,dite_eq_left hy,vec,dite_eq_right ((e.split h).mp hy),dotProduct_comm]
  exact A.inc _ _ (e.adj h)

def drawing : Drawing H A.R := by
  refine ⟨A.vec e,?_,?_,?_⟩
  · intro x
    unfold vec
    split
    · exact A.hp.1 _
    · exact A.hl.1 _
  · intro x y h
    by_cases hx : Z x
    · exact A.inner e h hx
    · rw [dotProduct_comm]
      exact A.inner e h.symm ((e.split h.symm).mpr hx)
  intro x y z h h' hn hr
  have hxy := (e.split h).trans (e.split h').symm
  apply hn
  apply f.injective
  by_cases hx : Z x
  · rw [vec,dite_eq_left hx,vec,dite_eq_left (hxy.mp hx)] at hr
    exact congrArg Subtype.val (A.hp.2 _ _ hr)
  · rw [vec,dite_eq_right hx,vec,dite_eq_right (mt hxy.mpr hx)] at hr
    exact congrArg Subtype.val (A.hl.2 _ _ hr)

theorem points {a : ℕ} (h : Sparse A.x a) (L : Finset V) (hL : ∀ x∈L, Z x) :
    Sparse (fun y : ↥L => (A.drawing e).v y.val) a := by
  let g := fun y : ↥L => (⟨f y.val,e.src _ (hL _ y.property)⟩ : ↥S)
  have hg : Function.Injective g := fun _ _ h => Subtype.ext (f.injective (congrArg Subtype.val h))
  have he : (fun y : ↥L => (A.drawing e).v y.val) = A.x ∘ g := by
    funext y
    exact dite_eq_left (hL _ y.property)
  rw [he]
  exact h.restrict hg

theorem lines {c : ℕ} (h : Pencils A.j c) (L : Finset V) (hL : ∀ x∈L, ¬Z x) :
    Pencils (fun y : ↥L => (A.drawing e).v y.val) c := by
  let g := fun y : ↥L => (⟨f y.val,e.dst _ (hL _ y.property)⟩ : ↥T)
  have he : (fun y : ↥L => (A.drawing e).v y.val) = A.j ∘ g := by
    funext y
    exact dite_eq_right (hL _ y.property)
  rw [he]
  exact h.restrict g

end View
end Turaudit.Exact
