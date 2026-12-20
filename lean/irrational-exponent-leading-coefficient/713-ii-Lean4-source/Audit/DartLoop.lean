module

public import Audit.Darts

/-! A closed walk on the original edges, including the side of departure.
The conclusions have no matrices or directed edge types. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Darts
open Finset Walk
open scoped Classical
variable {U E L M : Type*} (D : Table U E L M) (S : Finset E)

def total (b : Bool) (u : U) := billAt D S b u (fun _ _ => True)

structure Rare (s ρ : ℝ) : Prop where
  le : ∀ e ∈ S, ((D.lab e).card:ℝ) ≤ s
  ltg : ∀ b, ∀ u ∈ S.image (D.loc b), ((D.tag u).card:ℝ) ≤ s
  ec : ∀ b, ∀ u ∈ S.image (D.loc b), ∀ i,
    billAt D S b u (fun _ e => i ∈ D.lab e) ≤ ρ * total D S b u
  tc : ∀ b, ∀ u ∈ S.image (D.loc b), ∀ i,
    billAt D S b u (fun j e => i ∈ D.tag (D.loc (!j) e)) ≤ ρ * total D S b u

theorem positive (h : Valid D S) (x : Vert D S) :
    0 < total D S x.val.1 x.val.2 := by
  obtain ⟨e,he,hr⟩ := mem_image.mp (used D S x)
  simp only [total,billAt,and_true]
  exact sum_pos' (fun a ha => (h.pos _ (mem_filter.mp ha).1).le)
    ⟨e,mem_filter.mpr ⟨he,hr⟩,h.pos _ he⟩

theorem deg_eq (h : Valid D S) (x : Vert D S) :
    deg (net D S h) x = total D S x.val.1 x.val.2 := flow D S h (fun _ _ => True) x

theorem sparse {s ρ : ℝ} (h : Valid D S) (hr : Rare D S s ρ) :
    Sparse (net D S h) s ρ := by
  refine ⟨?_,fun e => hr.le _ e.2.property,fun x => hr.ltg _ _ (used D S x),?_,?_⟩
  · intro x
    rw [deg_eq]
    exact positive D S h x
  · intro i x
    rw [deg_eq]
    exact (flow D S h (fun _ e => i ∈ D.lab e) x).trans_le (hr.ec _ _ (used D S x) i)
  · intro i x
    rw [deg_eq]
    exact (flow D S h (fun b e => i ∈ D.tag (D.loc (!b) e)) x).trans_le
      (hr.tc _ _ (used D S x) i)

def Loop (n : ℕ) : Prop :=
  ∃ (e : Fin n → E) (b : Fin n → Bool),
    (∀ i, e i ∈ S) ∧
    (∀ i j : Fin n, i.val+1=j.val ∨ (i.val+1=n ∧ j.val=0) →
      (!b i)=b j ∧ D.loc (!b i) (e i)=D.loc (b j) (e j)) ∧
    (∀ i j, i ≠ j → Disjoint (D.lab (e i)) (D.lab (e j))) ∧
    (∀ i j, i ≠ j → Disjoint (D.tag (D.loc (b i) (e i))) (D.tag (D.loc (b j) (e j))))

theorem both_ways {n : ℕ} {a : E → Finset L} {d : Fin n → E} (h : Good a d)
    (i j : Fin n) (hij : i≠j) : Disjoint (a (d i)) (a (d j)) := by
  rcases lt_or_gt_of_ne hij with hl|hl
  · exact h i j hl
  · exact (h j i hl).symm

theorem loop [Fintype L] [Fintype M] {s ρ : ℝ} (h : Valid D S) (hr : Rare D S s ρ)
    (hne : S.Nonempty) (hs : 0 ≤ s) (hp : 0 ≤ ρ) (n : ℕ)
    (hm : (2*((2*(n+1):ℕ):ℝ)^2*(s*ρ))^(n+1)*(Fintype.card (Vert D S):ℝ)<1) :
    Loop D S (2*(n+1)) := by
  have := inhabited D S hne
  obtain ⟨d,hf,he,ht⟩ := sparse_walk (net D S h) (sparse D S h hr) hs hp n hm
  refine ⟨fun i => (d i).2.val,fun i => (d i).1,fun i => (d i).2.property,?_,
    both_ways he,both_ways ht⟩
  intro i j hij
  exact Prod.mk.inj (congrArg Subtype.val (hf i j hij))

end Turaudit.Darts
