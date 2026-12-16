module

public import Audit.CubicObstruction

/-! A two-colour separation at a fixed base triple. The base vertices already avoid the relevant blocking set and need no additional colours. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Cubic
open Finset SimpleGraph Rect
open scoped Classical
variable {W : Type*} [Fintype W] {n K q : ℕ} {hn : R0.Legal n}
    {G : SimpleGraph W} {J : Reln W} {v : Tri W} {T : Finset (Tri W)}

def painted (hn : R0.Legal n) (G : SimpleGraph W) (K : ℕ) (p : Tri W) (χ : W → Bool) :=
  (∀ i, χ (vec p i) = true) ∧ ∀ x ∈ block hn G K p, χ x = false

omit [Fintype W] in
theorem paint {p : Tri W} (hp : ¬Glue.Available (Glue.small hn) G K (vec p)) :
    FinCount.localRequest (painted hn G K p) (K+3) := by
  let S := block hn G K p
  have h := controlled hp
  refine ⟨S ∪ univ.image (vec p), fun x => if x ∈ S then false else true,
    (card_union_le _ _).trans (Nat.add_le_add h.size (card_image_le.trans (by simp))),?_⟩
  intro χ hχ
  constructor
  · intro i
    exact (hχ _ (mem_union_right _ (mem_image_of_mem _ (mem_univ i)))).trans (by simp [S,h.out i])
  · intro x hx
    exact (hχ _ (mem_union_left _ hx)).trans (by simp [S,hx])

def redSize (n K : ℕ) := boxSize (64*2^(K+3)) (width n)

theorem sparse_unavailable (hg : Inside G J) (hv : distinct v) (hq : demand n K ≤ q)
    (hs : redSize n K ≤ (fibre (rev J) v).card)
    (hT : T ⊆ full (fibre (rev J) v))
    (ht : ∀ p ∈ T, ¬Glue.Available (Glue.small hn) G K (vec p) ∧
      q ≤ (fibre J p).card ∧ ¬touches (block hn G K p) v) :
    64*T.card < (fibre (rev J) v).card^3 := by
  by_contra! hf
  obtain ⟨χ,hχ⟩ := FinCount.colour T (painted hn G K) (fun _ hp => paint (ht _ hp).1)
  rw [Fintype.card_bool] at hχ
  let R := T.filter fun p => painted hn G K p χ
  have hr : (fibre (rev J) v).card^3 ≤ 64*2^(K+3)*R.card :=
    hf.trans ((Nat.mul_le_mul_left _ hχ).trans (le_of_eq (by change 64*(R.card*2^(K+3))=_;ring)))
  obtain ⟨X,Y,Z,hx,hy,hz,hu⟩ := box (by positivity : 0<64*2^(K+3)) (Nat.succ_pos _)
    (T:=R) ((filter_subset _ _).trans hT) hr hs
  have : Nonempty W := ⟨v.1⟩
  obtain ⟨f,hf',hi⟩ := positions hn hx hy hz hu
  have hm : target f ∈ R := hi _ _
  have hb := ht _ (mem_filter.mp hm).1
  refine forbid_box hg hv hf' hb.1 hb.2.2 ?_ hq
    (fun b i => (ht _ (mem_filter.mp (hi b i)).1).2.1)
  intro p
  obtain ⟨b,i,k,he⟩ := member_slot f p
  have hv' := mem_filter.mp (hi b i)
  rw [he]
  refine ⟨vec_in _ (hT hv'.1) k,?_⟩
  intro hh
  exact (by decide : true ≠ false) ((hv'.2.1 k).symm.trans ((mem_filter.mp hm).2.2 _ hh))

end Turaudit.Cubic
