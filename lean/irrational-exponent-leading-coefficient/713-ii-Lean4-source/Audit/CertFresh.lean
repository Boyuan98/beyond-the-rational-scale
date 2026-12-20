module

public import Audit.CertBase

/-! All exclusions are counted before using the host supply. For a family of I point certificates the union of the exposed fields has size at most 12 times the size of I. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Certificate
open Finset Compare Symbols ForestFill Vectors Matrix
open scoped Classical
open SimpleGraph Boards LeafSupply Catalog
variable {W : Type} [Fintype W] {G : SimpleGraph W} {q K : ℕ} {s : UnitScale} {T : Tables s G q}
    {N h : ℝ} {a : W} {C : Set Model} {m n : ℕ}
    {p : Routing.Plan (Routing.comp T K N) N} {V : Finset (↥p.W)}
variable {r : Region C m p h V}
variable {I P L : Type} [Fintype I] [Fintype P] [Fintype L]
variable {b : ℕ}
open Filter

structure Enough (m : ℕ) (N : ℝ) (b : ℕ) : Prop where
  budget : 2000000*(b+1)≤m
  leaves : 6*((100*(b+1):ℕ):ℝ)<threshold N

theorem enough (hm : 2000000*(b+1)≤m) : ∀ᶠ N : ℝ in atTop, Enough m N b := by
  filter_upwards [(tendsto_rpow_atTop (by norm_num : 0<(2:ℝ)/5)).eventually
    (eventually_gt_atTop (6*((100*(b+1):ℕ):ℝ)))] with t ht
  exact ⟨hm,ht⟩

theorem Enough.bound (h : Enough m N b) {u : ℕ} (hu : u≤100*(b+1)) :
    6*(u:ℝ)<threshold N :=
  lt_of_le_of_lt (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hu) (by norm_num)) h.leaves

omit [Fintype W] in
theorem Enough.pick (h : Enough m N b) {S F : Finset W}
    (hs : threshold N ≤ (S.card:ℝ)) (hf : F.card ≤ 100*(b+1)) :
    ∃ z∈S, z∉F := by
  by_contra! he
  have hh := hs.trans (Nat.cast_le.mpr (card_le_card (show S ⊆ F from fun _ h => he _ h)))
  linarith [h.bound hf,Nat.cast_nonneg (α:=ℝ) F.card]

theorem supply (r : Region C m p h V) (hc : Enough m N b) (x : I → Pt r)
    (F : Finset W) (hs : F.card+12*Fintype.card I ≤ 100*(b+1)) :
    ∃ z : I → Fork r, (∀ i, (z i).root=x i) ∧ (∀ i, Avoid (z i) F) ∧
      (∀ i j, i≠j → Apart (z i) (z j)) := by
  let H := fun (i : I × Bool) (e : Leaf W) =>
    e∈leaves T (raw p V) r.a ∧ Eligible T e (x i.1).val ∧ ∀ d, fields T d e∉F
  let w : Leaf W := ((r.a,r.a),(r.a,r.a))
  obtain ⟨g,_,hg⟩ := ForestFill.extend (fun _ => False) H (Separate T)
    (fun _ _ hh d d' => (hh d' d).symm) (fun _ => w) (by
      intro i _ g
      have ht := taken_small (T:=T) (f:=g)
      rw [Fintype.card_prod,Fintype.card_bool] at ht
      have hu := card_union_le F (taken T g)
      obtain ⟨e,he,hi,hg⟩ := r.stock.leaves _ (x i.1).property (F ∪ taken T g) (hc.bound (by omega))
      exact ⟨e,⟨he,hi,fun d hd => hg d (mem_union_left _ hd)⟩,
        fun j d c he => hg d (mem_union_right _ (he.symm ▸ in_taken j c))⟩)
  have hh := fun i => hg i (by trivial)
  let z : I → Fork r := fun i => ⟨x i,fun a => twig r (g (i,a)) (hh _).1.1,
    fun a => (hh (i,a)).1.2.1,fun a c hn => (hh (i,a)).2 (i,c) (fun he => hn (congrArg Prod.snd he))⟩
  exact ⟨z,fun _ => rfl,fun i a => (hh (i,a)).1.2.2,
    fun i j hn a c => (hh (i,a)).2 (j,c) (fun he => hn (congrArg Prod.fst he))⟩

end Turaudit.Certificate
