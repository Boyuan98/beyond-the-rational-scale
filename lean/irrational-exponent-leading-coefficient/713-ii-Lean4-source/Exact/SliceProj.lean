module

public import Audit.ProjectiveRigidity

/-! A finite-fibre slice has a uniformly thin image under every projection of rank k−116. The projection is allowed to depend on the chosen field basis. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Exact
open Finset Matrix OrbitRows Freedom Slice
open scoped Classical


namespace SliceProj
variable {k n d : ℕ} {K F : Type} [Field K] [Field F] [Algebra F K] [IsAlgClosed K]

abbrev Index (k n d : ℕ) := Param k n ⊕ Axis k ⊕ Fin 117 ⊕ Fin d × Fin k
def image (k n d : ℕ) : QE.Relation (Index k n d) (Fin d) :=
  fun _ _ _ p y => ∃ u, Lands (p ∘ Sum.inl) (p ∘ Sum.inr ∘ Sum.inl)
    (p ∘ Sum.inr ∘ Sum.inr ∘ Sum.inl) u ∧
    ∀ i, ∑ j, p (.inr (.inr (.inr (i,j))))*u j = y i

theorem regular (k n d : ℕ) : QE.Parametric (image k n d) := by
  intro R _ p y
  let a := p ∘ Sum.inl
  let b := p ∘ Sum.inr ∘ Sum.inl
  let t := p ∘ Sum.inr ∘ Sum.inr ∘ Sum.inl
  let P : QE.Family R (Fin k) := fun _ _ _ g u =>
    Lands (g ∘ a) (g ∘ b) (g ∘ t) u ∧
    ∀ i, ∑ j, g (p (.inr (.inr (.inr (i,j)))))*u j = g (y i)
  have h : QE.Definable P := by
    intro S _ g u
    have h' := visible (g ∘ a) (g ∘ b) (g ∘ t) u
    have h'' := QE.all fun i => QE.atom
      ((∑ j, g (p (.inr (.inr (.inr (i,j)))))*u j)-g (y i))
    apply (h'.and h'').iff
    intro w
    simp [P,Function.comp_def,sub_eq_zero]
  exact h.some

theorem short (hk : 117 ≤ k) {a : Param k n → K} {b : Frame k K} {t : Fin 117 → K}
    {u : Fin k → K} (hg : Good a) (hb : Proper b)
    (ha : ∀ i, a i∈span F (∅ : Finset K)) (hb' : ∀ i, b i∈span F (∅ : Finset K))
    (ht : ∀ i, t i∈span F (∅ : Finset K)) (hu : Lands a b t u) :
    ∃ s : Finset K, s.card ≤ k-117 ∧ ∀ j, u j ∈ span F s := by
  let e : Fin k ≃ Fin 117 ⊕ Fin (k-117) := Fintype.equivOfCardEq
    (by simp only [Fintype.card_fin,Fintype.card_sum];omega)
  let m : Mask k := fun i => Sum.elim some (fun _ => none) (e i)
  let v := fun i => u (e.symm (.inl i))
  let w := fun j => u (e.symm (.inr j))
  let c := fun i => Sum.elim (fun _ => (0:K)) w (e i)
  let s := vals w
  have hf : free m c u := by
    refine ⟨v,?_⟩
    funext i
    obtain ⟨j,rfl⟩ := e.symm.surjective i
    cases j <;> simp [place,m,c,v,w]
  have hc (i) : c i∈span F s := by
    obtain ⟨j,rfl⟩ := e.symm.surjective i
    cases j with
    | inl j => simp [c]
    | inr j => simpa only [c,e.apply_symm_apply,Sum.elim_inr] using mem F (mem_vals w j)
  have hsub : span F (∅ : Finset K)≤span F s := mono F (empty_subset _)
  exact ⟨s,by simpa using card_vals w,hg.recover s hb (fun i => hsub (ha i))
    (fun i => hsub (hb' i)) (fun i => hsub (ht i)) hc hu hf⟩

theorem generic_thin (hk : 117 ≤ k) (hd : k-117 < d)
    (hr : Room F K) (p : Index k n d → F)
    (hg : Good (algebraMap F K ∘ p ∘ Sum.inl))
    (hb : Proper (algebraMap F K ∘ p ∘ Sum.inr ∘ Sum.inl)) :
    QE.Thin (image k n d K (algebraMap F K ∘ p)) := by
  by_contra h
  obtain ⟨x,hx⟩ := generic hr (Fin d)
  obtain ⟨u,hu,he⟩ := (regular k n d).independent p h x hx
  have hm (s : Finset K) (i) : algebraMap F K (p i)∈span F s := (span F s).algebraMap_mem _
  obtain ⟨s,hs,h⟩ := short hk hg hb (fun _ => hm ∅ _) (fun _ => hm ∅ _)
    (fun _ => hm ∅ _) hu
  have h' := independent_card hx s (fun i => by
    rw [←he i]
    exact sum_mem fun j _ => mul_mem (hm s _) (h j))
  rw [Fintype.card_fin] at h'
  omega


theorem thin (hk : 117 ≤ k) (hd : k-117 < d)
    (p : Index k n d → K) (hg : Good (p ∘ Sum.inl))
    (hb : Proper (p ∘ Sum.inr ∘ Sum.inl)) :
    QE.Thin (image k n d K p) := by
  let g := algebraMap K (Big K)
  have h' : Good (g ∘ p ∘ Sum.inl) := by
    obtain ⟨s,hs⟩ := (Slice.uniform k n).basic
    apply (hs K (Big K) (p ∘ Sum.inl) (g ∘ p ∘ Sum.inl) ?_).mp hg
    intro f _
    change _ ↔ QE.value (g ∘ (p ∘ Sum.inl)) f = 0
    rw [← QE.value_natural, map_eq_zero_iff g g.injective]
  have ht := generic_thin hk hd (big K) p h' (hb.map g)
  obtain ⟨s,hs⟩ := (regular k n d).thin.basic
  apply (hs K (Big K) p (g ∘ p) ?_).mpr ht
  intro f _
  rw [← QE.value_natural g p f, map_eq_zero_iff g g.injective]

theorem estimate (k n : ℕ) (hk : 117 ≤ k) :
    ∃ B : ℕ, ∀ (K : Type) [Field K] [IsAlgClosed K]
      (a : Param k n → K) (b : Frame k K) (t : Fin 117 → K)
      (A : Matrix (Fin k) (Fin k) K) (E : Finset K) (S : Finset (Fin k → K)),
      Good a → Proper b → 0<E.card →
      (∀ z∈S, ∀ i, z i∈E) →
      (∀ z∈S, ∃ u, Lands a b t u ∧ A.mulVec u=z) →
      S.card≤B*E.card^(k-117) := by
  obtain ⟨D,hD⟩ := (regular k n (k-117+1)).bound
  refine ⟨(D+1)^Fintype.card (Fin k),?_⟩
  intro K _ _ a b t A E S ha hb he hs hh
  apply ThinGrid.bound (d:=k-117+1) he hs _ (Nat.succ_pos _)
  intro π
  let p : Index k n (k-117+1) → K := Sum.elim a
    (Sum.elim b (Sum.elim t (fun i => A (π i.1) i.2)))
  obtain ⟨f,hf,hfd,ht⟩ := hD _ p (thin hk (Nat.lt_succ_self _) p ha hb)
  refine ⟨f,hf,hfd,?_⟩
  intro z hz
  obtain ⟨u,hu,rfl⟩ := hh z hz
  exact ht _ ⟨u,hu,fun i => rfl⟩

end SliceProj
end Turaudit.Exact
