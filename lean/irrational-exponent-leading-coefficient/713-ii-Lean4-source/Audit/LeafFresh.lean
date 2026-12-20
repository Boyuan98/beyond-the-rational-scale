module

public import Audit.LeafEligible

/-! All six individual coordinates of an eligible leaf are injective at a fixed root, including the mate and its companion line. Only the anchor is shared. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.LeafSupply
open SimpleGraph Finset Transport Boards Real Filter
open scoped Classical
variable {W : Type*} [Fintype W] {G : SimpleGraph W} {q K : ℕ} {s : UnitScale}
    {T : Tables s G q} {N h b₀ : ℝ} {A B P L F : Finset W} {x y z a b j : W}
variable {u v : Cell W} {e f : Leaf W} {J I : Finset (Leaf W)}

def through (T : Tables s G q) (J : Finset (Leaf W)) (x : W) :=
  J.filter fun e => Eligible T e x

theorem through_iff : e∈through T J x ↔ e∈J ∧ Eligible T e x := on_filter

def fields (T : Tables s G q) (d : Fin 6) : Leaf W → W :=
  ![first,right,colour T,mate,main T,extra T] d

theorem Eligible.same (he : e∈leaves T A a) (hf : f∈leaves T A a)
    (hu : Eligible T e x) (hv : Eligible T f x) (hz : Wire.member z (triple T e.1))
    (hz' : Wire.member z (triple T f.1)) : e=f :=
  by_main he hf ((hu.light z hz).unique
    (T.physical.witness _ (in_tab (main_cell he)) _ hz) hu.onLine
    (T.physical.witness _ (in_tab (main_cell hf)) _ hz') hv.onLine)

theorem field_inj (T : Tables s G q) (A : Finset W) (a x : W) (d : Fin 6) :
    Set.InjOn (fields T d) (through T (leaves T A a) x) := by
  intro e he f hf hh
  obtain ⟨he,hu⟩ := through_iff.mp he
  obtain ⟨hf,hv⟩ := through_iff.mp hf
  have hc (h : colour T e=colour T f) : e=f :=
    Eligible.same (z:=colour T e) he hf hu hv (.inr (.inr rfl)) (.inr (.inr h))
  have hm (h : e.2=f.2) : e=f := hc
    ((equal_colour he).trans ((congrArg (ink T) h).trans (equal_colour hf).symm))
  fin_cases d
  · exact Eligible.same (z:=first e) he hf hu hv (.inl rfl) (.inl hh)
  · exact Eligible.same (z:=right e) he hf hu hv (.inr (.inl rfl)) (.inr (.inl hh))
  · exact hc hh
  · exact hm (Prod.ext hh ((fixed he).trans (fixed hf).symm))
  · exact by_main he hf hh
  · exact hm (key (mate_cell he) (mate_cell hf) hh)

omit [Fintype W] in
theorem avoid {D I : Type*} [Fintype I] {S : Finset D} {F : Finset W} {g : I → D → W}
    (hi : ∀ i, Set.InjOn (g i) S) (hh : Fintype.card I*F.card < S.card) :
    ∃ d∈S, ∀ i, g i d∉F := by
  by_contra! he
  let H := fun i => S.filter (fun d => g i d∈F)
  have hf (i) (_ : i∈univ) : (H i).card ≤ F.card := by
    apply card_le_card_of_injOn (g i)
    · exact fun _ h => (on_filter.mp h).2
    · exact (hi i).mono (show (H i : Set D) ⊆ S from fun _ h => (on_filter.mp h).1)
  have hs : S ⊆ univ.biUnion H := by
    intro d hd
    obtain ⟨i,hh⟩ := he d hd
    exact mem_biUnion.mpr ⟨i,mem_univ _,on_filter.mpr ⟨hd,hh⟩⟩
  apply hh.not_ge
  have hc := (card_le_card hs).trans (card_biUnion_le.trans (sum_le_card_nsmul _ _ _ hf))
  simpa using hc

end Turaudit.LeafSupply
