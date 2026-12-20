module

public import Audit.SmallShape

/-! Frequency bounds usable on nonempty fibres. A minimum frequency in the original token set can be exchanged against a maximum among the excluded tokens. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Small
open Finset SimpleGraph Pairing Filter PowScale Real Topology
open scoped Classical
variable {E U V : Type*} {S T : Finset E} {x : E → U} {y : E → V} {H D K : ℕ}

def Few (S : Finset E) (x : E → U) (D : ℕ) : Prop :=
  ∀ u, (FinCount.slice S x u).card ≤ D

def Many (S : Finset E) (x : E → U) (H : ℕ) : Prop :=
  ∀ e ∈ S, H ≤ (FinCount.slice S x (x e)).card

theorem appears {e : E} (x : E → U) (he : e ∈ S) : x e ∈ locations S x :=
  mem_image_of_mem x he

theorem occurs {u : U} : u ∈ locations S x ↔ ∃ e ∈ S, x e=u := mem_image

theorem Few.of_used (h : ∀ e ∈ S, (FinCount.slice S x (x e)).card ≤ D) :
    Few S x D := by
  intro u
  rcases (FinCount.slice S x u).eq_empty_or_nonempty with he|⟨e,he⟩
  · simp [he]
  obtain ⟨hv,rfl⟩ := FinCount.mem.mp he
  exact h e hv

theorem Few.sub (h : Few S x D) (hs : T ⊆ S) : Few T x D :=
  fun u => (card_le_card (show FinCount.slice T x u ⊆ FinCount.slice S x u from
    fun _ ht => FinCount.mem.mpr ⟨hs (FinCount.mem.mp ht).1,(FinCount.mem.mp ht).2⟩)).trans (h u)

theorem Few.relax (h : Few S x D) (hd : D≤K) : Few S x K := fun u => (h u).trans hd

theorem Few.size (h : Few S x D) : S.card ≤ (locations S x).card*D :=
  FinCount.upper (fun _ he => appears _ he) fun _ _ => h _

theorem Many.size (h : Many S x H) : (locations S x).card*H ≤ S.card := by
  have he : ∀ e ∈ S, x e ∈ locations S x := fun _ hh => appears _ hh
  nth_rw 1 [FinCount.split he]
  rw [← smul_eq_mul,← sum_const]
  apply sum_le_sum
  intro u hu
  obtain ⟨e,he,rfl⟩ := occurs.mp hu
  exact h _ he

theorem loc_mono (x : E → U) (hs : T ⊆ S) : locations T x ⊆ locations S x :=
  image_mono x hs

theorem Many.ratio (h : Many S x H) (ht : T ⊆ S) (hl : Few T x D) :
    T.card*H ≤ S.card*D := by
  have he := hl.size.trans (Nat.mul_le_mul_right D (card_le_card (loc_mono x ht)))
  exact (Nat.mul_le_mul_right H he).trans ((mul_right_comm _ _ _).trans_le
    (Nat.mul_le_mul_right D h.size))

theorem twins_up (h : Few S x D) : (FinCount.twins S x).card ≤ S.card*D := by
  apply FinCount.upper (f:=Prod.fst)
  · rintro ⟨e,f⟩ ht; exact (FinCount.twins_mem.mp ht).1.1
  · intro e _
    apply le_trans _ (h (x e))
    apply card_le_card_of_injOn Prod.snd
    · rintro ⟨t,f⟩ ht
      obtain ⟨ht,he⟩ := FinCount.mem.mp ht
      obtain ⟨⟨_,hf⟩,hx⟩ := FinCount.twins_mem.mp ht
      exact FinCount.mem.mpr ⟨hf,hx.symm.trans (congrArg x he)⟩
    · intro t ht f hf he
      exact Prod.ext ((FinCount.mem.mp ht).2.trans (FinCount.mem.mp hf).2.symm) he

theorem twins_down (h : Many S x H) : S.card*H ≤ (FinCount.twins S x).card := by
  have he : ∀ e ∈ S, x e ∈ locations S x := fun _ ht => appears _ ht
  rw [FinCount.twin_count he,FinCount.split he,sum_mul]
  apply sum_le_sum
  intro u hu
  obtain ⟨e,he,rfl⟩ := occurs.mp hu
  rw [sq]
  exact Nat.mul_le_mul_left _ (h _ he)

end Turaudit.Small
