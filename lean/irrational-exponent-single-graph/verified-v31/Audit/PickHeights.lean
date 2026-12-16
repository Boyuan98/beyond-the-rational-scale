module

public import Audit.PickPanel

/-! A single cut by the larger local degree controls both endpoint degrees. A second cut records the number of choices at a surviving incidence. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Pick
open Finset SimpleGraph Cubic Rect Steps High Pairing
open scoped Classical
variable {W : Type*} [Fintype W] {D : Board W W} {G : SimpleGraph W} {A : Finset (W × W)}
    {Γ : Finset (Square W)} {L : W → W → Finset (W × W)}
    {B g q K n : ℕ} {v i : W} {hn : R0.Legal n}
variable {T U : Finset (Square W)} {c z : W}

theorem height_degree (h : Inside G (tableOf D)) (a : W × W) :
    height D a ≤ G.degree a.2 := by
  rw [← G.card_neighborFinset_eq_degree]
  apply card_le_card
  intro z hz
  exact (G.mem_neighborFinset _ _).mpr (h.adj z a.2 (mem_filter.mp hz).2).symm

theorem by_height (h : Panel D Γ) (hg : Inside G (tableOf D)) (hr : ∀ x, G.degree x ≤ K) :
    ∃ T : Finset (Square W), ∃ g : ℕ, T ⊆ orientSet D Γ ∧
      0<g ∧ (∀ t ∈ T, height D (place t) ≤ g ∧ g ≤ 2*height D (place t)) ∧
      Γ.card ≤ 2*bins K*T.card := by
  let S := orientSet D Γ
  let f := height D ∘ place
  have hb : ∀ t ∈ S, f t ≤ K := fun _ _ => (height_degree hg _).trans (hr _)
  have hz : ∀ t ∈ S, f t = 0 → (1:ℕ) = 0 :=
    fun t ht he => False.elim ((height_pos h t (mem_filter.mp ht).1).ne' he)
  have hn : (range (bins K)).Nonempty := ⟨0,mem_range.mpr (Nat.succ_pos _)⟩
  obtain ⟨i,_,hm⟩ := exists_max_image _ (fun i => (bucket S f i).card) hn
  have hc := by_bins S f (fun _ => 1) hb hz
  simp only [sum_const,nsmul_eq_mul,mul_one] at hc
  refine ⟨bucket S f i,2*2^i,filter_subset _ _,by positivity,?_,?_⟩
  · intro t ht
    obtain ⟨hp,hi⟩ := (mem_filter.mp ht).2
    rw [← hi]
    have hs := Nat.lt_pow_succ_log_self (by decide : 1<2) (f t)
    rw [pow_succ'] at hs
    exact ⟨hs.le,Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ hp.ne')⟩
  · rw [mul_assoc]
    exact (half h).trans (Nat.mul_le_mul_left _ (hc.symm.trans_le
      (by simpa using sum_le_card_nsmul _ _ _ hm)))

def active (T : Finset (Square W)) := T.image place
def fan (T : Finset (Square W)) (v i : W) := children T place item (v,i)

theorem mem_children {X Y Z : Type*} {S : Finset X} {p : X → Y} {q : X → Z} {b : Y} {c : Z} :
    c ∈ children S p q b ↔ ∃ t ∈ S, p t=b ∧ q t=c := by
  simp only [children,mem_image,FinCount.mem,and_assoc]

omit [Fintype W] in
theorem mem_fan : (c,z) ∈ fan T v i ↔ ((v,z),i,c) ∈ T := by
  constructor
  · intro he
    obtain ⟨⟨⟨v',z'⟩,i',c'⟩,ht,hx,hq⟩ := mem_children.mp he
    simp only [place,item,Prod.mk.injEq] at hx hq
    obtain ⟨rfl,rfl⟩ := hx
    obtain ⟨rfl,rfl⟩ := hq
    exact ht
  · exact fun ht => mem_children.mpr ⟨_,ht,rfl,rfl⟩

end Turaudit.Pick
