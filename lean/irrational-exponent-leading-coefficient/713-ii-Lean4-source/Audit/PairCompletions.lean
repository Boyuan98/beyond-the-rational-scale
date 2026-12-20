module

public import Audit.PairWeight

/-! Two distinct finite counting arguments for §14.6. At fixed
(v,i,C,x') count the entire fibre. At a fixed state and witness
the two base points, the state entries, v and C are fixed. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Pairing
open Finset
open scoped Classical
variable {X I : Type*} [Fintype X] (D : Board X I)

def left (k : Key X I) (x' : X) :=
  choices (D.N k.1 ∩ D.N x') (short D k.2.1)

def right (k : Key X I) (j : I) :=
  choices (D.N k.1) fun b => short D k.2.1 b ×ˢ short D j b

theorem left_le {k : Key X I} {x' : X} (hx : x' ∈ D.sel k.1) :
    (left D k x').card ≤ D.d * D.p :=
  (choices_le fun b _ => short_le D k.2.1 b).trans
    (Nat.mul_le_mul_right _ (D.width_sel _ _ hx))

theorem right_le (k : Key X I) (j : I) :
    (right D k j).card ≤ D.u * D.p^2 := by
  apply le_trans _ (Nat.mul_le_mul_right _ (D.width k.1))
  apply choices_le
  intro b _
  rw [card_product,sq]
  exact Nat.mul_le_mul (short_le _ _ _) (short_le _ _ _)

def allRest (H : ℕ) (k : Key X I) (x' : X) :=
  choices (branches D H k x') fun r => left D k x' ×ˢ right D k r.1

def factor := (D.d*D.p)*(D.u*D.p^2)

theorem allRest_le (H : ℕ) {k : Key X I} {x' : X} (hx : x' ∈ D.sel k.1) :
    (allRest D H k x').card ≤ (branches D H k x').card * factor D := by
  apply choices_le
  intro r _
  rw [card_product]
  exact Nat.mul_le_mul (left_le D hx) (right_le D k r.1)

theorem rest_mem {e : Edge X I} {H : ℕ} (he : Legal D e) (hc : Truncated D H e)
    (a : Slot) : rest a e ∈ allRest D H (key a e).1 (key a e).2 := by
  have hx' := (on_short D (he.through a.1 (!a.2))).2.1
  exact mem_choices.mpr ⟨branch_at D he hc a,mem_product.mpr
    ⟨mem_choices.mpr ⟨mem_inter.mpr ⟨he.base _,hx'⟩,he.through _ _⟩,
     mem_choices.mpr ⟨he.base _,mem_product.mpr ⟨he.through _ _,he.through _ _⟩⟩⟩⟩

/-- The step using |U ∩ N(x')| ≤ d is valid for keys with a nonempty
fibre, even when arbitrary unselected rows have larger intersections. -/
theorem completion {T : Finset (Edge X I)} {H : ℕ}
    (hT : ∀ e ∈ T, Legal D e ∧ Truncated D H e)
    (a : Slot) (k : Key X I) (x' : X) :
    ((T.filter fun e => key a e = (k,x')).card : ℝ) ≤ Q D H k x' * factor D := by
  unfold Q
  rw [← Nat.cast_mul,Nat.cast_le]
  let S := T.filter fun e => key a e = (k,x')
  rcases S.eq_empty_or_nonempty with hs|⟨e,he⟩
  · change S.card ≤ _
    rw [hs,card_empty]
    exact Nat.zero_le _
  have hx : x' ∈ D.sel k.1 := by
    obtain ⟨h,hk⟩ := mem_filter.mp he
    change (k,x').2 ∈ D.sel (k,x').1.1
    rw [← hk]
    exact (hT e h).1.chosen _ _
  apply le_trans _ (allRest_le D H hx)
  apply card_le_card_of_injOn (rest a)
  · intro f hf
    obtain ⟨h,hk⟩ := mem_filter.mp hf
    have r := rest_mem D (hT f h).1 (hT f h).2 a
    rw [hk] at r
    exact r
  · intro f hf g hg hr
    exact key_rest ((mem_filter.mp hf).2.trans (mem_filter.mp hg).2.symm) hr

def localRest (H : ℕ) (k : Key X I) (x' : X) (b : I) :=
  choices (branches D H k x') fun r => short D k.2.1 b ×ˢ short D r.1 b

theorem localRest_le (H : ℕ) (k : Key X I) (x' : X) (b : I) :
    (localRest D H k x' b).card ≤ (branches D H k x').card * D.p^2 := by
  apply choices_le
  intro r _
  rw [card_product,sq]
  exact Nat.mul_le_mul (short_le _ _ _) (short_le _ _ _)

omit [Fintype X] in
def localCode (a : Slot) (e : Edge X I) :=
  ((e.wit (!a.2),e.z),e.row (!a.1) a.2,e.row (!a.1) (!a.2))

theorem local_mem {e : Edge X I} {H : ℕ} (he : Legal D e) (hc : Truncated D H e)
    (a : Slot) : localCode a e ∈ localRest D H (key a e).1 (key a e).2 (e.base (!a.1)) :=
  mem_choices.mpr ⟨branch_at D he hc a,mem_product.mpr ⟨he.through _ _,he.through _ _⟩⟩

omit [Fintype X] in
theorem code_unique {a : Slot} {e f : Edge X I} (hs : state a.1 e = state a.1 f)
    (hi : e.wit a.2 = f.wit a.2) (hr : localCode a e = localCode a f) : e=f := by
  obtain ⟨hk,hb,hx⟩ := at_state hs hi
  apply key_rest hk
  simp only [localCode,Prod.mk.injEq] at hr
  simp only [rest,hx,hb,hr.1.1,hr.1.2,hr.2.1,hr.2.2]

omit [Fintype X] in
def fibre (T : Finset (Edge X I)) (a : Slot) (s : State X I) (i : I) :=
  T.filter fun e => state a.1 e = s ∧ e.wit a.2 = i

theorem local_count {T : Finset (Edge X I)} {H : ℕ}
    (hT : ∀ e ∈ T, Legal D e ∧ Truncated D H e)
    {a : Slot} {s : State X I} {i : I} {e : Edge X I} (he : e ∈ fibre T a s i) :
    ((fibre T a s i).card:ℝ) ≤ Q D H (key a e).1 (key a e).2 * (D.p:ℝ)^2 := by
  unfold Q
  rw [← Nat.cast_pow,← Nat.cast_mul,Nat.cast_le]
  apply le_trans _ (localRest_le D H _ _ (e.base (!a.1)))
  apply card_le_card_of_injOn (localCode a)
  · intro f hf
    obtain ⟨h,hs,hi⟩ := mem_filter.mp hf
    obtain ⟨_,hs',hi'⟩ := mem_filter.mp he
    obtain ⟨hk,hb,_⟩ := at_state (a:=a) (hs.trans hs'.symm) (hi.trans hi'.symm)
    have hr := local_mem D (hT f h).1 (hT f h).2 a
    rw [hk,hb] at hr
    exact hr
  · intro f hf g hg hr
    obtain ⟨_,hs,hi⟩ := mem_filter.mp hf
    obtain ⟨_,hs',hi'⟩ := mem_filter.mp hg
    exact code_unique (a:=a) (hs.trans hs'.symm) (hi.trans hi'.symm) hr

end Turaudit.Pairing
