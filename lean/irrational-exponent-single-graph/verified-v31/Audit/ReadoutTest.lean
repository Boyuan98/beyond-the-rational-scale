module

public import Audit.ReadoutBase
public import Mathlib.Data.Finset.Sum

/-! The three sorts of requests for the arithmetic lemma. Identification of the five common constants is built into the assignment. It is enforced in every batch, including an empty one. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Readout
open Finset Local Module
open scoped Classical
variable {L : Type} [Field L] {k b n : ℕ} {σ : L ≃+* L} {g z x y u v : L}
variable {t : Table L}

structure Probe (k : ℕ) (t : Table L) where
  lab : Lab k
  v : L → lab.L
  head : t.h.map v=lab.t.h

abbrev Query (t : Table L) := Symbols.Fact L ⊕ L ⊕ ↥t.S

def Image (x : L) (a : Probe k t) := a.lab.t.σ (a.v x)=a.v (t.σ x)

def Row (x : L) (a : Probe k t) :=
  a.v x∈a.lab.t.S ∧ (t.row x).map a.v=a.lab.t.row (a.v x)

def ask (k : ℕ) (t : Table L) (q : Query t) (a : Probe k t) :=
  match q with
  | .inl f => f.holds a.v
  | .inr (.inl y) => Image y a
  | .inr (.inr x) => Row x.val a

def requests (k : ℕ) (t : Table L) := Set.range (ask k t)

abbrev Proves (k : ℕ) (t : Table L) (u : ℕ) (A : Probe k t → Prop) :=
  Witness (requests k t) u A

abbrev Accepts (k : ℕ) (t : Table L) (b : ℕ) :=
  Cons (requests k t) b

theorem accepts {b : ℕ} (h : ∀ (F : Finset (Symbols.Fact L)) (Y : Finset L) (X : Finset (↥t.S)),
    F.card≤b → Y.card≤b → X.card≤b → ∃ a : Probe k t,
    (∀ f∈F,f.holds a.v) ∧ (∀ y∈Y,Image y a) ∧ (∀ x∈X,Row x.val a)) :
    Accepts k t b := by
  intro T hT ht
  have hi : ∀ i : ↥T, ∃ q, ask k t q=i.val := fun i => hT i.property
  choose g hg using hi
  let S := univ.image g
  have hs : S.card≤b := card_image_le.trans (by rw [card_univ,Fintype.card_coe];exact ht)
  obtain ⟨a,hf,hy,hx⟩ := h S.toLeft S.toRight.toLeft S.toRight.toRight
    (card_toLeft_le.trans hs) (card_toLeft_le.trans (card_toRight_le.trans hs))
    (card_toRight_le.trans (card_toRight_le.trans hs))
  have ha : ∀ q∈S, ask k t q a := by
    rintro (f|y|x) he
    · exact hf f (mem_toLeft.mpr he)
    · exact hy y (mem_toLeft.mpr (mem_toRight.mpr he))
    · exact hx x (mem_toRight.mpr (mem_toRight.mpr he))
  refine ⟨a,?_⟩
  intro A hA
  have hn := ha (g ⟨A,hA⟩) (Transport.on_image.mpr ⟨⟨A,hA⟩,mem_univ _,rfl⟩)
  rw [hg] at hn
  exact hn

theorem fields (k : ℕ) (t : Table L) :
    Local.Fields (requests k t) (K:=fun a => a.lab.L) (fun a => a.v) :=
  fun f => old (show (fun a : Probe k t => f.holds a.v)∈requests k t from ⟨.inl f,rfl⟩) (by decide)

theorem image (k : ℕ) (t : Table L) (x : L) : Proves k t 1 (Image x) :=
  old (base:=requests k t) (P:=Image x) ⟨.inr (.inl x),rfl⟩ (by decide)

theorem row (k : ℕ) (hx : x∈t.S) : Proves k t 1 (Row x) :=
  old (base:=requests k t) (P:=Row x) ⟨.inr (.inr ⟨x,hx⟩),rfl⟩ (by decide)

theorem Probe.gen (a : Probe k t) : a.v t.h.g=a.lab.t.h.g := congrArg Header.g a.head
theorem Probe.zed (a : Probe k t) : a.v t.h.z=a.lab.t.h.z := congrArg Header.z a.head
theorem Probe.a0 (a : Probe k t) : a.v t.h.a=a.lab.t.h.a := congrArg Header.a a.head
theorem Probe.w (a : Probe k t) : a.v t.h.w=a.lab.t.h.w := congrArg Header.w a.head
theorem Probe.target (a : Probe k t) : a.v t.h.target=a.lab.t.h.target := congrArg Header.target a.head

end Turaudit.Readout
