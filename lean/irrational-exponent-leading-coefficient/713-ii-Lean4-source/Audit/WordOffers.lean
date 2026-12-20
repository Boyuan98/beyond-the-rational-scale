module

public import Audit.WordProbability

/-! On any subset of V the table actually supplies the options and the replacement law for every use, in both colours. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Transport
open SimpleGraph Finset Boards Wire Selector
open scoped Classical
variable {W : Type*} [Fintype W] {G : SimpleGraph W} {q K m : ℕ}
    {s : UnitScale} {T : Tables s G q} {i : Bool} {x y z a b : W}
variable {w : Spell W} {p r : Track W}
variable {N b₀ : ℝ}

def alphabet (T : Tables s G q) (K : ℕ) (N : ℝ) (V : Finset W) : Alphabet (↥V) W :=
  ⟨Subtype.val,Usable T K N⟩

theorem Room.offers {A X J P L : Type*} [Fintype A] [Fintype X] {n : ℕ}
    (D : Specs n A X) (t : Forest X J P L)
    (h : Room N K (Sample.budget (Pos n A X) (Use n A X))) (hb : Bounds N b₀ T)
    {V : Finset W} (hv : V ⊆ T.V) :
    Wire.Offers D t T.physical K (alphabet T K N V) T.options T.coords where
  starts x := Tables.quality hb (hv x.property) h.options
  targets _ _ _ hu := Tables.quality hb (Usable.ends hu).2.1 h.options
  colours d x z w hu j := Tables.on_frame ((sound (show Usable T K N d x z w from hu).1).1.tinted j)
  replace u _ _ k hu := Usable.replace D t k u hu h hb (fun _ => rfl)

end Turaudit.Transport
