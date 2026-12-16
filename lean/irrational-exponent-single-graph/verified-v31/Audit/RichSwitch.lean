module

public import Audit.RichWeights

/-! Change one arm at a time within a projected fibre. A prescribed next coordinate may be any function of the other arm. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Rich
open Finset SimpleGraph Cubic
open scoped Classical
variable {W : Type*} {T : Finset (Tri W)} {e e' : Pair W} {a b : Bool} {k : ℕ}
    {x x' : Tri W} {f : Tri W → W}

def reroute (a : Bool) (p : Pair W × Tri W) : Pair W :=
  if a then (p.1.1,p.2) else (p.2,p.1.2)

def route (T : Finset (Tri W)) (a b : Bool) (e : Pair W) :=
  fan T b (proj b (arm e a))

def demandAt (a b : Bool) (f : Tri W → W) (e : Pair W) :=
  pt (!b) (arm e a) = f (arm e (!a))

theorem route_ok (h : e ∈ pairs T) (hx : x ∈ route T a b e) :
    reroute a (e,x) ∈ pairs T ∧ loc b (reroute a (e,x)) = loc b e ∧
      edge (reroute a (e,x)) = edge e := by
  obtain ⟨ht,he⟩ := FinCount.mem.mp hx
  have hp := congrArg Prod.fst he
  have hl := congrArg Prod.snd he
  change pt b x = pt b (arm e a) at hp
  change label x = label (arm e a) at hl
  have hc := hl.trans (shared h a)
  cases a
  · exact ⟨FinCount.twins_mem.mpr ⟨⟨ht,member h true⟩,hc.trans (shared h true).symm⟩,
      Prod.ext hp rfl,hc⟩
  · exact ⟨FinCount.twins_mem.mpr ⟨⟨member h false,ht⟩,hc.symm⟩,Prod.ext rfl hp,rfl⟩

theorem route_inj (h : demandAt a b f e) (h' : demandAt a b f e')
    (hx : x ∈ route T a b e) (hx' : x' ∈ route T a b e')
    (he : reroute a (e,x) = reroute a (e',x')) : (e,x)=(e',x') := by
  have ho : arm e (!a) = arm e' (!a) := by
    cases a
    · exact (Prod.mk.inj he).2
    · exact (Prod.mk.inj he).1
  have hy : x=x' := by
    cases a
    · exact (Prod.mk.inj he).1
    · exact (Prod.mk.inj he).2
  subst x'
  have hp := (FinCount.mem.mp hx).2.symm.trans (FinCount.mem.mp hx').2
  have hn : pt (!b) (arm e a)=pt (!b) (arm e' a) := h.trans ((congrArg f ho).trans h'.symm)
  have hm : arm e a = arm e' a := by
    apply proj_ext hn
    rw [Bool.not_not]
    exact hp
  cases a
  · exact Prod.ext (Prod.ext hm ho) rfl
  · exact Prod.ext (Prod.ext ho hm) rfl

theorem prescribed (hd : Dense T k) {S : Finset (Pair W)} (hs : S ⊆ pairs T)
    (a b : Bool) (f : Tri W → W) (hf : ∀ e ∈ S, demandAt a b f e)
    (H : W × W → Prop) (hh : ∀ e ∈ S, H (loc b e)) :
    (k:ℝ)*mass T S ≤ mass T ((pairs T).filter fun e => H (loc b e)) := by
  apply sum_expand S (route T a b) (cost T) _ (reroute a) (nonneg T)
  · exact fun e he => hd b _ (member (hs he) a)
  · rintro ⟨e,x⟩ h ⟨e',x'⟩ h' he
    obtain ⟨he₁,hx⟩ := Pairing.mem_choices.mp h
    obtain ⟨he₂,hx'⟩ := Pairing.mem_choices.mp h'
    exact route_inj (hf _ he₁) (hf _ he₂) hx hx' he
  · intro e he x hx
    obtain ⟨hm,hl,ht⟩ := route_ok (hs he) hx
    exact ⟨mem_filter.mpr ⟨hm,hl.symm ▸ hh e he⟩,by unfold cost; rw [ht]⟩

end Turaudit.Rich
