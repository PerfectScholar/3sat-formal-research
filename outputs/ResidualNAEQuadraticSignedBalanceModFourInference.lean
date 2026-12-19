import ResidualNAEQuadraticSignedBalanceModFour

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.ModFourInference

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Feedback (State Models OptionModels scopeNames pool)
open CanonicalResidual.ParityElimination.WidthTwo.SupportForest (edgeBit)
open CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Contraction (equations pins_hold)
set_option maxHeartbeats 1000000
set_option maxRecDepth 18000
attribute [local irreducible] ComputableInPolyTime

def opposed (s : State) (p : Pin) : State := (Trace.invert p::s.1,s.2)

/-- Refuting the opposite hard relation in the Z/4 relaxation preserves a
Boolean consequence, even if the unconditioned modular system is satisfiable. -/
def forces (s : State) (p : Pin) : Bool := !(ModFour.consistent (opposed s p))

theorem forces_sound (s : State) (a : Nat→Bool) (fit : Models s a) (p : Pin) (h : forces s p=true) :
    edgeBit a p.1=p.2 := by
  by_contra no
  have wrong := bne_iff_ne.mpr no
  have contrary : Models (opposed s p) a := by
    refine ⟨(pins_hold _ _).mpr ?_,fit.2⟩
    intro q qm
    rcases List.mem_cons.mp qm with rfl | tail
    · exact (Trace.invert_holds_iff a p).mpr wrong
    · exact (pins_hold _ _).mp fit.1 q tail
  have yes := ModFour.consistent_of_model _ a contrary
  simp [forces,yes] at h

def compactPool (ns : List Nat) : List Pin :=
  (pool ns.dedup).filter (fun p=>decide (p.1.1<p.1.2))

theorem compact_subset (ns : List Nat) : compactPool ns⊆pool ns := by
  intro p pm
  obtain ⟨left,right⟩ := (Feedback.pool_mem _ _).mp (List.mem_filter.mp pm).1
  exact (Feedback.pool_mem _ _).mpr ⟨List.mem_dedup.mp left,List.mem_dedup.mp right⟩

def forcePool (ns : List Nat) (s : State) : List Pin := (compactPool ns).filter (forces s)

def propagateWith (ns : List Nat) (s : State) : Option State :=
  if ModFour.consistent s then some ((s.1++forcePool ns s).dedup,s.2) else none

def propagate (s : State) : Option State := propagateWith (scopeNames s) s

theorem propagate_with_exact (ns : List Nat) (s : State) (a : Nat→Bool) :
    OptionModels (propagateWith ns s) a↔Models s a := by
  cases h : ModFour.consistent s with
  | false =>
    simp only [propagateWith,h,Bool.false_eq_true,ite_false,OptionModels,false_iff]
    intro fit
    have yes := ModFour.consistent_of_model s a fit
    rw [h] at yes
    contradiction
  | true =>
    simp only [propagateWith,h,ite_true,OptionModels,Models]
    rw [pins_hold,pins_hold]
    constructor
    · rintro ⟨fit,bal⟩
      exact ⟨fun p pm=>fit p (List.mem_dedup.mpr (List.mem_append_left _ pm)),bal⟩
    · rintro ⟨fit,bal⟩
      have model : Models s a := ⟨(pins_hold _ _).mpr fit,bal⟩
      refine ⟨?_,bal⟩
      intro p used
      rcases List.mem_append.mp (List.mem_dedup.mp used) with old | added
      · exact fit p old
      · exact forces_sound s a model p (List.mem_filter.mp added).2

theorem propagate_exact (s : State) (a : Nat→Bool) : OptionModels (propagate s) a↔Models s a :=
  propagate_with_exact _ _ _

theorem propagate_resources (ns : List Nat) (s out : State)
    (hit : propagateWith ns s=some out) (base : s.1⊆pool ns) :
    out.1⊆pool ns ∧ out.2=s.2 := by
  unfold propagateWith at hit
  split at hit
  · have eq := Option.some.inj hit
    subst out
    refine ⟨?_,rfl⟩
    intro p pm
    rcases List.mem_append.mp (List.mem_dedup.mp pm) with old | added
    · exact base old
    · exact compact_subset ns (List.mem_filter.mp added).1
  · contradiction

private abbrev N := encNat
private abbrev B := encBool
private abbrev P := encPin
private abbrev Ps := encPins
private abbrev Ns := encList N
private abbrev Bs := Constraint.encBalances
private abbrev S := Feedback.encState
private abbrev O := encOption S

theorem opposed_poly : ComputableInPolyTime (fun p : State×Pin=>opposed p.1 p.2) (encPair S P) S := by
  let src := fst S P
  let p := snd S P
  let inv := p.fst'.prod (bool_not.comp p.snd')
  exact (cons' inv src.fst').prod src.snd'

theorem forces_poly : ComputableInPolyTime (fun p : State×Pin=>forces p.1 p.2) (encPair S P) B :=
  bool_not.comp (ModFour.consistent_poly.comp opposed_poly)

theorem compact_pool_poly : ComputableInPolyTime compactPool Ns Ps := by
  let key := fst encKey B
  let keep := binary_lt' key.fst' key.snd'
  exact (filter keep).comp (Feedback.pool_poly.comp (AutarkyProfile.dedup_poly N))

attribute [local irreducible] forces ModFour.consistent in
theorem force_pool_poly : ComputableInPolyTime (fun p : List Nat×State=>forcePool p.1 p.2)
    (encPair Ns S) Ps := by
  let X := encPair Ns S
  let g := (fst X P).snd'
  let p := snd X P
  exact filterWithInput (test:=fun (p : List Nat×State) q=>forces p.2 q)
    (compact_pool_poly.comp (fst Ns S)) (forces_poly.comp (g.prod p))

attribute [local irreducible] forcePool ModFour.consistent in
theorem propagate_with_poly : ComputableInPolyTime (fun p : List Nat×State=>propagateWith p.1 p.2)
    (encPair Ns S) O := by
  let s := snd Ns S
  let base := (AutarkyProfile.dedup_poly P).comp (listAppend' s.fst' force_pool_poly)
  let next := (optionSome S).comp (base.prod s.snd')
  exact (ModFour.consistent_poly.comp s).ite next (const none)

attribute [local irreducible] propagateWith in
theorem propagate_poly : ComputableInPolyTime propagate S O :=
  propagate_with_poly.comp (Feedback.scope_poly.prod id')

#print axioms forces_sound
#print axioms propagate_exact
#print axioms propagate_resources
#print axioms propagate_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.ModFourInference



