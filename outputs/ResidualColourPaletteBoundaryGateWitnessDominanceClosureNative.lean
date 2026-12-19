import ResidualColourPaletteBoundaryGateWitnessDominanceClosureSolver

namespace CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.FunctionalReach.Roots.Semantic.PairDemands.Latent.Generated.Saturation.MinimalPins.Exchange.Dominance.Closure

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.PinSummary.ExteriorScope.GuardImplicationTable (Oracle encOracle encRows)
open Support (Scope Setup)

set_option maxRecDepth 6500
set_option maxHeartbeats 1800000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev U := encUnary
private abbrev B := encBool
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev O := encOracle
private abbrev OC := encPair O C
private abbrev Mode := encPair O B
private abbrev St := encPair C B
private abbrev TickCode := encPair Mode St
private abbrev D := encRows
private abbrev Z := encPair R N
private abbrev Zs := encList Z
private abbrev Frames := encPair C Zs
private abbrev Frame := encPair Frames O
private abbrev ScopeCode := encPair D C
private abbrev Raw := encPair B (encPair ScopeCode R)
private abbrev Result := encOption B

theorem alphabetCount_poly : ComputableInPolyTime alphabetCount C U :=
  (length_list L).comp ((CanonicalResidual.AutarkyProfile.dedup_poly L).comp (flatten L))

theorem shortTest_poly : ComputableInPolyTime shortTest C B := by
  let lim := unary_le' (length_list L) (const 2)
  exact allWithInput (test := fun (_ : CNF Nat) (r : Clause Nat) => Decidable.decide (r.length ≤ 2))
    (id' (encIn := C)) (lim.comp (snd C R))

theorem initial_poly (mode : Bool) : ComputableInPolyTime (initial mode) C St := by
  cases mode
  · exact id'.prod (const false)
  · exact id'.prod shortTest_poly

theorem tick_poly : ComputableInPolyTime (fun p : (Oracle × Bool) × State => tick p.1 p.2) TickCode St := by
  let par := fst Mode St
  let state := snd Mode St
  let reduced := Dominance.project_poly.comp (par.fst'.prod state.fst')
  let next := snd TickCode C
  let saved := fst TickCode C
  let same := beq next saved.snd'.fst'
  have short : ComputableInPolyTime (fun p : ((Oracle × Bool) × State) × CNF Nat =>
      p.1.1.2 && shortTest p.2) (encPair TickCode C) B := by
    apply (saved.fst'.snd'.ite (shortTest_poly.comp next) (const false)).of_enc_eq
    intro p
    cases p.1.1.2 <;> rfl
  let update := next.prod (bool_or' same short)
  exact state.snd'.ite state (update.comp (id'.prod reduced))

private theorem cons_bits (r : Clause Nat) (rs : CNF Nat) :
    (C (r::rs)).length = 2*(R r).length+1+(C rs).length := by
  change (encList R (r::rs)).length = _ + (encList R rs).length
  simp only [length_encList,List.map_cons,List.sum_cons]

theorem refines_bits {xs ys : CNF Nat} (sub : Refines xs ys) :
    (C xs).length ≤ (C ys).length := by
  induction sub with
  | nil => exact le_rfl
  | cons h tail ih =>
    have bound := length_encList_sublist L h
    rw [cons_bits,cons_bits]
    change (R _).length ≤ (R _).length at bound
    omega

private theorem state_bits (mode : Bool) (q : Oracle × CNF Nat) (i : Nat) :
    (St ((tick (q.1,mode))^[i] (initial mode q.2))).length ≤ 2*(C q.2).length+2 := by
  let state : State := (tick (q.1,mode))^[i] (initial mode q.2)
  have rows : (C state.1).length ≤ (C q.2).length :=
    refines_bits (tick_rounds_refine (q.1,mode) q.2 i)
  have one : (B state.2).length = 1 := by cases state.2 <;> rfl
  change (St state).length ≤ _
  rw [St,length_encPair,one]
  omega

attribute [local irreducible] tick

theorem execute_poly (mode : Bool) : ComputableInPolyTime (execute mode) OC C := by
  let rows := snd O C
  let fuel := unary_add' (alphabetCount_poly.comp rows) (const 1)
  let par := (fst O C).prod (const (encOut := B) mode)
  have bound := ((PolyBounded.const 2).mul rows.polyBounded_length).add (PolyBounded.const 2)
  have loop := iterateWith (step := tick) par fuel ((initial_poly mode).comp rows)
    tick_poly bound (fun q i _ => state_bits mode q i)
  exact (fst C B).comp loop

theorem stabilize_poly : ComputableInPolyTime stabilize OC C := execute_poly false

theorem reduce_poly : ComputableInPolyTime reduce OC C := execute_poly true

theorem tryClosure_poly : ComputableInPolyTime tryClosure Frame Result := by
  let raw := fst Frames O
  let o := snd Frames O
  let input := (map Semantic.demand_poly).comp raw.snd'
  let reduced := reduce_poly.comp (o.prod input)
  exact Exchange.binaryAnswer_poly.comp (raw.fst'.prod reduced)

theorem solve_poly : ComputableInPolyTime solve ScopeCode Result :=
  (CanonicalResidual.BinaryTorsoPath.Mixed.orElse_poly tryClosure_poly Exchange.finish_poly).comp
    (Exchange.attach_poly.comp Latent.openFrame_poly)

private theorem scope_poly : ComputableInPolyTime Roots.preparedScope Raw ScopeCode := by
  let s := (snd B (encPair ScopeCode R)).fst'
  exact s.fst'.prod (WitnessSplit.trim_poly.comp s)

theorem attempt_poly : ComputableInPolyTime attempt Raw Result :=
  (fst B (encPair ScopeCode R)).ite (const (some false)) (solve_poly.comp scope_poly)

theorem run_poly : ComputableInPolyTime run C Result := by
  unfold run
  exact CanonicalResidual.BinaryTorsoPath.Mixed.orElse_poly
    (attempt_poly.comp WitnessSplit.prepare_poly) Generated.run_poly

end CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.FunctionalReach.Roots.Semantic.PairDemands.Latent.Generated.Saturation.MinimalPins.Exchange.Dominance.Closure