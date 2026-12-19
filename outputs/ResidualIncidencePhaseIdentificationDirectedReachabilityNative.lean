import ResidualIncidencePhaseIdentificationDirectedReachabilityEntry

namespace CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Indexed.Incidence.PhaseIdentification.Directed.Reachability

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.PinSummary.ExteriorScope.GuardImplicationTable (Oracle encOracle)
open CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination (pivots_poly narrow_poly narrow)

set_option maxRecDepth 19500
set_option maxHeartbeats 2000000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev F := encCNF
private abbrev Ns := encList N
private abbrev E := encPair N L
private abbrev Es := encList E
private abbrev O := encOracle
private abbrev V := encPair R N
private abbrev D := encPair Ns Es
private abbrev Info := encPair Ns O
private abbrev Q := encPair Es Ns
private abbrev Work := encPair Es D
private abbrev Verdict := encOption B

private theorem topology_poly : ComputableInPolyTime topology Es F := by
  let source := (fst N L).prod (const (encOut := B) false)
  let target := (snd N L).fst'.prod (const (encOut := B) true)
  exact map (cons' source (cons' target (const [])))

private theorem tag_poly : ComputableInPolyTime tag N V :=
  (const (encOut := R) []).prod id'

private theorem before_poly :
    ComputableInPolyTime (fun p : Oracle × (Nat × Nat) => before p.1 p.2.1 p.2.2)
      (encPair O (encPair N N)) B := by
  let p := snd O (encPair N N)
  let mapped := (tag_poly.comp p.fst').prod (tag_poly.comp p.snd')
  exact Source.before_poly.comp ((fst O (encPair N N)).prod mapped)

attribute [local irreducible] before topology in
theorem roots_poly : ComputableInPolyTime (fun p : List Nat × List Rule => roots p.1 p.2) D Ns := by
  let setup := (fst Ns Es).prod (CanonicalResidual.PinSummary.ExteriorScope.GuardImplicationTable.build_poly.comp (topology_poly.comp (snd Ns Es)))
  let scan := fst (encPair Info N) N
  let probe := before_poly.comp
    (scan.fst'.snd'.prod ((snd (encPair Info N) N).prod scan.snd'))
  let earlier := anyWithInput (test := fun (q : (List Nat × Oracle) × Nat) x =>
    before q.1.2 x q.2) (fst Info N).fst' probe
  let choose := filterWithInput (test := fun (p : List Nat × Oracle) y =>
    !(p.1.any fun x => before p.2 x y)) (fst Ns O) (bool_not.comp earlier)
  exact choose.comp setup

private theorem front_poly :
    ComputableInPolyTime (fun p : List Rule × List Nat => front p.1 p.2) Q (encOption E) := by
  let seen := (fst Q E).snd'
  let edge := snd Q E
  let eligible := bool_and' (contains seen edge.fst') (bool_not.comp (contains seen edge.snd'.fst'))
  exact findWithInput (test := fun (p : List Rule × List Nat) e => ready p.2 e) (fst Es Ns) eligible

attribute [local irreducible] front in
private theorem step_poly : ComputableInPolyTime (fun p : List Rule × State => step p.1 p.2) Work D := by
  let data := (fst Es D).prod (snd Es D).fst'
  let env := (fst Work E).snd'
  let picked := snd Work E
  let add := (cons' picked.snd'.fst' env.fst').prod (cons' picked env.snd')
  apply (optionElimWithInput (body := fun (p : List Rule × State) e => extend p.2 e)
    (front_poly.comp data) (snd Es D) add).of_enc_eq
  intro p
  cases h : front p.1 p.2.1 <;> simp [step,Function.comp_apply,h]

private theorem step_bits (es : List Rule) (s : State) :
    (D (step es s)).length ≤ (D s).length + (8 * (Es es).length + 8) := by
  cases change_ : front es s.1 with
  | none =>
    rw [show step es s = s by simp [step,change_]]
    omega
  | some e =>
    have inside : e ∈ es := List.mem_of_find?_eq_some change_
    have bound : (E e).length ≤ (Es es).length := length_le_encList_of_mem E inside
    have child : (N e.2.1).length ≤ (Es es).length :=
      ((length_le_encPair_left N B e.2).trans (length_le_encPair_right N L e)).trans bound
    rw [show step es s = extend s e by simp [step,change_],length_encPair,length_encPair]
    simp only [extend,Ns,Es,encList_cons,List.length_append,length_frame]
    change _ ≤ _ + (8 * (Es es).length + 8)
    omega

attribute [local irreducible] step roots in
theorem forest_poly : ComputableInPolyTime (fun p : List Nat × List Rule => forest p.1 p.2) D Es := by
  let scope := snd Ns Es
  let count := unary_sub' ((length_list N).comp (fst Ns Es)) ((length_list N).comp roots_poly)
  let begin := roots_poly.prod (const (encOut := Es) [])
  have growth : PolyBounded (fun p : List Nat × List Rule => (D p).length)
      (fun p => 8 * (Es p.2).length + 8) :=
    ((PolyBounded.const 8).mul scope.polyBounded_length).add (.const 8)
  let run := iterateWith_of_bounded_growth (step := step) scope count begin step_poly growth
    (fun p s => step_bits p.2 s)
  exact (listReverse E).comp ((snd Ns Es).comp run)

private theorem optionList_poly : ComputableInPolyTime (Option.toList (α := Rule)) (encOption E) Es := by
  apply (optionElimWithInput (body := fun (_ : Option Rule) e => [e])
    id' (const []) (cons' (snd (encOption E) E) (const []))).of_enc_eq
  intro k
  cases k <;> rfl

attribute [local irreducible] anyCandidate in
private theorem outgoing_poly :
    ComputableInPolyTime (fun p : (Rows × List Nat) × Nat => outgoing p.1.1 p.1.2 p.2)
      (encPair (encPair F Ns) N) Es := by
  let atX := encPair (encPair F Ns) N
  let env := fst atX N
  let x := env.snd'
  let y := snd atX N
  let query := env.fst'.fst'.prod (x.prod y)
  exact flatMapWithInput (f := fun (p : (Rows × List Nat) × Nat) y =>
    (anyCandidate p.1.1 p.2 y).toList) (fst (encPair F Ns) N).snd'
    (optionList_poly.comp (anyCandidate_poly.comp query))

attribute [local irreducible] outgoing in
theorem discover_poly : ComputableInPolyTime discover F D := by
  let result := flatMapWithInput (f := fun (p : Rows × List Nat) x => outgoing p.1 p.2 x)
    (snd F Ns) outgoing_poly
  exact ((snd F Ns).prod result).comp (id'.prod pivots_poly)

attribute [local irreducible] discover forest in
theorem schedule_poly : ComputableInPolyTime schedule F Es := forest_poly.comp discover_poly

attribute [local irreducible] schedule Directed.rewrite in
theorem batch_poly : ComputableInPolyTime batch F F := Directed.rewrite_poly.comp (schedule_poly.prod id')

attribute [local irreducible] Directed.solve Contextual.solve batch narrow in
theorem solve_poly : ComputableInPolyTime solve F Verdict := by
  let fallback := narrow_poly.ite (Contextual.solve_poly.comp batch_poly) (const none)
  let program := optionElimWithInput (body := fun (_ : Rows) b => some b)
    Directed.solve_poly fallback ((optionSome B).comp (snd F B))
  exact program.of_enc_eq (fun f => by unfold solve; cases Directed.solve f <;> rfl)

#print axioms roots_poly
#print axioms forest_poly
#print axioms discover_poly
#print axioms batch_poly
#print axioms solve_poly

end CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Indexed.Incidence.PhaseIdentification.Directed.Reachability
