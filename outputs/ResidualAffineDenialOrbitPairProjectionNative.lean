import ResidualAffineDenialOrbitPairProjection

namespace CanonicalResidual.PhaseJoin.AffineDenialOrbit.Cells.AffineComplement.PairClosure.Projection

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineRows (encSystem encNames)
open CanonicalResidual.BinaryFrameMonomials.SharedProjection.JointHull.Peel.PairEquation.BlockRepair.TwoDirections.BatchRepair.ParityInterface.BoardProjection.BinaryPackets
  (present_poly)

set_option maxHeartbeats 4700000
set_option maxRecDepth 23000
attribute [local irreducible] ComputableInPolyTime

private abbrev G := encSystem
private abbrev K := encNames
private abbrev B := encBool
private abbrev N := encNat
private abbrev L := encPair N B
private abbrev C := encList L
private abbrev Fm := encCNF
private abbrev R := encPair N N
private abbrev Rs := encList R
private abbrev T := encPair G (encList encBits)
private abbrev J := encPair (encPair (encPair G G) encBits) (encList T)
private abbrev Job := encPair J R
private abbrev S := encPair B Fm
private abbrev Cmd := encPair (encPair J S) R

theorem orderedPairs_poly : ComputableInPolyTime orderedPairs K Rs := by
  let root := encPair K N
  let scan := fst root N
  let y := snd root N
  let lt := binary_lt' scan.snd' y
  let after := filterWithInput (test := fun (p : List Nat × Nat) y => decide (p.2 < y)) (fst K N) lt
  let add := mapWithInput (f := fun (p : List Nat × Nat) y => (p.2,y)) after (scan.snd'.prod y)
  exact flatMapWithInput (f := fun (ns : List Nat) x => (ns.filter fun y => x < y).map fun y => (x,y)) id' add

theorem scopes_poly : ComputableInPolyTime scopes J Rs := orderedPairs_poly.comp Feedback.names_poly

private theorem pinnedAt_poly (b c : Bool) :
    ComputableInPolyTime (fun p : Feedback.Input × Scope => pinPair p.1 p.2.1 p.2.2 b c) Job J := by
  let xy := snd J R
  exact (pinPair_poly b c).comp (((fst J R).prod xy.fst').prod xy.snd')

private theorem emit_poly (b c : Bool) :
    ComputableInPolyTime (fun p : Feedback.Input × Scope => emit p.1 p.2 (b,c)) Job (encOption C) := by
  let xy := snd J R
  let x := xy.fst'.prod (const (encOut := B) (!b))
  let y := xy.snd'.prod (const (encOut := B) (!c))
  let row := cons' x (cons' y (const []))
  exact (refutes_poly.comp (pinnedAt_poly b c)).ite ((optionSome C).comp row) (const none)

attribute [local irreducible] emit in
theorem batch_poly :
    ComputableInPolyTime (fun p : Feedback.Input × Scope => batch p.1 p.2) Job Fm := by
  let flags := cons' (emit_poly false false) (cons' (emit_poly false true)
    (cons' (emit_poly true false) (cons' (emit_poly true true) (const []))))
  refine ((present_poly C).comp flags).of_enc_eq fun p => ?_
  change Fm (((choices.map (emit p.1 p.2)).filterMap id)) = Fm (batch p.1 p.2)
  simp only [List.filterMap_map,Function.comp_def,id_eq,batch]

theorem dead_poly : ComputableInPolyTime dead Fm B :=
  bool_not.comp TwoSAT.computableInPolyTime_solve

attribute [local irreducible] dead batch in
theorem tick_poly :
    ComputableInPolyTime (fun p : (Feedback.Input × State) × Scope => tick p.1.1 p.1.2 p.2) Cmd S := by
  let env := fst (encPair J S) R
  let state := env.snd'
  let batchOnce := batch_poly.comp (env.fst'.prod (snd (encPair J S) R))
  let rest := encPair S Fm
  let old := fst S Fm
  let added := snd S Fm
  let empty := (listIsEmpty' C).comp added
  let join := listAppend' old.snd' added
  let check := (dead_poly.prod (id' (encIn := Fm))).comp join
  exact state.fst'.ite state ((empty.ite old check).comp (state.prod batchOnce))

attribute [local irreducible] dead batch in
private theorem growth_bound (p : Feedback.Input) (state : State) (s : Scope) :
    (S (tick p state s)).length ≤ (S state).length + (Fm (batch p s)).length := by
  unfold tick
  split
  · omega
  · dsimp only []
    split
    · omega
    · simp only [S,length_encPair,encBool_apply,List.length_singleton]
      change 3 + (encList C (state.2 ++ batch p s)).length ≤
        3 + (encList C state.2).length + (encList C (batch p s)).length
      simp only [encList_append,List.length_append,Nat.add_assoc,le_refl]

private theorem catalogue_poly :
    ComputableInPolyTime (fun p : Feedback.Input => (scopes p).map (batch p)) J (encList Fm) :=
  mapWithInput (f := batch) scopes_poly batch_poly

theorem scan_poly : ComputableInPolyTime scan J S := by
  refine foldlWithInput_of_bounded_growth (encA := R) (encL := Rs) (encB := S)
    (list := scopes) (step := tick)
    (growth := fun p => (encList Fm ((scopes p).map (batch p))).length) (const (false,[]))
    ⟨scopes_poly,tick_poly,inferInstance,inferInstance⟩ ⟨catalogue_poly.polyBounded_length,?_⟩
  intro p state s used
  have amount := length_le_encList_of_mem Fm (List.mem_map_of_mem (f := batch p) used)
  exact (growth_bound p state s).trans (Nat.add_le_add_left amount _)

theorem rejects_poly : ComputableInPolyTime rejects J B := scan_poly.fst'

#print axioms batch_poly
#print axioms scan_poly
#print axioms rejects_poly

end CanonicalResidual.PhaseJoin.AffineDenialOrbit.Cells.AffineComplement.PairClosure.Projection
