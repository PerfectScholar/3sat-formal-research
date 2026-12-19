import ResidualConditionalHornFeedbackModel
import ResidualConditionalHornPortConflictNative

namespace CanonicalResidual.ConditionalHornPairs.Regional.PairPorts.Feedback

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open ConsequenceClosure (signedNames signedNames_mem)

set_option maxRecDepth 19500
set_option maxHeartbeats 1450000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev Ns := encList N
private abbrev P := encPair C R
private abbrev O := encOption B

theorem signed_names_poly : ComputableInPolyTime signedNames Ns R := by
  let v := snd Ns N
  let no := v.prod (const (encOut := B) false)
  let yes := v.prod (const (encOut := B) true)
  exact flatMapWithInput (f := fun (_ : Names) v => [(v,false),(v,true)]) id'
    (cons' no (cons' yes (const [])))

attribute [local irreducible] CNF.restrictList Regional.decideRegion in
private theorem pin_step_poly :
    ComputableInPolyTime (fun p : (Rows × List Lit) × Nat => pinStep p.1.1 p.1.2 p.2)
      (encPair P N) R := by
  let input := fst P N
  let v := snd P N
  let trial := cons' (v.prod (const (encOut := B) false)) input.snd'
  let result := Regional.decide_region_poly.comp
    (SemanticSupport.FloodClosure.restrictList_poly.comp (input.fst'.prod trial))
  let bit := beq result (const (encOut := O) (some false))
  exact cons' (v.prod bit) input.snd'

attribute [local irreducible] pinStep in
theorem assignment_trail_poly : ComputableInPolyTime assignmentTrail C R := by
  let vars := CNF.computableInPolyTime_distinctVars N
  let alphabet := signed_names_poly.comp vars
  refine foldlWith_of_bounded_growth (step := pinStep) (id' (encIn := C)) vars (const [])
    pin_step_poly alphabet.polyBounded_length ?_
  intro f pins v used
  have present : choosePin f pins v ∈ signedNames f.distinctVars := signedNames_mem.mpr used
  have one := length_encList_sublist L (List.singleton_sublist.mpr present)
  simp only [encList_cons,encList_nil,List.length_append,List.length_nil,Nat.add_zero] at one
  unfold pinStep
  change ((encList L) (choosePin f pins v :: pins)).length ≤
    ((encList L) pins).length + ((encList L) (signedNames f.distinctVars)).length
  simp only [encList_cons,List.length_append]
  omega

private theorem eval_names_poly :
    ComputableInPolyTime (fun p : Rows × Names => p.1.eval p.2.contains) (encPair C Ns) B := by
  let input := encPair C Ns
  exact CNF.computableInPolyTime_eval (fst C Ns) (contains (fst input N).snd' (snd input N))

attribute [local irreducible] assignmentTrail in
theorem model_search_poly : ComputableInPolyTime modelSearch C (encOption Ns) := by
  let names := ((map (fst N B)).comp (filter (snd N B))).comp assignment_trail_poly
  let data := (id' (encIn := C)).prod names
  exact (eval_names_poly.ite ((optionSome Ns).comp (snd C Ns)) (const none)).comp data

attribute [local irreducible] modelSearch decideRegion in
theorem candidate_poly : ComputableInPolyTime candidate C (encOption (encOption Ns)) := by
  let fail := beq Regional.decide_region_poly (const (encOut := O) (some false))
  let build := optionMapWithInput (f := fun (_ : Rows) names => some names) model_search_poly
    ((optionSome Ns).comp (snd C Ns))
  exact fail.ite (const (some none)) build

#print axioms assignment_trail_poly
#print axioms model_search_poly
#print axioms candidate_poly

end CanonicalResidual.ConditionalHornPairs.Regional.PairPorts.Feedback
