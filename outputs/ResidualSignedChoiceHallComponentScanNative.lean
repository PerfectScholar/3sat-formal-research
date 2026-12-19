import ResidualSignedChoiceHallComponentScan
import ResidualSignedChoiceHallGirthExample
import ResidualSignedChoiceHallCutsNative

namespace CanonicalResidual.SignedChoice.HallCuts.RowComponents

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.PinSummary.ExteriorScope.GuardImplicationTable (Rows encRows read read_poly)
open CanonicalResidual.SignedChoice.FixedRows (occurrenceRows mem_occurrenceRows)

set_option maxHeartbeats 1250000

private abbrev N := encNat
private abbrev B := encBool
private abbrev V := encList N
private abbrev E := encPair N N
private abbrev G := encList E
private abbrev A := encList V
private abbrev Q := encPair encUnary A
private abbrev GraphEnc := encPair V G
private abbrev R := encRows
private abbrev H := encPair Q R
private abbrev J := encPair H N

private theorem range_poly : ComputableInPolyTime (fun g : RowGraph => List.range g.1) Q V :=
  ((map unary_to_binary).comp (unary_range' (fst encUnary A))).of_enc_eq (fun _ => by simp)

theorem links_poly : ComputableInPolyTime links V G := by
  let I := encPair V N
  have follow := mapWithInput (f := fun (p : List Nat × Nat) w => (p.2,w))
    (fst V N) ((fst I N).snd'.prod (snd I N))
  exact flatMapWithInput (f := fun es v => es.map (fun w => (v,w))) id' follow

theorem graph_poly : ComputableInPolyTime graph Q GraphEnc := by
  let copy := id' (encIn := N)
  have loops := (map (copy.prod copy)).comp range_poly
  have both := flatMapWithInput (f := fun (_ : RowGraph) e => links e) (snd encUnary A)
    (links_poly.comp (snd Q V))
  exact range_poly.prod (listAppend' loops both)

theorem nodes_poly : ComputableInPolyTime (fun p : (RowGraph × Rows) × Nat => nodes p.1.1 p.1.2 p.2) J V := by
  let data := fst J N
  let point := snd J N
  have fromRoot := read_poly.comp (data.fst'.snd'.prod (data.snd'.prod (const (encOut := B) true)))
  have member := contains fromRoot (point.prod (const (encOut := B) true))
  exact filterWithInput (test := fun (p : (RowGraph × Rows) × Nat) w => (read p.1.2 (p.2,true)).contains (w,true))
    (range_poly.comp (fst H N).fst') member

theorem contained_poly : ComputableInPolyTime (fun p : List Nat × List Nat => contained p.1 p.2)
    (encPair V V) B :=
  allWithInput (test := fun (p : List Nat × List Nat) i => p.1.contains i) (snd V V)
    (contains (fst (encPair V V) N).fst' (snd (encPair V V) N))

theorem balanceCheck_poly : ComputableInPolyTime (fun p : (RowGraph × Rows) × Nat => balanceCheck p.1.1 p.1.2 p.2) J B := by
  let K := encPair A V
  let edge := snd K V
  have selected := filterWithInput (test := fun (p : List (List Nat) × List Nat) e => contained p.2 e)
    (fst A V) (contained_poly.comp ((fst K V).snd'.prod edge))
  have filtered := selected.comp ((fst H N).fst'.snd'.prod nodes_poly)
  exact unary_le' ((length_list V).comp filtered) ((length_list N).comp nodes_poly)

theorem checks_poly : ComputableInPolyTime checks Q B := by
  have all := allWithInput (test := fun (p : RowGraph × Rows) root => balanceCheck p.1 p.2 root)
    (range_poly.comp (fst Q R)) balanceCheck_poly
  exact all.comp ((id' (encIn := Q)).prod (CyclicSupport.reachRows_poly.comp graph_poly))

private abbrev C := encCNF
private abbrev L := BatchBinary.encLit
private abbrev T := BatchBinary.encRow
private abbrev U := encPair C T
private abbrev K := encPair C V

def readSign (pins : Pins) (v : Nat) : Bool :=
  ((pins.find? fun l => l.1 == v).map Prod.snd).getD false

def assignmentChecks (p : CNF Nat × Pins) : Bool := checks (onAssignment p.1 (readSign p.2))

theorem readSign_poly : ComputableInPolyTime (fun p : Pins × Nat => readSign p.1 p.2) (encPair T N) B := by
  let I := encPair T N
  have found := findWithInput (test := fun (p : Pins × Nat) l => l.1 == p.2)
    (fst T N) (beq (snd I L).fst' (fst I L).snd')
  have value := optionElimWithInput (body := fun (_ : Pins × Nat) (l : Literal Nat) => l.2)
    found (const false) (snd I L).snd'
  refine value.of_enc_eq ?_
  intro p
  cases h : p.1.find? (fun l => l.1 == p.2) <;> simp [readSign,h]

private theorem singleton_neighbors (f : CNF Nat) (l : Literal Nat) :
    neighborhood (allPositions f) [l] = occurrenceRows f (List.range f.length) l := by
  have same : (fun i => served [l] (f.getD i [])) = fun i => (f.getD i []).contains l := by
    funext i
    simp [served]
  unfold neighborhood allPositions occurrenceRows
  rw [same,List.dedup_eq_self.mpr ((List.nodup_range).filter _)]

theorem onAssignment_poly : ComputableInPolyTime (fun p : CNF Nat × Pins => onAssignment p.1 (readSign p.2)) U Q := by
  have count := (length_list T).comp (fst C T)
  have ranges : ComputableInPolyTime (fun p : CNF Nat × Pins => List.range p.1.length) U V :=
    ((map unary_to_binary).comp (unary_range' count)).of_enc_eq (fun _ => by simp)
  have chosen := (CNF.computableInPolyTime_distinctVars N).comp (fst C T)
  let data := fst U N
  let v := snd U N
  have shade := readSign_poly.comp (data.snd'.prod v)
  have one := cons' (v.prod shade) (const (encOut := T) [])
  have input : ComputableInPolyTime (fun p : CNF Nat × Pins => allPositions p.1) U K :=
    (fst C T).prod ranges
  have row : ComputableInPolyTime (fun p : (CNF Nat × Pins) × Nat =>
      occurrenceRows p.1.1 (List.range p.1.1.length) (p.2,readSign p.1.2 p.2)) (encPair U N) V := by
    refine (neighborhood_poly.comp ((input.comp data).prod one)).of_enc_eq ?_
    intro p
    rw [← singleton_neighbors]
    rfl
  exact count.prod (mapWithInput chosen row)

theorem assignmentChecks_poly : ComputableInPolyTime assignmentChecks U B := checks_poly.comp onAssignment_poly

theorem assignmentChecks_exact (p : CNF Nat × Pins)
    (twice : ∀ v ∈ p.1.distinctVars,∀ b,AutarkyProfile.occurrences p.1 (v,b) = 2) :
    assignmentChecks p = true ↔ Compatible (allPositions p.1) (readSign p.2) := checks_onAssignment twice

def retainedModel (v : Nat) : Bool :=
  (v == 1) || (v == 3) || (v == 4) || (v == 5) || (v == 6) || (v == 8)

theorem sharp_two_models : sharpTable.eval lostModel = true ∧ sharpTable.eval retainedModel = true := by
  decide +kernel

theorem sharp_component_rejects : checks (onAssignment sharpTable lostModel) = false := by
  apply Bool.eq_false_iff.mpr
  intro accepted
  have matched := (checks_onAssignment sharp_both_twice).mp accepted
  have candidates : fiveSigns.all (fun l => sharpTable.distinctVars.contains l.1) = true := by decide +kernel
  have validates := compatible_validates matched (fun l live => List.contains_iff_mem.mp
    (List.all_eq_true.mp candidates l live)) five_is_deficient
  have falseVal : (denial fiveSigns).eval lostModel = false := by decide +kernel
  rw [falseVal] at validates
  exact Bool.noConfusion validates

theorem sharp_component_accepts : checks (onAssignment sharpTable retainedModel) = true := by
  apply (checks_onAssignment sharp_both_twice).mpr
  let ownership : List Nat := [0,4,5,1,11,7,2,8,6]
  have unique : ownership.Nodup := by decide +kernel
  have size : ownership.length = 9 := rfl
  have scope : sharpTable.distinctVars.all (fun v => decide (v < 9)) = true := by decide +kernel
  have offered : (List.range 9).all (fun v =>
      (occurrenceRows sharpTable (List.range sharpTable.length) (v,retainedModel v)).contains
        (ownership.getD v 0)) = true := by decide +kernel
  let bound (v : Active sharpTable) := of_decide_eq_true (List.all_eq_true.mp scope v.val (List.mem_toFinset.mp v.property))
  refine ⟨fun v => ownership.getD v.val 0,?_,fun v => List.contains_iff_mem.mp
    (List.all_eq_true.mp offered v.val (List.mem_range.mpr (bound v)))⟩
  intro v w same
  have bv : v.val < ownership.length := size.symm ▸ bound v
  have bw : w.val < ownership.length := size.symm ▸ bound w
  apply Subtype.ext (unique.eq_of_getElem_eq bv bw _)
  simpa [List.getD_eq_getElem?_getD,bv,bw] using same

end CanonicalResidual.SignedChoice.HallCuts.RowComponents
