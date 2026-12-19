import ResidualPhaseMixedWidth
import ResidualUnatePhaseWidthNative

namespace CanonicalResidual.ProjectionWidth

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Unate (Phases)

private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev V := encList encNat
private abbrev F := Unate.encPhases

namespace Implicate

private theorem unaryRows_poly : ComputableInPolyTime unaryRows encCNF encCNF :=
  filter (beq (length_list L) (const 1))

private theorem nodup_poly : ComputableInPolyTime (fun r : Clause Nat => decide r.Nodup) R encBool := by
  have len := length_list L
  apply (beq (len.comp (AutarkyProfile.dedup_poly L)) len).of_enc_eq
  intro r
  apply congrArg encBool
  apply Bool.eq_iff_iff.mpr
  simp only [Function.comp_apply, beq_iff_eq, decide_eq_true_eq]
  constructor
  · intro unique
    rw [List.dedup_eq_self.mpr unique]
  · intro same
    have eq := (List.dedup_sublist r).eq_of_length same
    rw [← eq]
    exact List.nodup_dedup _

private theorem binaryRow_poly :
    ComputableInPolyTime (fun q : CNF Nat × Clause Nat => binaryRow q.1 q.2) (encPair encCNF R) encBool := by
  let arg := encPair encCNF R
  let row := snd encCNF R
  let fixed := (fst arg L).fst'
  let seen := snd arg L
  have subsumed := anyWithInput (test := fun (p : CNF Nat × Clause Nat) l => p.1.contains [l])
    row (contains fixed (cons' seen (const ([] : Clause Nat))))
  have two := (beq (length_list L) (const 2)).comp row
  exact bool_and' (bool_and' (bool_and' two (nodup_poly.comp row))
    (Unate.consistent_poly.comp row)) (bool_not.comp subsumed)

theorem reduceTable_poly : ComputableInPolyTime reduceTable encCNF encCNF := by
  have useful := filterWithInput (test := fun (f : CNF Nat) r => binaryRow (unaryRows f) r)
    id' (binaryRow_poly.comp ((unaryRows_poly.comp (fst encCNF R)).prod (snd encCNF R)))
  have seen := contains (id' (encIn := encCNF)) (const ([] : Clause Nat))
  exact (seen.ite (const ([[]] : CNF Nat)) (listAppend' unaryRows_poly useful)).of_enc_eq (fun _ => rfl)

private theorem alphabet_poly : ComputableInPolyTime alphabet F R := by
  have left := (CNF.computableInPolyTime_distinctVars encNat).comp (fst encCNF encCNF)
  have right := (CNF.computableInPolyTime_distinctVars encNat).comp (snd encCNF encCNF)
  have names := (AutarkyProfile.dedup_poly encNat).comp (listAppend' left right)
  let v := snd V encNat
  have signs : ComputableInPolyTime (fun ns : List Nat => ConsequenceClosure.signedNames ns) V R :=
    flatMapWithInput (f := fun (_ : List Nat) (n : Nat) => [(n,false),(n,true)]) id'
      (cons' (v.prod (const false)) (cons' (v.prod (const true)) (const [])))
  exact (signs.comp names).of_enc_eq (fun _ => rfl)

theorem pair_poly : ComputableInPolyTime pair F F := by
  have build := reduceTable_poly.comp PhaseSubclause.table_poly
  exact (build.comp (alphabet_poly.prod (fst encCNF encCNF))).prod
    (build.comp (alphabet_poly.prod (snd encCNF encCNF)))

end Implicate

namespace Mixed

open TernaryTable (Sample)

private abbrev Q := encPair F R
private abbrev Z := encPair Q V

private theorem flip_poly : ComputableInPolyTime Unate.flip L L :=
  (fst encNat encBool).prod (bool_not.comp (snd encNat encBool))

private theorem flatten_side (b : Bool) :
    ComputableInPolyTime (fun p : Phases => (if b then p.2 else p.1).flatten) F R := by
  cases b
  · exact (flatten L).comp (fst encCNF encCNF)
  · exact (flatten L).comp (snd encCNF encCNF)

theorem shared_poly : ComputableInPolyTime shared F R :=
  (AutarkyProfile.dedup_poly L).comp
    (filterWithInput (test := fun (p : Phases) l => p.2.flatten.contains l) (flatten_side false)
      (contains ((flatten_side true).comp (fst F L)) (snd F L)))

theorem impure_poly : ComputableInPolyTime impure F V := by
  have both := listAppend' (flatten_side false) (flatten_side true)
  have filtered := filterWithInput
    (test := fun (p : Phases) l => (p.1.flatten ++ p.2.flatten).contains (Unate.flip l)) shared_poly
      (contains (both.comp (fst F L)) (flip_poly.comp (snd F L)))
  exact (AutarkyProfile.dedup_poly encNat).comp ((map (fst encNat encBool)).comp filtered)

private theorem favored_poly : ComputableInPolyTime favored Q R := by
  let ctx := fst Q L
  let l := snd Q L
  have weak := contains (impure_poly.comp ctx.fst') l.fst'
  have fixed := contains ctx.snd' l
  exact filterWithInput (test := fun (q : Query) l => !(impure q.1).contains l.1 && !q.2.contains l)
    (shared_poly.comp (fst F R)) (bool_and' (bool_not.comp weak) (bool_not.comp fixed))

private theorem fixed_poly : ComputableInPolyTime (fun q : Phases × Sample => fixed q.1 q.2) (encPair F V) R := by
  let arg := encPair F V
  let v := snd arg encNat
  exact mapWithInput
    (f := fun (q : Phases × Sample) (v : Nat) => (v,TernaryTable.assignment q.2 v))
    (impure_poly.comp (fst F V)) (v.prod (contains (fst arg encNat).snd' v))

private theorem units_poly : ComputableInPolyTime Unate.units encCNF R :=
  (flatten L).comp (filter (beq (length_list L) (const 1)))

private theorem base_poly : ComputableInPolyTime (fun q : Query × Sample => base q.1 q.2) Z R := by
  let core := fst Q V
  let p := core.fst'
  have pin := (map flip_poly).comp core.snd'
  have a := units_poly.comp p.fst'
  have b := units_poly.comp p.snd'
  have bound := fixed_poly.comp (p.prod (snd Q V))
  have defaults := favored_poly.comp core
  exact (listAppend' (listAppend' (listAppend' (listAppend' pin a) b) bound) defaults).of_enc_eq (fun _ => rfl)

private theorem incident_poly :
    ComputableInPolyTime (fun q : CNF Nat × Literal Nat => Unate.incident q.1 q.2) (encPair encCNF L) R := by
  let arg := encPair encCNF L
  let part := encPair arg R
  have retains := filterWithInput (test := fun (a : CNF Nat × Literal Nat) r => r.contains a.2)
    (fst encCNF L) (contains (snd arg R) (fst arg R).snd')
  have remove : ComputableInPolyTime
      (fun q : (CNF Nat × Literal Nat) × Clause Nat => q.2.filter (· != q.1.2)) part R :=
    filterWithInput (snd arg R) (bool_not.comp (beq (snd part L) (fst part L).fst'.snd'))
  exact (flatten L).comp (mapWithInput retains remove)

private theorem block_poly : ComputableInPolyTime (fun q : Phases × Literal Nat => block q.1 q.2)
    (encPair F L) Allocation.encGroup := by
  let f := fst F L
  let l := snd F L
  have bit := l.snd'.ite (const 1 (encOut := encNat)) (const 0)
  have key := binary_add' (binary_mul' (const 2) l.fst') bit
  have a := incident_poly.comp (f.fst'.prod l)
  have b := incident_poly.comp (f.snd'.prod l)
  apply (key.prod (a.prod b)).of_enc_eq
  intro q
  cases h : q.2.2 <;> simp [block, index, Function.comp_apply, h]

private def groupsFor (q : Phases × Clause Nat) : List Allocation.Group :=
  ((shared q.1).filter (fun l => q.2.contains (Unate.flip l))).map (block q.1)

set_option maxHeartbeats 650000 in
private theorem groupsFor_poly : ComputableInPolyTime groupsFor Q (encList Allocation.encGroup) := by
  let enc := Q
  let row := fst enc L
  let l := snd enc L
  have active : ComputableInPolyTime
      (fun q : Phases × Clause Nat => (shared q.1).filter (fun l => q.2.contains (Unate.flip l))) enc R :=
    filterWithInput (test := fun (q : Phases × Clause Nat) l => q.2.contains (Unate.flip l))
      (shared_poly.comp (fst F R)) (contains row.snd' (flip_poly.comp l))
  have lifted := mapWith (encIn := Q) (encP := F) (encA := L) (encB := Allocation.encGroup)
    block_poly (fst F R) active
  exact lifted.of_enc_eq (fun _ => rfl)

theorem plan_poly : ComputableInPolyTime (fun q : Query × Sample => plan q.1 q.2) Z Allocation.encPlan := by
  have prep : ComputableInPolyTime (fun q : Query × Sample => (q.1.1, base q.1 q.2)) Z Q :=
    (fst Q V).fst'.prod base_poly
  exact ((snd F R).prod groupsFor_poly).comp prep

private abbrev T := encList V
private abbrev B := encPair F T
private abbrev Y := encPair B (encPair R R)

private theorem tryPair_poly :
    ComputableInPolyTime (fun q : (Phases × List Sample) × (Clause Nat × Clause Nat) =>
      tryPair q.1.1 q.1.2 q.2.1 q.2.2) Y encBool := by
  let c := fst Y V
  let cases := (fst B (encPair R R)).snd'
  let pins := listAppend' c.snd'.fst' c.snd'.snd'
  have query := (c.fst'.fst'.prod pins).prod (snd Y V)
  have solver := Allocation.check_poly.comp (plan_poly.comp query)
  exact anyWithInput (test := fun (q : (Phases × List Sample) × (Clause Nat × Clause Nat)) s =>
    Allocation.check (plan (q.1.1, q.2.1 ++ q.2.2) s)) cases solver

set_option maxHeartbeats 700000 in
theorem hasHole_poly (k : Nat) : ComputableInPolyTime (hasHole k) F encBool := by
  let er := encPair B R
  let context := fst er R
  let right := snd er R
  have size := beq (length_list L) (const (2 : Nat))
  have search : ComputableInPolyTime (fun q : (Phases × List Sample) × Clause Nat =>
      q.1.1.2.any (fun s => (s.length == 2) && tryPair q.1.1 q.1.2 q.2 s)) er encBool :=
    anyWithInput (fst B R).fst'.snd'
      (bool_and' (size.comp right) (tryPair_poly.comp (context.fst'.prod (context.snd'.prod right))))
  have both := anyWithInput (test := fun (q : Phases × List Sample) r =>
    (r.length == 2) && q.1.2.any (fun s => (s.length == 2) && tryPair q.1 q.2 r s))
    (fst F T).fst' (bool_and' (size.comp (snd B R)) search)
  have left := bool_not.comp (contains (fst encCNF encCNF) (const ([] : Clause Nat)))
  have right := bool_not.comp (contains (snd encCNF encCNF) (const ([] : Clause Nat)))
  have tests := (TernaryTable.samples_poly k).comp impure_poly
  exact bool_and' (bool_and' left right) (both.comp (id'.prod tests))

private theorem binary_poly : ComputableInPolyTime binary F encBool := by
  let small := computableInPolyTime_all_length_le 2
  exact bool_and' (small.comp (fst encCNF encCNF)) (small.comp (snd encCNF encCNF))

private theorem cap_poly (k : Nat) : ComputableInPolyTime (fun p => decide ((impure p).length ≤ k)) F encBool :=
  unary_le' ((length_list encNat).comp impure_poly) (const k)

theorem recognize_poly (k : Nat) : ComputableInPolyTime (recognize k) F (encOption encBool) := by
  have body : ComputableInPolyTime (recognizeBasis k) F (encOption encBool) :=
    ((cap_poly k).ite ((optionSome encBool).comp (bool_not.comp (hasHole_poly k))) (const none)).of_enc_eq
      (fun p => by simp [recognizeBasis])
  exact binary_poly.ite (body.comp Implicate.pair_poly) (const none)

theorem summarize_poly (k : Nat) : ComputableInPolyTime (summarize k) F (encOption encCNF) := by
  have body := (bool_and' (cap_poly k) (bool_not.comp (hasHole_poly k))).ite
    ((optionSome encCNF).comp Unate.emit_poly) (const none)
  exact binary_poly.ite (body.comp Implicate.pair_poly) (const none)

end Mixed
end CanonicalResidual.ProjectionWidth

#print axioms CanonicalResidual.ProjectionWidth.Implicate.pair_poly
#print axioms CanonicalResidual.ProjectionWidth.Mixed.recognize_poly
#print axioms CanonicalResidual.ProjectionWidth.Mixed.summarize_poly
