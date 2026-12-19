import ResidualLinearPacketCycleBatchMatching
import ResidualLinearPacketCycleLearningNative

namespace CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.Batch

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.PhaseJoin.AffineRows (Eqn Equations encEqn)
open BooleanWitnessAlgebra.Conditional.Syndrome.MatchedFibre (matched matched_poly)

set_option maxHeartbeats 2900000
attribute [local irreducible] ComputableInPolyTime

def flatKeys (rows : Equations) : List Nat := rows.flatMap AffineEquation.vars

def check (ps : Picks) (es : List Edge) (rows : Equations) : Option Bool :=
  if decide es.Nodup && decide (flatKeys rows).Nodup then some (matched (batchBody ps rows)) else none

def checkGraph (ps : Picks) (es : List Edge) : Option Bool := check ps es (Fundamental.build es)

def attempt (ms : Menus) : Option Bool := checkGraph (catalogue ms) (allEdges ms)

theorem attempt_exact {ms : Menus} {v : Bool} (found : attempt ms = some v) :
    (allEdges ms).Nodup ∧ (v = true ↔ ∃ bs a,Fits (select ms bs) a) := by
  change check (catalogue ms) (allEdges ms) (fullBoard ms) = some v at found
  unfold check at found
  split at found
  · next ready =>
    obtain ⟨nd,keys⟩ := Bool.and_eq_true_iff.mp ready
    have scopes : (flatKeys (fullBoard ms)).Nodup := of_decide_eq_true keys
    have separate : Separate ms := (List.nodup_flatMap.mp scopes).2
    have result : matched (conflictBody ms) = v := Option.some.inj found
    refine ⟨of_decide_eq_true nd,?_⟩
    rw [← result]
    exact matching_exact (of_decide_eq_true nd) separate
  · cases found

theorem attempt_domain (ms : Menus) :
    (attempt ms).isSome = true ↔ (allEdges ms).Nodup ∧ Separate ms := by
  change (check (catalogue ms) (allEdges ms) (fullBoard ms)).isSome = true ↔ _
  unfold check
  split
  · next pass =>
    obtain ⟨nd,flat⟩ := Bool.and_eq_true_iff.mp pass
    exact ⟨fun _ => ⟨of_decide_eq_true nd,(List.nodup_flatMap.mp (of_decide_eq_true flat : (flatKeys (fullBoard ms)).Nodup)).2⟩,
      fun _ => rfl⟩
  · next fail =>
    constructor
    · intro impossible
      cases impossible
    · rintro ⟨nd,sep⟩
      have flat : (flatKeys (fullBoard ms)).Nodup :=
        List.nodup_flatMap.mpr ⟨fun _ hr => board_row_nodup ms nd hr,sep⟩
      exact (fail (Bool.and_eq_true_iff.mpr ⟨decide_eq_true nd,decide_eq_true flat⟩)).elim

private abbrev N := encNat
private abbrev U := encUnary
private abbrev NS := encList N
private abbrev B := encBool
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev E := encPair N N
private abbrev ES := encList E
private abbrev S := encPair E B
private abbrev M := encPair S S
private abbrev MS := encList M
private abbrev I := encPair M U
private abbrev K := encPair L S
private abbrev KS := encList K
private abbrev G := XORSAT.encoding
private abbrev O := encOption B

theorem catalogue_poly : ComputableInPolyTime catalogue MS KS := by
  let m := fst M U
  have number := unary_to_binary.comp (snd M U)
  have build (b : Bool) : ComputableInPolyTime (fun w : Menu × Nat => rowPick (fun _ => b) w) I K := by
    cases b
    · exact (number.prod (const false)).prod m.fst'
    · exact (number.prod (const true)).prod m.snd'
  have row := cons' (build false) (cons' (build true) (const []))
  exact flatMapWithInput (f := fun (_ : Menus) w => [rowPick (fun _ => false) w,rowPick (fun _ => true) w])
    (zipIdx M) (row.comp (snd MS I))

theorem allEdges_poly : ComputableInPolyTime allEdges MS ES := by
  have row := cons' (fst S S).fst' (cons' (snd S S).fst' (const []))
  exact flatMapWithInput (encIn := MS) (encA := M) (encB := E)
    (f := fun (_ : Menus) m => [m.1.1,m.2.1]) id' (row.comp (snd MS M))

private theorem keyOf_poly : ComputableInPolyTime keyOf K N := by
  let q := (snd L S).fst'
  exact binary_add' (binary_mul' (const 2) (binary_pair' q.fst' q.snd')) (const 1)

private theorem trueKeys_poly : ComputableInPolyTime trueKeys KS NS :=
  (map keyOf_poly).comp
    (filterWithInput (test := fun (_ : Picks) p => p.2.2) id' (snd KS K).snd'.snd')

private theorem fails_poly : ComputableInPolyTime (fun p : List Nat × Eqn => fails p.1 p.2) (encPair NS encEqn) B := by
  let Q := encPair NS encEqn
  let r := snd NS encEqn
  have scope := encAffineEquation_vars_polyTime N r
  let keys := (fst Q N).fst'
  have bits := mapWithInput (f := fun (p : List Nat × Eqn) v => p.1.contains v)
    scope (contains keys (snd Q N))
  have sum := CanonicalResidual.ColourApexFold.SignedPairs.sum_bool_poly.comp bits
  exact bool_not.comp (beq sum (encAffineEquation_rhs_polyTime N r))

private theorem options_poly : ComputableInPolyTime (fun p : Picks × Eqn => options p.1 p.2) (encPair KS encEqn) R := by
  let Q := encPair KS encEqn
  let a := fst Q K
  let pick := snd Q K
  have scope := encAffineEquation_vars_polyTime N a.snd'
  have inside := filterWithInput (test := fun (p : Picks × Eqn) x => p.2.vars.contains (keyOf x))
    (fst KS encEqn) (contains scope (keyOf_poly.comp pick))
  exact (map ((fst L S).fst'.prod (const true))).comp inside

private theorem batchBody_poly :
    ComputableInPolyTime (fun p : Picks × Equations => batchBody p.1 p.2) (encPair KS G) C := by
  let D := encPair NS G
  have test := fails_poly.comp ((fst D encEqn).fst'.prod (snd D encEqn))
  have bad := filterWithInput (test := fun (p : List Nat × Equations) r => fails p.1 r)
    (snd NS G) test
  let Q := encPair KS G
  have input := ((trueKeys_poly.comp (fst KS G)).prod (snd KS G))
  exact mapWithInput (f := fun (p : Picks × Equations) r => options p.1 r)
    (bad.comp input) (options_poly.comp ((fst Q encEqn).fst'.prod (snd Q encEqn)))

private theorem flatKeys_poly : ComputableInPolyTime flatKeys G NS :=
  flatMapWithInput (encIn := G) (encA := encEqn) (encB := N) (f := fun (_ : Equations) r => r.vars) id'
    (encAffineEquation_vars_polyTime N (snd G encEqn))

theorem nodup_poly {A : Type} [DecidableEq A] (enc : A ↪ List Bool) :
    ComputableInPolyTime (fun xs : List A => decide xs.Nodup) (encList enc) B := by
  let len := length_list enc
  apply (beq (len.comp (CanonicalResidual.AutarkyProfile.dedup_poly enc)) len).of_enc_eq
  intro xs
  apply congrArg B
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq,beq_iff_eq]
  exact ⟨fun h => congrArg List.length (List.dedup_eq_self.mpr h),
    fun eq => ((List.dedup_sublist xs).eq_of_length eq) ▸ List.nodup_dedup xs⟩

private theorem check_poly :
    ComputableInPolyTime (fun p : (Picks × List Edge) × Equations => check p.1.1 p.1.2 p.2)
      (encPair (encPair KS ES) G) O := by
  let Q := encPair KS ES
  let header := fst Q G
  let rows := snd Q G
  have edgeCheck := (nodup_poly E).comp header.snd'
  have rowCheck := (nodup_poly N).comp (flatKeys_poly.comp rows)
  have body := batchBody_poly.comp (header.fst'.prod rows)
  exact (bool_and' edgeCheck rowCheck).ite
    ((optionSome B).comp (matched_poly.comp body)) (const none)

theorem attempt_poly : ComputableInPolyTime attempt MS O := by
  have inputs := catalogue_poly.prod allEdges_poly
  have board := Fundamental.build_poly.comp allEdges_poly
  exact check_poly.comp (inputs.prod board)

def attemptThreeSAT (f : CNF Nat) : Option Bool := attempt (menusFor f)

attribute [local irreducible] attempt menusFor

theorem attemptThreeSAT_poly : ComputableInPolyTime attemptThreeSAT encCNF O := by
  unfold attemptThreeSAT
  exact attempt_poly.comp menusFor_poly

theorem attemptThreeSAT_exact {f : CNF Nat} {v : Bool} (found : attemptThreeSAT f = some v) :
    v = true ↔ f ∈ ThreeSAT := by
  unfold attemptThreeSAT at found
  obtain ⟨nd,exactAnswer⟩ := attempt_exact found
  have someSelection : (∃ bs a,Fits (select (menusFor f) bs) a) ↔ ∃ bs,learnThreeSAT f bs = none :=
    exists_congr fun bs => (learn_none nd bs).symm
  exact exactAnswer.trans (someSelection.trans (learnThreeSAT_exact f))

end CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.Batch
