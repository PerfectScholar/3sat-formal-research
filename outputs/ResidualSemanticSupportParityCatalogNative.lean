import ResidualSemanticSupportParityCatalog
import ResidualSinglePairPivotNative
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeNatFrontends

namespace CanonicalResidual.SemanticSupport.ParityCatalog

open Cslib Cslib.Logic.PL Cslib.Complexity Cslib.BitString Turing.MultiTapeTM ComputableInPolyTime

private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev N := encList encNat
private abbrev W := encList encBool
private abbrev K := encPair N encBool
private abbrev NR := encPair N R
private abbrev Input := encPair encCNF K

set_option maxHeartbeats 1200000

private theorem names_poly : ComputableInPolyTime names R N :=
  (AutarkyProfile.dedup_poly encNat).comp (map (fst encNat encBool))

private theorem containsName_poly : ComputableInPolyTime
    (fun p : List Nat × Nat => p.1.contains p.2) (encPair N encNat) encBool := by
  let E := encPair N encNat
  have eq := beq (fst E encNat).snd' (snd E encNat)
  have test := anyWithInput (test := fun (p : List Nat × Nat) v => p.2 == v) (fst N encNat) eq
  exact test.of_enc_eq fun p => congrArg encBool List.contains_eq_any_beq

private theorem containsSign_poly (sign : Bool) : ComputableInPolyTime
    (fun p : (List Nat × Clause Nat) × Nat => p.1.2.contains (p.2,sign))
    (encPair NR encNat) encBool := by
  let right := snd NR encNat
  exact PureSweep.contains_poly.comp ((fst NR encNat).snd'.prod (right.prod (const sign)))

private theorem fitsScope_poly : ComputableInPolyTime
    (fun p : List Nat × Clause Nat => fitsScope p.1 p.2) NR encBool := by
  have inside : ComputableInPolyTime (fun p : List Nat × Clause Nat => p.2.all fun l => p.1.contains l.1)
      NR encBool :=
    allWithInput (snd N R) (containsName_poly.comp ((fst NR L).fst'.prod (snd NR L).fst'))
  have signs : ComputableInPolyTime
      (fun p : List Nat × Clause Nat => p.1.all fun v => p.2.contains (v,false) ^^ p.2.contains (v,true))
      NR encBool :=
    allWithInput (fst N R) (bool_xor.comp ((containsSign_poly false).prod (containsSign_poly true)))
  exact bool_and' inside signs

private theorem fingerprint_poly : ComputableInPolyTime
    (fun p : List Nat × Clause Nat => fingerprint p.1 p.2) NR W :=
  mapWithInput (fst N R) (containsSign_poly false)

private theorem parity_poly : ComputableInPolyTime wordParity W encBool := by
  unfold wordParity
  simp only [List.foldr_eq_foldl]
  apply foldl_of_bounded_growth (encA := encBool) (encL := W) (encB := encBool)
    (id' (encIn := W)) (const false)
    (show ComputableInPolyTime (fun p : Bool × Bool => p.1 ^^ p.2)
      (encPair encBool encBool) encBool from by fun_prop) (growth := 0)
  intro state word
  cases state <;> cases word <;> decide

private theorem forbidden_poly : ComputableInPolyTime
    (fun p : CNF Nat × Key => forbidden p.1 p.2.1 p.2.2) Input (encList W) := by
  let key := snd encCNF K
  have read : ComputableInPolyTime (fun p : (CNF Nat × Key) × Clause Nat => (p.1.2.1,p.2))
      (encPair Input R) NR := (fst Input R).snd'.fst'.prod (snd Input R)
  have rows : ComputableInPolyTime (fun p : CNF Nat × Key => p.1.filter (fitsScope p.2.1))
      Input encCNF := filterWithInput (fst encCNF K) (fitsScope_poly.comp read)
  have words : ComputableInPolyTime
      (fun p : CNF Nat × Key => (p.1.filter (fitsScope p.2.1)).map (fingerprint p.2.1))
      Input (encList W) := mapWithInput rows (fingerprint_poly.comp read)
  have keep : ComputableInPolyTime (fun p : (CNF Nat × Key) × List Bool => wordParity p.2 == p.1.2.2)
      (encPair Input W) encBool := beq (parity_poly.comp (snd Input W)) (key.snd'.comp (fst Input W))
  exact (AutarkyProfile.dedup_poly W).comp (filterWithInput words keep)

theorem quota_poly : ComputableInPolyTime quota encUnary encNat :=
  bitsToNat.comp (bitsAppend (bitsReplicate false) (const (encOut := encBits) [true]))

theorem complete_poly : ComputableInPolyTime
    (fun p : CNF Nat × Key => complete p.1 p.2.1 p.2.2) Input encBool := by
  let names := (snd encCNF K).fst'
  have powArg := unary_sub' ((length_list encNat).comp names) (const 1)
  have count := (length_list W).comp forbidden_poly
  have full := beq (unary_to_binary.comp count) (quota_poly.comp powArg)
  exact bool_and' (bool_not.comp ((listIsEmpty' encNat).comp names)) full

private theorem candidates_poly : ComputableInPolyTime candidates encCNF (encList K) :=
  (AutarkyProfile.dedup_poly K).comp
    (listAppend' (map (names_poly.prod (const false))) (map (names_poly.prod (const true))))

private theorem selected_poly : ComputableInPolyTime selected encCNF (encList K) :=
  filterWithInput candidates_poly complete_poly

theorem extract_poly : ComputableInPolyTime extract encCNF XORSAT.encoding := by
  have algo : ComputableInPolyTime equation K (encAffineEquation encNat) := by
    unfold equation
    fun_prop
  exact (map algo).comp selected_poly

private theorem excludes_poly : ComputableInPolyTime (fun p : Clause Nat × Key => excludes p.2 p.1)
    (encPair R K) encBool := by
  let key := snd R K
  let read := key.fst'.prod (fst R K)
  exact bool_and' (fitsScope_poly.comp read) (beq (parity_poly.comp (fingerprint_poly.comp read)) key.snd')

theorem residue_poly : ComputableInPolyTime residue encCNF encCNF := by
  let selectedWithRow := selected_poly.comp (fst encCNF R)
  let row := (fst (encPair encCNF R) K).snd'
  let key := snd (encPair encCNF R) K
  exact filterWithInput id' (bool_not.comp (anyWithInput selectedWithRow
    (excludes_poly.comp (row.prod key))))

theorem attempt_poly : ComputableInPolyTime attempt encCNF (encOption encBool) :=
  (anyWithInput id' ((listIsEmpty' L).comp (snd encCNF R))).ite (const (some false))
    ((bool_not.comp (XORSAT.computableInPolyTime_solve.comp extract_poly)).ite
      (const (some false)) (((listIsEmpty' R).comp residue_poly).ite (const (some true)) (const none)))

def attemptSplit (f : CNF Nat) : Option Bool := attempt (SinglePairPivot.prepare f)

theorem attemptSplit_sound {f : CNF Nat} {b : Bool} (answer : attemptSplit f = some b) :
    b = true ↔ f.Satisfiable :=
  (attempt_sound answer).trans (SinglePairPivot.prepare_sat f)

theorem attemptSplit_poly : ComputableInPolyTime attemptSplit encCNF (encOption encBool) :=
  attempt_poly.comp SinglePairPivot.prepare_poly

end CanonicalResidual.SemanticSupport.ParityCatalog
