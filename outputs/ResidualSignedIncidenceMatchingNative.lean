import ResidualSignedIncidenceMatching

namespace CanonicalResidual.TwoTerminal.SignedIncidence

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open BooleanWitnessAlgebra.Conditional.Syndrome.MatchedFibre (matched matched_poly)

set_option maxHeartbeats 850000

private abbrev N := encNat
private abbrev B := encBool
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev K := encList N
private abbrev C := encCNF
private abbrev A := encPair C K

private theorem occurrences_poly :
    ComputableInPolyTime (fun p : CNF Nat × Literal Nat => AutarkyProfile.occurrences p.1 p.2)
      (encPair C L) encUnary := by
  let input := encPair C L
  have read := (snd input R).prod (fst input R).snd'
  have rows := filterWithInput (test := fun (p : CNF Nat × Literal Nat) r => r.contains p.2)
    (fst C L) (PureSweep.contains_poly.comp read)
  exact (length_list R).comp rows

private theorem eligible_poly : ComputableInPolyTime (fun p : CNF Nat × Nat => eligible p.1 p.2) (encPair C N) B := by
  have count (b : Bool) := occurrences_poly.comp ((fst C N).prod ((snd C N).prod (const b)))
  exact bool_and' (beq (count false) (const 1)) (beq (count true) (const 1))

theorem inside_poly : ComputableInPolyTime inside C K :=
  filterWithInput (CNF.computableInPolyTime_distinctVars encNat) eligible_poly

private theorem restricted_poly : ComputableInPolyTime (fun p : Names × Row => restricted p.1 p.2)
    (encPair K R) R := by
  let ctx := encPair K R
  exact filterWithInput (test := fun (p : Names × Row) l => p.1.contains l.1) (snd K R)
    (contains (fst ctx L).fst' (snd ctx L).fst')

theorem board_poly : ComputableInPolyTime (fun p : CNF Nat × Names => board p.1 p.2) A C := by
  let ctx := fst A R
  have part := restricted_poly.comp (ctx.snd'.prod (snd A R))
  exact mapWithInput (f := fun (p : CNF Nat × Names) r => restricted p.2 r)
    ((AutarkyProfile.dedup_poly R).comp (fst C K)) part

private theorem pending_poly : ComputableInPolyTime
    (fun p : (CNF Nat × Names) × Names => pending p.1.1 p.1.2 p.2.contains)
    (encPair A K) C := by
  let Q := encPair A K
  let frame := fst (encPair Q R) L
  let lit := snd (encPair Q R) L
  have external := bool_not.comp (contains frame.fst'.fst'.snd' lit.fst')
  have pays := beq (contains frame.fst'.snd' lit.fst') lit.snd'
  have settled := anyWithInput (test := fun (p : ((CNF Nat × Names) × Names) × Row) (l : Literal Nat) =>
    !p.1.1.2.contains l.1 && (p.1.2.contains l.1 == l.2))
    (snd Q R) (bool_and' external pays)
  have localBody := localRows_poly.comp (fst A K)
  exact filterWithInput (test := fun (p : (CNF Nat × Names) × Names) r => leavesUnsatisfied p.1.2 p.2.contains r)
    localBody (bool_not.comp settled)

attribute [local irreducible] matched board pending inside checkOn removed in
theorem exteriorCheck_poly : ComputableInPolyTime
    (fun p : CNF Nat × Names => exteriorCheck p.1 p.2) A B := by
  have setup := (fst C K).prod (inside_poly.comp (fst C K))
  let payload := fst A K
  have data := pending_poly.prod payload.snd'
  exact ((matched_poly.comp (board_poly.comp data)).comp (setup.prod (snd C K))).of_enc_eq
    (fun p => by unfold exteriorCheck; rfl)

attribute [local irreducible] matched board in
theorem checkOn_poly : ComputableInPolyTime (fun p : CNF Nat × Names => checkOn p.1 p.2) A B :=
  (matched_poly.comp (board_poly.comp (localRows_poly.prod (snd C K)))).of_enc_eq
    (fun p => by unfold checkOn; rfl)

attribute [local irreducible] inside checkOn in
theorem check_poly : ComputableInPolyTime check C B :=
  (checkOn_poly.comp ((id' (encIn := C)).prod inside_poly)).of_enc_eq (fun p => by unfold check; rfl)

attribute [local irreducible] inside checkOn in
theorem removed_poly : ComputableInPolyTime removed C K :=
  ((checkOn_poly.ite (snd C K) (const [])).comp ((id' (encIn := C)).prod inside_poly)).of_enc_eq
    (fun p => by unfold removed; rfl)

attribute [local irreducible] removed in
theorem run_poly : ComputableInPolyTime run C C :=
  (outsideRows_poly.comp ((id' (encIn := C)).prod removed_poly)).of_enc_eq (fun p => by unfold run; rfl)

end CanonicalResidual.TwoTerminal.SignedIncidence
