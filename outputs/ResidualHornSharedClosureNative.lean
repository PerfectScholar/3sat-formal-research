import ResidualHornSharedClosure
import ResidualHornMinimumSamplesNative

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedClosure

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineRows (encEqn encSystem)

set_option maxHeartbeats 2000000
set_option maxRecDepth 18000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev K := encList N
private abbrev G := encSystem
private abbrev C := encCNF
private abbrev Q := encPair G C
abbrev encBlocks := encList Q
private abbrev V := encBlocks
private abbrev L := encPair N B
private abbrev R := encList L
private abbrev J := encPair V K
private abbrev O := encOption B

private theorem names_poly : ComputableInPolyTime names Q K :=
  listAppend' (AffineRows.labels_poly.comp (fst G C))
    ((CNF.computableInPolyTime_distinctVars N).comp (snd G C))

private theorem repeated_poly :
    ComputableInPolyTime (fun p : Blocks × Nat => repeated p.1 p.2) (encPair V N) B := by
  let query := encPair V N
  let left := encPair query Q
  let context := fst left Q
  let a := context.snd'
  let b := snd left Q
  let different := bool_not.comp (beq a b)
  let rightHas := contains (names_poly.comp b) context.fst'.snd'
  let hasOther := anyWithInput (test := fun (p : (Blocks × Nat) × Mixed) b =>
    p.2 != b && (names b).contains p.1.2) (fst query Q).fst'
      (bool_and' different rightHas)
  let leftHas := contains (names_poly.comp (snd query Q)) (fst query Q).snd'
  exact anyWithInput (test := fun (p : Blocks × Nat) a => (names a).contains p.2 &&
    p.1.any (fun b => a != b && (names b).contains p.2)) (fst V N)
      (bool_and' leftHas hasOther)

theorem shared_poly : ComputableInPolyTime shared V K := by
  let allNames := flatMapWithInput (f := fun (_ : Blocks) b => names b)
    (id' (encIn := V)) (names_poly.comp (snd V Q))
  exact filterWithInput (test := repeated) ((AutarkyProfile.dedup_poly N).comp allNames)
    repeated_poly

private theorem queried_poly :
    ComputableInPolyTime (fun p : Mixed × Clause Nat => queried p.1 p.2) (encPair Q R) Q := by
  let b := fst Q R
  let unit := cons' (id' (encIn := L)) (const (encOut := R) [])
  exact b.fst'.prod (listAppend' b.snd' ((map unit).comp (snd Q R)))

theorem ask_poly (cap : Nat) :
    ComputableInPolyTime (fun p : Mixed × Clause Nat => ask cap p.1 p.2) (encPair Q R) B :=
  (HornMinimumSamples.search_poly cap).comp queried_poly

theorem eligible_poly (cap : Nat) : ComputableInPolyTime (eligible cap) Q B := by
  have horn : ComputableInPolyTime Cofactor.HornBlock.hornCheck C B := by
    unfold Cofactor.HornBlock.hornCheck
    fun_prop
  exact bool_and' (unary_le' ((length_list encEqn).comp (fst G C)) (const (encOut := encUnary) cap))
    (horn.comp (snd G C))

private theorem demanded_poly :
    ComputableInPolyTime (fun p : Names × Names => demanded p.1 p.2) (encPair K K) K := by
  let env := encPair K K
  exact filterWithInput (test := fun (p : Names × Names) v => !p.2.contains v) (fst K K)
    (bool_not.comp (contains (fst env N).snd' (snd env N)))

private theorem positive_poly :
    ComputableInPolyTime (fun p : Names × Names => positive p.1 p.2) (encPair K K) R :=
  (map ((id' (encIn := N)).prod (const (encOut := B) true))).comp demanded_poly

private theorem whole_poly :
    ComputableInPolyTime (fun p : Names × Names => whole p.1 p.2) (encPair K K) R := by
  let env := encPair K K
  let v := snd env N
  exact mapWithInput (f := fun (p : Names × Names) v => (v,!p.2.contains v)) (fst K K)
    (v.prod (bool_not.comp (contains (fst env N).snd' v)))

theorem each_poly (cap : Nat) :
    ComputableInPolyTime (fun p : Blocks × Clause Nat => p.1.all fun b => ask cap b p.2)
      (encPair V R) B := by
  let env := encPair V R
  exact allWithInput (test := fun (p : Blocks × Clause Nat) b => ask cap b p.2) (fst V R)
    ((ask_poly cap).comp ((snd env Q).prod (fst env Q).snd'))

private theorem advance_poly (cap : Nat) :
    ComputableInPolyTime (fun p : Job × Names => advance cap p.1 p.2) (encPair J K) K := by
  let state := encPair J K
  let env := fst state N
  let v := snd state N
  let declaration := v.prod (const (encOut := B) false)
  let forced := positive_poly.comp (env.fst'.snd'.prod env.snd')
  have keep : ComputableInPolyTime (fun (p : (Job × Names) × Nat) =>
      p.1.1.1.all fun b => ask cap b ((p.2,false)::positive p.1.1.2 p.1.2)) (encPair state N) B :=
    (each_poly cap).comp (env.fst'.fst'.prod (cons' declaration forced))
  exact filterWithInput (test := fun (p : Job × Names) v =>
    p.1.1.all fun b => ask cap b ((v,false)::positive p.1.2 p.2)) (snd J K) keep

private theorem closure_poly (cap : Nat) : ComputableInPolyTime (closure cap) J K := by
  let labels := snd V K
  apply iterateWith (par := id) (step := advance cap) id' ((length_list N).comp labels)
    labels (advance_poly cap) labels.polyBounded_length
  intro p k _
  exact length_encList_sublist N (iterate_sublist cap p k p.2)

private theorem decideWith_poly (cap : Nat) :
    ComputableInPolyTime (fun p : Job × Names => decideWith cap p.1 p.2) (encPair J K) O := by
  let job := fst J K
  let names := job.snd'.prod (snd J K)
  let feasible := (each_poly cap).comp (job.fst'.prod (positive_poly.comp names))
  let joint := (each_poly cap).comp (job.fst'.prod (whole_poly.comp names))
  exact feasible.ite (joint.ite (const (some true)) (const none)) (const (some false))

/-- The cap bounds each block separately. All shared-name discovery,
    propagation and final verification are included in the bit-time bound. -/
theorem solve_poly (cap : Nat) : ComputableInPolyTime (solve cap) encBlocks O := by
  let board := (id' (encIn := V)).prod shared_poly
  let run := (decideWith_poly cap).comp ((id' (encIn := J)).prod (closure_poly cap))
  let allowed := allWithInput (test := fun (_ : Blocks) b => eligible cap b) (id' (encIn := V))
    ((eligible_poly cap).comp (snd V Q))
  exact (allowed.ite (run.comp board) (const none)).of_enc_eq (fun bs => by
    simp [solve])

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedClosure
