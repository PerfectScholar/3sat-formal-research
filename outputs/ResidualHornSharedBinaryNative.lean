import ResidualHornSharedBinary
import ResidualHornSharedClosureNative
import ResidualConsequenceClosureNative

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedBinary

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open SharedClosure (Blocks Job encBlocks)
open AffineRows (encSystem)

set_option maxHeartbeats 2200000
set_option maxRecDepth 18000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev K := encList N
private abbrev C := encCNF
private abbrev Q := encPair encSystem C
private abbrev V := encBlocks
private abbrev L := encPair N B
private abbrev R := encList L
private abbrev J := encPair V K
private abbrev O := encOption B

private theorem patterns_poly : ComputableInPolyTime patterns K C := by
  have each : ComputableInPolyTime (fun (_ : Names × Nat) => ([] : Clause Nat))
      (encPair K N) R := const []
  let name := snd K N
  let pair := cons' (name.prod (const (encOut := B) false))
    (cons' (name.prod (const (encOut := B) true)) each)
  have ordered : ComputableInPolyTime ConsequenceClosure.signedNames K R :=
    flatMapWithInput (f := fun (_ : Names) v => [(v,false),(v,true)]) id' pair
  exact (ConsequenceClosure.shortWords_poly L 2).comp ordered

private theorem denial_poly : ComputableInPolyTime denial R R :=
  map ((fst N B).prod (bool_not.comp (snd N B)))

private theorem envelope_poly (cap : Nat) :
    ComputableInPolyTime (fun p : Mixed × Names => envelope cap p.1 p.2) (encPair Q K) C := by
  let input := encPair Q K
  let ask := (SharedClosure.ask_poly cap).comp ((fst input R).fst'.prod (snd input R))
  let candidates := patterns_poly.comp (snd Q K)
  let excluded := filterWithInput (test := fun (p : Mixed × Names) r => !SharedClosure.ask cap p.1 r) candidates
    (bool_not.comp ask)
  exact (map denial_poly).comp excluded

theorem frame_poly (cap : Nat) : ComputableInPolyTime (frame cap) J C := by
  let each := (envelope_poly cap).comp ((snd J Q).prod (fst J Q).snd')
  exact (AutarkyProfile.dedup_poly R).comp
    (flatMapWithInput (f := fun (p : Job) b => envelope cap b p.2) (fst V K) each)

private theorem reads_poly :
    ComputableInPolyTime (fun p : Names × CNF Nat => reads p.1 (TwoSAT.assignment p.2)) (encPair K C) R := by
  let v := snd (encPair K C) N
  let bit := TwoSAT.computableInPolyTime_assignment.comp ((fst (encPair K C) N).snd'.prod v)
  exact mapWithInput (f := fun (p : Names × CNF Nat) v => (v,TwoSAT.assignment p.2 v))
    (fst K C) (v.prod bit)

private theorem decideWith_poly (cap : Nat) :
    ComputableInPolyTime (decideWith cap) (encPair J C) O := by
  let input := fst J C
  let formula := snd J C
  let pins := reads_poly.comp (input.snd'.prod formula)
  let replay := (SharedClosure.each_poly cap).comp (input.fst'.prod pins)
  exact (TwoSAT.computableInPolyTime_solve.comp formula).ite
    (replay.ite (const (some true)) (const none)) (const (some false))

theorem solve_poly (cap : Nat) : ComputableInPolyTime (solve cap) V O := by
  let input := (id' (encIn := V)).prod SharedClosure.shared_poly
  let prepared := (id' (encIn := J)).prod (frame_poly cap)
  let allowed := allWithInput (test := fun (_ : Blocks) b => SharedClosure.eligible cap b) (id' (encIn := V))
    ((SharedClosure.eligible_poly cap).comp (snd V Q))
  exact (allowed.ite ((decideWith_poly cap).comp (prepared.comp input)) (const none)).of_enc_eq
    (fun bs => by simp [solve])

theorem run_poly (cap : Nat) : ComputableInPolyTime (run cap) V O := by
  let first := SharedClosure.solve_poly cap
  exact ((optionIsSome first).ite first (solve_poly cap)).of_enc_eq (fun bs => by
    cases h : SharedClosure.solve cap bs <;> simp [run,h])

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedBinary
