import ResidualHornStreamCounter
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.Stream

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineRows (encEqn encSystem)
open PositiveDefects.OrientedHorn (prepare_poly extract_poly extractFrom_poly)

set_option maxHeartbeats 1850000
set_option maxRecDepth 16000
attribute [local irreducible] ComputableInPolyTime

abbrev N := encNat
abbrev U := encUnary
abbrev B := encBool
abbrev K := encList N
abbrev C := encCNF
abbrev Q := encPair encSystem C
abbrev P := encOption (encOption Q)
abbrev O := encOption B
private abbrev D := encPair (encPair K U) N

theorem radix_poly : ComputableInPolyTime radix K U :=
  unary_add' (length_list N) (const (encOut := U) 1)

private theorem digit_poly : ComputableInPolyTime
    (fun p : Names × Nat => digit p.1 p.2) (encPair K U) K := by
  let one := cons' (id' (encIn := N)) (const (encOut := K) ([] : Names))
  exact listGetDWithInput ((map one).comp (fst K U)) (snd K U) []

theorem decode_poly : ComputableInPolyTime
    (fun p : (Names × Nat) × Nat => decode p.1.1 p.1.2 p.2) D K := by
  let env := fst D U
  let ns := env.fst'.fst'
  let base := unary_to_binary.comp (radix_poly.comp ns)
  let power := binary_pow' base (snd D U)
  let value := binary_div' env.snd' power
  let rem := binary_mod' value base
  let len := (length_list N).comp ns
  have fits (x : ((Names × Nat) × Nat) × Nat) :
      (x.1.2 / radix x.1.1.1 ^ x.2) % radix x.1.1.1 ≤ x.1.1.1.length :=
    Nat.lt_succ_iff.mp (Nat.mod_lt _ (Nat.succ_pos _))
  let index := binary_to_unary_bounded rem len fits
  let items := unary_range' (fst (encPair K U) N).snd'
  have gather := flatMapWithInput
    (f := fun (p : (Names × Nat) × Nat) j => digit p.1.1 ((p.2 / radix p.1.1 ^ j) % radix p.1.1))
    items (digit_poly.comp (ns.prod index))
  exact gather.of_enc_eq (fun p => congrArg K (decode_digits p.1.1 p.1.2 p.2))

theorem rows_poly : ComputableInPolyTime rowCount Q U :=
  (length_list encEqn).comp (fst encSystem C)

theorem labels_poly : ComputableInPolyTime labels Q K :=
  AffineRows.labels_poly.comp (fst encSystem C)

theorem trials_poly : ComputableInPolyTime trials Q N :=
  binary_pow' (unary_to_binary.comp (radix_poly.comp labels_poly)) rows_poly

theorem checkIndex_poly : ComputableInPolyTime checkIndex (encPair Q N) B := by
  let p := fst Q N
  let data := ((labels_poly.prod rows_poly).comp p).prod (snd Q N)
  exact candidate_poly.comp (p.prod (decode_poly.comp data))

theorem solvePrepared_inO :
    ∃ d, ComputableInO solvePrepared Q B
      (fun p => (trials p+1)*((Q p).length+1)^d)
      (fun p => ((Q p).length+1)^d) :=
  Counter.search_inO trials_poly checkIndex_poly

theorem readyPlan_poly : ComputableInPolyTime readyPlan Q P := by
  let ordinary := snd encSystem C
  let test := TwoSAT.computableInPolyTime_solve.comp
    (Cofactor.HornBlock.Orientation.checks_poly.comp ordinary)
  let paint := ((optionSome (encOption Q)).comp (optionSome Q)).comp paint_poly
  exact (test.ite paint (const none)).of_enc_eq (fun p => by simp [readyPlan])

theorem planMixed_poly : ComputableInPolyTime planMixed Q P :=
  (XORSAT.computableInPolyTime_solve.comp (fst encSystem C)).ite
    (readyPlan_poly.comp prepare_poly) (const (some none))

theorem planRaw_poly : ComputableInPolyTime planRaw C P := by
  let first := planMixed_poly.comp extract_poly
  let second := planMixed_poly.comp (extractFrom_poly.comp ((id' (encIn := C)).prod id'))
  exact (optionIsSome first).ite first second

/-- An immediate result uses the empty query as a fixed, inexpensive input
to the same counted-search machine. -/
def query (p : Plan) : Mixed := (p.getD none).getD ([],[])

theorem query_poly : ComputableInPolyTime query P Q :=
  ((ComputableInDegree.optionGetD Q ([] ,[])).computableInPolyTime).comp
    ((ComputableInDegree.optionGetD (encOption Q) none).computableInPolyTime)

def finish (p : Plan × Bool) : Option Bool :=
  if p.1.isSome then
    if (p.1.getD none).isSome then some p.2 else some false
  else none

theorem finish_poly : ComputableInPolyTime finish (encPair P B) O := by
  let flag := optionIsSome (fst P B)
  let first := (ComputableInDegree.optionGetD (encOption Q) none).computableInPolyTime
  let pending := optionIsSome (first.comp (fst P B))
  let answer := (optionSome B).comp (snd P B)
  exact flag.ite (pending.ite answer (const (some false))) (const none)

theorem execute_query (p : Plan) : execute p = finish (p,solvePrepared (query p)) := by
  rcases p with _ | (_ | q) <;> rfl

theorem trial_query_le (p : Plan) : trials (query p) ≤ trialCount p+1 := by
  rcases p with _ | (_ | q)
  · decide
  · decide
  · exact Nat.le_succ _

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.Stream
