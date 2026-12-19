import ResidualAffineBoundarySyndromeGuardPathChoiceColourPathWitnessExchangeDeficit
import ResidualAffineBoundarySyndromeGuardPathChoiceColourPathWitnessExchangeNative

namespace CanonicalResidual.PhaseJoin.GuardPathProjection.ChoiceColourFrame.Interface.Path.Symbolic.Witness.Exchange

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 1150000
set_option maxRecDepth 4700

abbrev Cut := List Nat × Picks

def extractDeficit (q : Query) (old : Picks) (r : Nat) : Option Cut :=
  if known (close (edges q old r)) r then none else
    let controls := cutBasis q old r
    some (r :: controls.map Prod.fst,controls)

theorem extractDeficit_exact {q : Query} {old : Picks} {r : Nat} {cut : Cut}
    (ambient : XORSAT.Satisfiable q.1) (selection : Selection q old) (fresh : r ∉ old.map Prod.fst)
    (hit : extractDeficit q old r = some cut) : RankDeficit q cut.1 (rowsAt q cut.2) := by
  cases tested : known (close (edges q old r)) r
  · have eq : (cutRows q old r,cutBasis q old r) = cut := by
      simpa [extractDeficit,tested,cutRows] using hit
    rw [← eq]
    exact actual_deficit ambient selection fresh tested
  · simp [extractDeficit,tested] at hit

theorem extractDeficit_exists {q : Query} {old : Picks} {r : Nat}
    (fail : ¬ ∃ n,CanReach (edges q old r) n r) :
    extractDeficit q old r = some (cutRows q old r,cutBasis q old r) := by
  have unmarked : known (close (edges q old r)) r = false := Bool.eq_false_iff.mpr
    (fun yes => fail ((close_all_routes _ _).mp yes))
  simp [extractDeficit,unmarked,cutRows]

private abbrev N := encNat
private abbrev B := encBool
private abbrev K := encPair N N
private abbrev Ps := encList K
private abbrev Ids := encList N
private abbrev Ed := encPair K (encOption N)
private abbrev Pool := encList Ed
private abbrev Q := encRequest
private abbrev Input := encPair Q (encPair Ps N)
private abbrev Answer := encPair Ids Ps

private theorem marked_pool_poly :
    ComputableInPolyTime (fun p : Query × Picks × Nat => close (edges p.1 p.2.1 p.2.2)) Input Pool :=
  close_poly.comp edges_poly

theorem cutBasis_poly :
    ComputableInPolyTime (fun p : Query × Picks × Nat => cutBasis p.1 p.2.1 p.2.2) Input Ps := by
  let previous := (snd Q (encPair Ps N)).fst'
  let I := encPair Input K
  let seen := marked_pool_poly.comp (fst Input K)
  let row := (snd Input K).fst'
  let keep := bool_not.comp (known_poly.comp (seen.prod row))
  exact filterWithInput (test := fun (p : Query × Picks × Nat) (x : Pick) =>
    !known (close (edges p.1 p.2.1 p.2.2)) x.1) previous keep

theorem extractDeficit_poly :
    ComputableInPolyTime (fun p : Query × Picks × Nat => extractDeficit p.1 p.2.1 p.2.2)
      Input (encOption Answer) := by
  let index := (snd Q (encPair Ps N)).snd'
  let tagged := known_poly.comp (marked_pool_poly.prod index)
  let indices := cons' index ((map (fst N N)).comp cutBasis_poly)
  exact tagged.ite (const none) ((optionSome Answer).comp (indices.prod cutBasis_poly))


/-- With either sign, the old row with a free alternative leaves the cut. -/
def pairedCutInput (sign : Bool) : Query :=
  fromCNF [[(1,true),(2,true)],[(0,true)],[(0,sign)]]

theorem paired_cut_shape (sign : Bool) :
    build (pairedCutInput sign) = none ∧
      extractDeficit (pairedCutInput sign) [(1,0),(0,0)] 2 = some ([2,1],[(1,0)]) := by
  cases sign <;> decide +kernel

theorem paired_cut_signs : Satisfiable (pairedCutInput true) ∧ ¬ Satisfiable (pairedCutInput false) := by
  constructor
  · exact (fromCNF_exact [[(1,true),(2,true)],[(0,true)],[(0,true)]]).mpr ⟨fun _ => true,rfl⟩
  · intro sat
    obtain ⟨a,model⟩ := (fromCNF_exact [[(1,true),(2,true)],[(0,true)],[(0,false)]]).mp sat
    have pos := (CNF.eval_eq_true_iff ..).mp model [(0,true)] (by simp)
    have neg := (CNF.eval_eq_true_iff ..).mp model [(0,false)] (by simp)
    change (a 0 == true || false) = true at pos
    change (a 0 == false || false) = true at neg
    cases h : a 0 <;> simp [h] at pos neg

theorem isolated_unit_kept :
    let q := fromCNF [[(1,true)],[(0,true)],[(0,true)]]
    extractDeficit q [(1,0),(0,0)] 2 = some ([2,1,0],[(1,0),(0,0)]) ∧
      extractDeficit q [(1,0)] 2 = some ([2,1],[(1,0)]) := by decide +kernel


def restrictRows (q : Query) (indices : List Nat) : Query :=
  (q.1,indices.map fun i => q.2.getD i [])

theorem restrictRows_exact (q : Query) (indices : List Nat) :
    Satisfiable (restrictRows q indices) ↔ SatRows q indices := by
  constructor
  · rintro ⟨a,ha,yes⟩
    exact ⟨a,ha,fun i used => yes _ (List.mem_map_of_mem used)⟩
  · rintro ⟨a,ha,yes⟩
    refine ⟨a,ha,fun t used => ?_⟩
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp used
    exact yes i hi

def extractResidual (q : Query) (old : Picks) (r : Nat) : Option Query :=
  (extractDeficit q old r).map (fun cut => restrictRows q cut.1)

theorem extractResidual_preserves {q : Query} {old : Picks} {r : Nat}
    (selection : Selection q old) (noRoute : known (close (edges q old r)) r = false) :
    ∃ reduced,extractResidual q old r = some reduced ∧
      (Satisfiable reduced ↔ Satisfiable (restrictRows q (r :: old.map Prod.fst))) := by
  have absent : ¬ ∃ n,CanReach (edges q old r) n r := by
    intro h
    have yes := (close_all_routes _ _).mpr h
    rw [noRoute] at yes
    contradiction
  refine ⟨restrictRows q (cutRows q old r),by simp [extractResidual,extractDeficit_exists absent],?_⟩
  exact (restrictRows_exact ..).trans ((cut_preserves_prefix selection noRoute).trans (restrictRows_exact ..).symm)

private abbrev SignalCode := encPair (encOption N) B
private abbrev TrackCode := encList (encPair SignalCode SignalCode)

theorem restrictRows_poly :
    ComputableInPolyTime (fun p : Query × List Nat => restrictRows p.1 p.2) (encPair Q Ids) Q := by
  let I := encPair Q Ids
  let view := (fst I N).fst'.snd'
  let index := snd I N
  let fetch := listGetD_binary (encA := TrackCode) [] view index
  let residual := mapWithInput (f := fun (p : Query × List Nat) (i : Nat) => p.1.2.getD i [])
    (snd Q Ids) fetch
  exact (fst Q Ids).fst'.prod residual

theorem extractResidual_poly :
    ComputableInPolyTime (fun p : Query × Picks × Nat => extractResidual p.1 p.2.1 p.2.2)
      Input (encOption Q) :=
  optionMapWithInput (f := fun (p : Query × Picks × Nat) (cut : Cut) => restrictRows p.1 cut.1)
    extractDeficit_poly (restrictRows_poly.comp ((fst Input Answer).fst'.prod (snd Input Answer).fst'))

end CanonicalResidual.PhaseJoin.GuardPathProjection.ChoiceColourFrame.Interface.Path.Symbolic.Witness.Exchange
