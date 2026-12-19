import ResidualScopeMomentBallSearch

/-! Binary running time for the fixed-radius witness search, including list generation. -/
namespace CanonicalResidual.PinSummary.MomentBall

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev K := encList N
private abbrev S := encList K
private abbrev C := encCNF
private abbrev E := encPair C K

theorem selections_poly (d : Nat) : ComputableInPolyTime (selections d) K S := by
  induction d with
  | zero => exact const [[]]
  | succ d ih =>
    let stage := encPair K S
    let arg := encPair stage N
    let env := fst arg K
    let v := (snd stage N).comp env
    have consMove : ComputableInPolyTime
        (fun p : ((List Nat × List (List Nat)) × Nat) × List Nat => p.1.2 :: p.2)
        (encPair arg K) K := cons' v (snd arg K)
    have prepend : ComputableInPolyTime
        (fun p : (List Nat × List (List Nat)) × Nat => p.1.2.map (p.2 :: ·))
        arg S :=
      mapWithInput (f := fun (p : (List Nat × List (List Nat)) × Nat) ws => p.2 :: ws)
        (fst stage N).snd' consMove
    have extend : ComputableInPolyTime
        (fun p : List Nat × List (List Nat) => p.1.flatMap (fun name => p.2.map (name :: ·)))
        stage S :=
      flatMapWithInput (f := fun (p : List Nat × List (List Nat)) name => p.2.map (name :: ·))
        (fst K S) prepend
    exact (listAppend' (snd K S) extend).comp ((id' (encIn := K)).prod ih)

theorem tryRadius_poly (d : Nat) :
    ComputableInPolyTime (fun p : CNF Nat × List Nat => tryRadius d p.1 p.2) E (encOption K) := by
  have candidates : ComputableInPolyTime (fun p : CNF Nat × List Nat => selections d (frame p.1)) E S :=
    (selections_poly d).comp ((CNF.computableInPolyTime_distinctVars N).comp (fst C K))
  let state := encPair E K
  let env := fst state N
  let bitName := snd state N
  have assign : ComputableInPolyTime
      (fun p : ((CNF Nat × List Nat) × List Nat) × Nat => atMoves p.1.1.2 p.1.2 p.2)
      (encPair state N) B :=
    bool_xor.comp ((contains env.fst'.snd' bitName).prod (contains env.snd' bitName))
  have test : ComputableInPolyTime
      (fun p : (CNF Nat × List Nat) × List Nat => p.1.1.eval (atMoves p.1.2 p.2)) state B :=
    CNF.computableInPolyTime_eval (encV := N) (fst E K).fst' assign
  exact findWithInput (test := fun (p : CNF Nat × List Nat) moves => p.1.eval (atMoves p.2 moves))
    candidates test

private def testUnits : CNF Nat := [[(0,true)],[(1,true)]]

theorem two_units_linear_radius_misses : tryRadius 1 testUnits [] = none := by
  decide +kernel

theorem two_units_linear_full : degreeHull 1 testUnits = ⊤ := by
  by_contra proper
  obtain ⟨moves,ok⟩ := tryRadius_complete_for_proper_hull testUnits [] proper
  rw [two_units_linear_radius_misses] at ok
  contradiction

theorem two_units_quadratic_radius_hits : ∃ moves, tryRadius 2 testUnits [] = some moves := by
  refine ⟨[0,1],?_⟩
  decide +kernel

end CanonicalResidual.PinSummary.MomentBall
