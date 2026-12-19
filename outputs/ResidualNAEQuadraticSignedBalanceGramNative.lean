import ResidualNAEQuadraticSignedBalanceGram

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.Gram

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Constraint (Balances)
open Feedback (State Models)
set_option maxHeartbeats 1500000
set_option maxRecDepth 18000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev I := encIntBin
private abbrev B := encBool
private abbrev L := encPair N B
private abbrev Ls := encList L
private abbrev Bs := Constraint.encBalances
private abbrev Ps := encPins
private abbrev Ns := encList N
private abbrev W := encPair N I
private abbrev Ws := encList W
private abbrev S := Feedback.encState
private abbrev E := encEnergy
private abbrev C := encCoupling
private abbrev Cs := encList C

theorem coefficient_poly : ComputableInPolyTime (fun p : Vertices×Nat=>coefficient p.1 p.2)
    (encPair Ls N) I := by
  let J := encPair Ls N
  let l := snd J L
  let v := (fst J L).snd'
  let positive := filterWithInput (test:=fun (p : Vertices×Nat) l=>l==(p.2,true))
    (fst Ls N) (beq l (v.prod (const (encOut:=B) true)))
  let negative := filterWithInput (test:=fun (p : Vertices×Nat) l=>l==(p.2,false))
    (fst Ls N) (beq l (v.prod (const (encOut:=B) false)))
  let pos := intBin_natCast.comp ((length_list_binary L).comp positive)
  let neg := intBin_natCast.comp ((length_list_binary L).comp negative)
  refine (intBin_sub' pos neg).of_enc_eq ?_
  intro p
  simp only [coefficient,ModFour.positive,ModFour.negative,List.countP_eq_length_filter,Function.comp_apply]

attribute [local irreducible] coefficient in
theorem vector_poly : ComputableInPolyTime vector Ls Ws := by
  let ns := (AutarkyProfile.dedup_poly N).comp (map (fst N B))
  let v := snd Ls N
  let entries := mapWithInput (f:=fun (r : Vertices) v=>(v,coefficient r v)) ns
    (v.prod coefficient_poly)
  exact (filter (bool_not.comp (beq (snd N I) (const 0)))).comp entries

theorem weighted_edge_poly : ComputableInPolyTime weightedEdge (encPair W W) C := by
  let p := fst W W
  let q := snd W W
  exact (CliqueBalance.edge_poly.comp (p.fst'.prod q.fst')).prod
    (intBin_mul' (intBin_mul' (const 2) p.snd') q.snd')

theorem interactions_poly : ComputableInPolyTime interactions Ws Cs :=
  (map weighted_edge_poly).comp (CliqueBalance.pairs_poly W)

theorem diagonal_poly : ComputableInPolyTime diagonal Ws I := by
  let v := snd N I
  refine (intBin_sum.comp (map (intBin_mul' v v))).of_enc_eq ?_
  intro vs
  simp only [diagonal,Function.comp_apply,pow_two]

theorem row_floor_poly : ComputableInPolyTime rowFloor Ls I :=
  intBin_natCast.comp (binary_mod' (length_list_binary L) (const 2))

theorem rows_poly : ComputableInPolyTime rows S Bs :=
  listAppend' ((map ModFour.pin_row_poly).comp (fst Ps Bs)) (snd Ps Bs)

theorem all_edges_poly : ComputableInPolyTime allEdges Bs Cs :=
  flatMapWithInput (f:=fun (_ : Balances) r=>interactions (vector r)) id'
    ((interactions_poly.comp vector_poly).comp (snd Bs Ls))

theorem all_diag_poly : ComputableInPolyTime allDiag Bs I :=
  intBin_sum.comp (map (diagonal_poly.comp vector_poly))

theorem floors_poly : ComputableInPolyTime floors Bs I :=
  intBin_sum.comp (map row_floor_poly)

theorem raw_poly : ComputableInPolyTime raw S E :=
  ((intBin_sub' floors_poly all_diag_poly).prod all_edges_poly).comp rows_poly

theorem compile_poly : ComputableInPolyTime compile S E :=
  CliqueBalance.Recover.normalize_poly.comp raw_poly

/-- A balance contradiction can be passed to the established energy solver
irrespective of any other constraints in the original problem. -/
def solve (k : Nat) (s : State) : Option Bool :=
  SignedBalanceAffineFeedbackDirect.unified k (compile s)

theorem solve_exact (k : Nat) (s : State) (b : Bool) (hit : solve k s=some b) :
    b=true↔∃ a,Models s a :=
  (SignedBalanceAffineFeedbackDirect.unified_exact k hit).trans (compile_exact s)

theorem solve_poly (k : Nat) : ComputableInPolyTime (solve k) S (encOption B) :=
  (SignedBalanceAffineFeedbackDirect.unified_poly k).comp compile_poly

#print axioms vector_poly
#print axioms raw_poly
#print axioms compile_poly
#print axioms solve_exact
#print axioms solve_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.Gram
