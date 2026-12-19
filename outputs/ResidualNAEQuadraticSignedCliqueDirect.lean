import ResidualColourNeighbourhoodBoundaryNAEWeightedSignedCliqueClosure
import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmAggregateParitySolver

namespace CanonicalResidual.NAE.QuadraticStar.Batch.SignedCliqueDirect

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Iteration (Feasible evalInteger evalInteger_exact)
open CanonicalResidual.NAE.LowOccurrence.Weighted
open CanonicalResidual.NAE.LowOccurrence.Weighted.Triple.Nonnegative.Relative.General
open CanonicalResidual.ParityElimination.WidthTwo.SupportForest (edgeBit)
open CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
attribute [local irreducible] ComputableInPolyTime

def row (r : Coupling) : WeightedRow := ([(r.1.1,true),(r.1.2,Budget.preferred r)],2*r.2.natAbs)

def encode (es : List Coupling) : WeightedFormula :=
  (es.filter (fun r=>r.1.1!=r.1.2)).map row

def target (e : Energy) : Int := e.1-Budget.floor e.2

theorem row_cost (a : Nat→Bool) (r : Coupling) (off : r.1.1≠r.1.2) :
    penalty (row r).2 (row r).1 a=(Budget.defect a r:Int) := by
  obtain ⟨⟨x,y⟩,w⟩ := r
  change x≠y at off
  cases h : Budget.preferred ((x,y),w) <;> cases hx : a x <;> cases hy : a y <;>
    simp [row,Budget.defect,h,off,edgeBit,penalty,Clause.eval_cons,Clause.eval_nil,Literal.eval,hx,hy]

theorem encode_cost (a : Nat→Bool) (es : List Coupling) :
    cost (encode es) a=((es.map (Budget.defect a)).sum:Int) := by
  induction es with
  | nil => rfl
  | cons r rs ih =>
    by_cases h : r.1.1=r.1.2
    · have skip : encode (r::rs)=encode rs := by simp [encode,h]
      rw [skip,ih]
      simp [Budget.defect,h]
    · have keep : encode (r::rs)=row r::encode rs := by simp [encode,h]
      rw [keep]
      change penalty (row r).2 (row r).1 a+cost (encode rs) a=
        ((Budget.defect a r+(rs.map (Budget.defect a)).sum:Nat):Int)
      rw [row_cost a r h,ih,Int.natCast_add]

theorem encode_valid (es : List Coupling) : valid (encode es)=true := by
  apply List.all_eq_true.mpr
  intro q qm
  obtain ⟨r,_,rfl⟩ := List.mem_map.mp qm
  exact decide_eq_true (by unfold row; positivity)

theorem encode_exact (e : Energy) : FeasibleAt (encode e.2) (target e)↔Feasible e := by
  apply exists_congr
  intro a
  rw [encode_cost,←evalInteger_exact,Budget.score_decomposition]
  change (((e.2.map (Budget.defect a)).sum:Nat):Int)≤e.1-Budget.floor e.2↔
    ((Budget.floor e.2+((e.2.map (Budget.defect a)).sum:Int):Int):ℚ)≤(e.1:ℚ)
  exact_mod_cast (show (((e.2.map (Budget.defect a)).sum:Nat):Int)≤e.1-Budget.floor e.2↔
    Budget.floor e.2+((e.2.map (Budget.defect a)).sum:Int)≤e.1 by omega)

def decideDirect (k : Nat) (e : Energy) : Option Bool :=
  SignedCliqueClosure.solveClique k (encode e.2) (target e)

theorem direct_exact (k : Nat) {e : Energy} {b : Bool} (hit : decideDirect k e=some b) :
    b=true↔Feasible e :=
  (SignedCliqueClosure.solve_clique_exact k _ _ _ hit).trans (encode_exact e)

private abbrev N := encNat
private abbrev I := encIntBin
private abbrev B := encBool
private abbrev W := encPair (encClause N) I
private abbrev Ws := encList W
private abbrev R := encCoupling
private abbrev Rs := encList R
private abbrev E := encEnergy
private abbrev O := encOption B

theorem row_poly : ComputableInPolyTime row R W := by
  let e := fst encKey I
  let w := snd encKey I
  let mag := intBin_mul' (const 2) (intBin_natCast.comp (intBin_natAbs.comp w))
  let l := e.fst'.prod (const (encOut:=B) true)
  let q := e.snd'.prod (intBin_lt' (const 0) w)
  exact (cons' l (cons' q (const []))).prod mag

theorem encode_poly : ComputableInPolyTime encode Rs Ws :=
  (map row_poly).comp (filter (bool_not.comp (beq (fst encKey I).fst' (fst encKey I).snd')))

theorem direct_poly (k : Nat) : ComputableInPolyTime (decideDirect k) E O :=
  (SignedCliqueClosure.solve_clique_poly k).comp
    ((encode_poly.comp (snd I Rs)).prod (intBin_sub' (fst I Rs) (Budget.floor_poly.comp (snd I Rs))))

def combinedOracle (k : Nat) (e : Energy) : Option Bool :=
  (decideDirect k e).orElse fun _=>parityCombinedOracle k e

theorem combined_sound (k : Nat) : AggregateOracleSound (combinedOracle k) := by
  intro e b hit
  cases h : decideDirect k e with
  | none => exact parity_combined_sound k (show parityCombinedOracle k e=some b from by
      simpa [combinedOracle,h] using hit)
  | some c => exact direct_exact k (show decideDirect k e=some b from by
      simpa [combinedOracle,h] using hit)

theorem combined_poly (k : Nat) : ComputableInPolyTime (combinedOracle k) E O :=
  CliqueBalance.Recover.FourBoundary.or_else_poly (direct_poly k) (parity_combined_poly k)

def unified (k : Nat) (e : Energy) : Option Bool :=
  (decideDirect k e).orElse fun _=>
    (aggregateOracleDecide (combinedOracle k) e).orElse fun _=>parityUnifiedDecide k e

theorem unified_exact (k : Nat) {e : Energy} {b : Bool} (hit : unified k e=some b) :
    b=true↔Feasible e := by
  cases h : decideDirect k e with
  | some c => exact direct_exact k (show decideDirect k e=some b from by simpa [unified,h] using hit)
  | none =>
    cases h2 : aggregateOracleDecide (combinedOracle k) e with
    | none => exact parity_unified_exact k (show parityUnifiedDecide k e=some b from by
        simpa [unified,h,h2] using hit)
    | some c =>
      have answer : aggregateOracleDecide (combinedOracle k) e=some b := by simpa [unified,h,h2] using hit
      exact aggregate_oracle_decide_exact (oracle:=combinedOracle k) (combined_sound k) answer

theorem unified_poly (k : Nat) : ComputableInPolyTime (unified k) E O :=
  CliqueBalance.Recover.FourBoundary.or_else_poly (direct_poly k)
    (CliqueBalance.Recover.FourBoundary.or_else_poly (aggregate_oracle_decide_poly (combined_poly k)) (parity_unified_poly k))

theorem unified_preserves (k : Nat) {e : Energy} {b : Bool} (old : parityUnifiedDecide k e=some b) :
    unified k e=some b := by
  cases h : decideDirect k e with
  | some c =>
    have eq : c=b := Bool.eq_iff_iff.mpr ((direct_exact k h).trans (parity_unified_exact k old).symm)
    simp [unified,h,eq]
  | none =>
    cases h2 : aggregateOracleDecide (combinedOracle k) e with
    | none => simp [unified,h,h2,old]
    | some c =>
      have eq : c=b := Bool.eq_iff_iff.mpr ((aggregate_oracle_decide_exact (combined_sound k) h2).trans
        (parity_unified_exact k old).symm)
      simp [unified,h,h2,eq]

theorem P_eq_NP_of_unified_complete (k : Nat)
    (total : ∀ e,Fixed.run e=none→∃ b,unified k e=some b)
    {α : Type} (enc : α ↪ List Bool) : P enc=NP enc := by
  let check := fun e=>(unified k e).getD false
  have native : ComputableInPolyTime check E B := optionGetDWithInput (unified_poly k) (const false)
  apply Fixed.P_eq_NP_of_fixed_solver check native
  intro e pending
  obtain ⟨b,hit⟩ := total e pending
  simpa [check,hit] using unified_exact k hit

#print axioms encode_cost
#print axioms encode_valid
#print axioms encode_exact
#print axioms direct_exact
#print axioms direct_poly
#print axioms unified_exact
#print axioms unified_poly
#print axioms unified_preserves
#print axioms P_eq_NP_of_unified_complete

end CanonicalResidual.NAE.QuadraticStar.Batch.SignedCliqueDirect


