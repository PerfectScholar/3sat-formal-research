import ResidualAffinePhaseMaskGramAlternationImplication

namespace CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Implication

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineRows (Eqn encEqn encSystem encNames)
open CanonicalResidual.PinSummary.ExteriorScope
open GuardImplicationTable (Oracle encOracle encRows)

set_option maxHeartbeats 1300000

private abbrev C := encCNF
private abbrev R := BatchBinary.encRow
private abbrev N := encNat
private abbrev B := encBool
private abbrev K := encNames
private abbrev G := encSystem
private abbrev E := encEqn
private abbrev O := encOracle
private abbrev V := encPair O K
private abbrev P := encPair V N
private abbrev D := encPair O (encPair N N)
private abbrev F := encPair O (encPair N (encPair N B))

theorem binary_poly : ComputableInPolyTime binary C C := by
  have small : ComputableInPolyTime AffineBinaryAbsorption.binary R B :=
    unary_le' (length_list BatchBinary.encLit) (const 2)
  exact filter small

theorem roundTrip_poly :
    ComputableInPolyTime (fun p : Oracle × (Nat × (Nat × Bool)) =>
      roundTrip p.1 p.2.1 p.2.2.1 p.2.2.2) F B := by
  let state := snd O (encPair N (encPair N B))
  let table := (fst O (encPair N (encPair N B))).snd'
  let l := state.fst'.prod (const true (encOut := B))
  let r := state.snd'
  exact bool_and' (GuardImplicationTable.path_poly.comp (table.prod (l.prod r)))
    (GuardImplicationTable.path_poly.comp (table.prod (r.prod l)))

private theorem fixedSign_poly (b : Bool) :
    ComputableInPolyTime (fun p : Oracle × (Nat × Nat) => roundTrip p.1 p.2.1 p.2.2 b) D B := by
  let names := snd O (encPair N N)
  exact roundTrip_poly.comp ((fst O (encPair N N)).prod (names.fst'.prod (names.snd'.prod (const b))))

theorem compatible_poly :
    ComputableInPolyTime (fun p : Oracle × (Nat × Nat) => compatible p.1 p.2.1 p.2.2) D B :=
  bool_or' (fixedSign_poly true) (fixedSign_poly false)

theorem representative_poly :
    ComputableInPolyTime (fun p : (Oracle × List Nat) × Nat => representative p.1.1 p.1.2 p.2)
      P (encOption N) := by
  let ctx := fst P N
  let y := snd P N
  exact findWithInput (test := fun (p : (Oracle × List Nat) × Nat) y => compatible p.1.1 p.2 y)
    (fst V N).snd' (compatible_poly.comp (ctx.fst'.fst'.prod (ctx.snd'.prod y)))

theorem equality_poly :
    ComputableInPolyTime (fun p : Oracle × (Nat × Nat) => equality p.1 p.2.1 p.2.2) D E := by
  let names := snd O (encPair N N)
  let ls := cons' names.fst' (cons' names.snd' (const ([] : List Nat)))
  exact encAffineEquation_mk_polyTime N ls (bool_not.comp (fixedSign_poly true))

attribute [local irreducible] representative equality in
theorem selected_poly :
    ComputableInPolyTime (fun p : (Oracle × List Nat) × Nat => selected p.1.1 p.1.2 p.2) P E := by
  let ctx := fst P N
  let y := snd P N
  have prog := optionElimWithInput (body := fun (p : (Oracle × List Nat) × Nat) y => equality p.1.1 p.2 y)
    representative_poly (const (⟨[],false⟩ : Eqn))
    (equality_poly.comp (ctx.fst'.fst'.prod (ctx.snd'.prod y)))
  exact prog

attribute [local irreducible] selected in
theorem chart_poly :
    ComputableInPolyTime (fun p : Oracle × List Nat => chart p.1 p.2) V G := by
  have rows := mapWithInput (f := fun (p : Oracle × List Nat) x => selected p.1 p.2 x)
    (snd O K) selected_poly
  exact (fst O K).fst'.ite (const ([⟨[],true⟩] : XORSAT.System)) rows

theorem learn_poly : ComputableInPolyTime learn C G := by
  have table := GuardImplicationTable.build_poly
  have names := CNF.computableInPolyTime_distinctVars N
  exact (chart_poly.comp (table.prod names)).comp binary_poly

theorem strengthen_poly : ComputableInPolyTime strengthen encQuery encQuery := by
  let body := snd G C
  exact (listAppend' (learn_poly.comp body) (fst G C)).prod body

theorem decide_poly : ComputableInPolyTime decide encQuery (encOption B) :=
  Closure.decide_poly.comp strengthen_poly

def solve (q : Query) : Option Bool := (decide q).orElse fun _ => Closure.solve q

theorem solve_exact {q : Query} {b : Bool} (hit : solve q = some b) :
    b = true ↔ AffineClauseVolume.Satisfiable q := by
  cases h : decide q with
  | none => exact Closure.solve_exact (by simpa [solve,h] using hit)
  | some ans =>
    have e : ans = b := by simpa [solve,h] using hit
    exact e ▸ decide_exact h

theorem solve_extends {q : Query} {b : Bool} (prior : Closure.solve q = some b) :
    solve q = some b := by
  cases h : decide q with
  | none => simpa [solve,h] using prior
  | some ans =>
    have e : ans = b := Bool.eq_iff_iff.mpr ((decide_exact h).trans (Closure.solve_exact prior).symm)
    simp [solve,h,e]

attribute [local irreducible] decide Closure.solve in
theorem solve_poly : ComputableInPolyTime solve encQuery (encOption B) := by
  have prog := optionElimWithInput (body := fun (_ : Query) b => some b) decide_poly
    Closure.solve_poly ((optionSome B).comp (snd encQuery B))
  exact prog.of_enc_eq (fun q => by unfold solve; cases decide q <;> rfl)

def solveCNF (f : CNF Nat) : Option Bool := solve (MinimumClause.ofCNF f)

theorem solveCNF_exact {f : CNF Nat} {b : Bool} (hit : solveCNF f = some b) :
    b = true ↔ f.Satisfiable :=
  (solve_exact hit).trans (exists_congr (MinimumClause.ofCNF_exact f))

theorem solveCNF_poly : ComputableInPolyTime solveCNF C (encOption B) :=
  solve_poly.comp MinimumClause.ofCNF_poly

end CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Implication
