import ResidualAffineBoundarySyndromeRepair
import ResidualAffineBoundarySyndromeNative
import ResidualBinaryTorsoPathActual
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv

namespace CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded.Boundary.Cover.Raw.Discovery.Partial.Syndrome.Repair

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineRows (Eqn Equations encEqn encSystem)
open AffineClauseVolume (Satisfiable)
open CanonicalResidual.BinaryTorsoPath.Mixed (orElse_poly)

set_option maxHeartbeats 1300000

private abbrev N := encNat
private abbrev K := encList N
private abbrev B := encBool
private abbrev E := encEqn
private abbrev G := encSystem
private abbrev C := encCNF
private abbrev R := BatchBinary.encRow
private abbrev L := BatchBinary.encLit
private abbrev Q := encPair G C
private abbrev Qs := encList Q
private abbrev P := encPair G Qs
private abbrev V := encPair G G
private abbrev O := encOption B

theorem liveDenial_poly : ComputableInPolyTime (fun p : Equations × Clause Nat => liveDenial p.1 p.2)
    (encPair G R) B :=
  XORSAT.computableInPolyTime_solve.comp
    (listAppend' (AffineClauseVolume.deny_poly.comp (snd G R)) (fst G R))

attribute [local irreducible] liveDenial in
theorem liveNames_poly : ComputableInPolyTime liveNames Q K := by
  let row := snd Q R
  have keep : ComputableInPolyTime (fun p : State => p.2.filter (liveDenial p.1)) Q C :=
    filterWithInput (test := fun (p : State) c => liveDenial p.1 c) (snd G C)
      (liveDenial_poly.comp ((fst Q R).fst'.prod row))
  exact flatMapWithInput (f := fun (_ : State) c => c.map Prod.fst) keep
    ((map (fst N B)).comp row)

theorem directions_poly : ComputableInPolyTime directions Q G :=
  listAppend' (Adaptive.Orbit.kernel_poly.comp (fst G C))
    (AffineTriangularPivots.cold_poly.comp liveNames_poly)

theorem family_poly : ComputableInPolyTime family Qs G :=
  flatMapWithInput (f := fun (_ : List State) p => directions p) id' (directions_poly.comp (snd Qs Q))

private theorem tagValue_poly : ComputableInPolyTime tagValue N N :=
  binary_mul' (const 2) id'

private theorem tagDirection_poly : ComputableInPolyTime tagDirection N N :=
  binary_add' tagValue_poly (const 1)

private theorem tagRow_poly {tag : Nat → Nat} (poly : ComputableInPolyTime tag N N) :
    ComputableInPolyTime (tagRow tag) E E := by
  have input : ComputableInPolyTime (fun e : Eqn => e.vars) E K := by fun_prop
  have rhs : ComputableInPolyTime (fun e : Eqn => e.rhs) E B := by fun_prop
  exact (((map poly).comp input).prod rhs).of_enc_eq (fun _ => rfl)

private theorem correctRow_poly : ComputableInPolyTime correctRow E E := by
  have input : ComputableInPolyTime (fun e : Eqn => e.vars) E K := by fun_prop
  have rhs : ComputableInPolyTime (fun e : Eqn => e.rhs) E B := by fun_prop
  let names := listAppend' ((map tagValue_poly).comp input) ((map tagDirection_poly).comp input)
  exact (names.prod rhs).of_enc_eq (fun _ => rfl)

theorem twoCopies_poly : ComputableInPolyTime (fun p : Equations × Equations => twoCopies p.1 p.2) V G :=
  listAppend' ((map correctRow_poly).comp (fst G G)) ((map (tagRow_poly tagDirection_poly)).comp (snd G G))

theorem hidden_poly : ComputableInPolyTime (fun p : Equations × Equations => hidden p.1 p.2) V K :=
  (map tagDirection_poly).comp (AffineRows.labels_poly.comp (listAppend' (fst G G) (snd G G)))

attribute [local irreducible] twoCopies hidden AffineRows.project in
theorem relax_poly : ComputableInPolyTime (fun p : Equations × Equations => relax p.1 p.2) V G := by
  have decode : ComputableInPolyTime (fun v : Nat => v/2) N N := binary_div' id' (const 2)
  exact (map (tagRow_poly decode)).comp (AffineRows.project_poly.comp (twoCopies_poly.prod hidden_poly))

attribute [local irreducible] family relax AffineRelativeBasis.select mergeBoards in
theorem reduce_poly : ComputableInPolyTime reduce P P := by
  let localStates := snd G Qs
  let relaxed := relax_poly.comp ((fst G Qs).prod (family_poly.comp localStates))
  exact (AffineRelativeBasis.select_poly.comp ((mergeBoards_poly.comp localStates).prod relaxed)).prod localStates

attribute [local irreducible] reduce inspect in
theorem tryPlan_poly (cap : Nat) : ComputableInPolyTime (tryPlan cap) P O := by
  let len := (length_list E).comp (fst G Qs)
  let compare := unary_lt' (len.comp reduce_poly) len
  exact (compare.ite ((inspect_poly cap).comp reduce_poly) (const none)).of_enc_eq
    (fun _ => by simp only [tryPlan,Function.comp_apply,decide_eq_true_eq])

theorem tryDirect_poly (cap : Nat) : ComputableInPolyTime (tryDirect cap) Q O :=
  (tryPlan_poly cap).comp (makePlan_poly.comp trim_poly)

def solveCNF (cap : Nat) (f : CNF Nat) : Option Bool :=
  let q := closure f
  (tryDirect cap q).orElse fun _ => choose cap (f,q)

theorem solveCNF_exact {cap : Nat} {f : CNF Nat} {b : Bool} (got : solveCNF cap f = some b) :
    b = true ↔ f.Satisfiable := by
  unfold solveCNF at got
  cases h : tryDirect cap (closure f) with
  | none =>
    exact Syndrome.solveCNF_exact (by simpa only [h,Option.orElse_none,Syndrome.solveCNF] using got)
  | some a =>
    have same : a = b := by simpa only [h,Option.orElse_some,Option.some.injEq] using got
    exact same ▸ ((tryDirect_exact h).trans (closure_sat f))

theorem solveCNF_retains {cap : Nat} {f : CNF Nat} {b : Bool} (old : Syndrome.solveCNF cap f = some b) :
    solveCNF cap f = some b := by
  unfold solveCNF
  cases h : tryDirect cap (closure f) with
  | none => simpa only [h,Option.orElse_none,Syndrome.solveCNF] using old
  | some a =>
    have same : a = b := Bool.eq_iff_iff.mpr
      (((tryDirect_exact h).trans (closure_sat f)).trans (Syndrome.solveCNF_exact old).symm)
    simp [h,same]

attribute [local irreducible] tryDirect choose closure direct decideClosed in
theorem solveCNF_poly (cap : Nat) : ComputableInPolyTime (solveCNF cap) C O := by
  have fallback : ComputableInPolyTime (choose cap) (encPair C Q) O := by
    unfold choose
    exact orElse_poly ((direct_poly cap).comp (snd C Q)) decideClosed_poly
  exact (orElse_poly ((tryDirect_poly cap).comp (snd C Q)) fallback).comp (id'.prod closure_poly)

end CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded.Boundary.Cover.Raw.Discovery.Partial.Syndrome.Repair
