import ResidualAffineBoundarySyndromeChartsBridge
import ResidualBinaryTorsoPathActual

namespace CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded.Boundary.Cover.Raw.Discovery.Partial.Syndrome.Repair.Charts

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineRows (Eqn Equations encEqn encSystem)
open CanonicalResidual.BinaryTorsoPath.Mixed (orElse_poly)
open BinaryTorsoPath.TwoCut.ScopedFlips (Scope tabulate scopeAt row equation normals normals_poly)

set_option maxHeartbeats 1400000

private abbrev N := encNat
private abbrev B := encBool
private abbrev K := encList N
private abbrev G := encSystem
private abbrev E := encEqn
private abbrev C := encCNF
private abbrev R := BatchBinary.encRow
private abbrev L := BatchBinary.encLit
private abbrev W := encPair B (encPair B B)
private abbrev H := encPair (encPair B B) (encPair B B)
private abbrev T := encPair H H
private abbrev Sc := encPair N (encPair N N)
private abbrev Ss := encList Sc
private abbrev Q := encPair G C
private abbrev Qs := encList Q
private abbrev P := encPair G Qs
private abbrev O := encOption B
private abbrev Frame := encPair Q Sc
private abbrev Test := encPair (encPair G Sc) R

private theorem reads_poly : ComputableInPolyTime reads Sc K := by
  let a := fst N (encPair N N)
  let rest := snd N (encPair N N)
  exact cons' a (cons' rest.fst' (cons' rest.snd' (const [])))

private theorem rowNames_poly : ComputableInPolyTime rowNames R K :=
  map (fst N B)

theorem determines_poly : ComputableInPolyTime
    (fun p : (Equations × Scope) × Clause Nat => determines p.1.1 p.1.2 p.2) Test B := by
  let pre := fst (encPair G Sc) R
  let known := listAppend' (Adaptive.Orbit.kernel_poly.comp pre.fst')
    (AffineTriangularPivots.cold_poly.comp (reads_poly.comp pre.snd'))
  let wanted := AffineTriangularPivots.cold_poly.comp (rowNames_poly.comp (snd (encPair G Sc) R))
  exact SignedCoverStream.implies_poly.comp (known.prod wanted)

attribute [local irreducible] determines in
theorem group_poly : ComputableInPolyTime (fun p : State × Scope => group p.1 p.2) Frame C := by
  let q := fst Frame R
  exact filterWithInput (test := fun (p : State × Scope) c => determines p.1.1 p.2 c)
    (fst Q Sc).snd' (determines_poly.comp ((q.fst'.fst'.prod q.snd').prod (snd Frame R)))

private theorem scopeAt_poly : ComputableInPolyTime scopeAt R Sc := by
  have slot (i : Nat) : ComputableInPolyTime (fun r : Clause Nat => r.getD i (0,false)) R L :=
    (listGetDWithInput id' (const i) (0,false)).of_enc_eq
      (fun r => congrArg L (List.getD_eq_getElem?_getD (l := r)).symm)
  exact (slot 0).fst'.prod ((slot 1).fst'.prod (slot 2).fst')

private theorem short_poly : ComputableInPolyTime small R B :=
  unary_le' (length_list L) (const (encOut := encUnary) 3)

theorem scopes_poly : ComputableInPolyTime scopes Q Ss := by
  have keep : ComputableInPolyTime (fun p : State => p.2.filter small) Q C :=
    filterWithInput (test := fun (_ : State) c => small c) (snd G C) (short_poly.comp (snd Q R))
  exact (AutarkyProfile.dedup_poly Sc).comp ((map (scopeAt_poly.comp Adaptive.Orbit.padRow_poly)).comp keep)

attribute [local irreducible] scopes determines in
theorem uncovered_poly : ComputableInPolyTime uncovered Q C := by
  let outer := encPair Q R
  let ps := fst Q R
  let cust := fst outer Sc
  let input := (cust.fst'.fst'.prod (snd outer Sc)).prod cust.snd'
  have found : ComputableInPolyTime (fun p : State × Clause Nat => (scopes p.1).any
      fun s => determines p.1.1 s p.2) outer B :=
    anyWithInput (test := fun (p : State × Clause Nat) (s : Scope) => determines p.1.1 s p.2)
      (scopes_poly.comp ps) (determines_poly.comp input)
  exact filterWithInput (test := fun (p : State) c => !((scopes p).any fun s => determines p.1 s c))
    (snd G C) (bool_not.comp found)

private theorem row_poly (w : Observation) : ComputableInPolyTime (fun s => row s w) Sc R := by
  let a := fst N (encPair N N)
  let rest := snd N (encPair N N)
  exact cons' (a.prod (const (!w.1))) (cons' (rest.fst'.prod (const (!w.2.1)))
    (cons' (rest.snd'.prod (const (!w.2.2))) (const [])))

private theorem groupedCell_poly (w : Observation) : ComputableInPolyTime
    (fun p : State × Scope => p.1.2.any fun c => AffineClauseVolume.compatibleDenials (p.1.1,(row p.2 w,c)))
    Frame B := by
  let ctx := fst Frame R
  let r := (row_poly w).comp ctx.snd'
  let x := AffineClauseVolume.deny_poly.comp r
  let y := AffineClauseVolume.deny_poly.comp (snd Frame R)
  let f := ctx.fst'.fst'
  exact anyWithInput (test := fun (p : State × Scope) c =>
    AffineClauseVolume.compatibleDenials (p.1.1,(row p.2 w,c))) (fst Q Sc).snd'
    (XORSAT.computableInPolyTime_solve.comp (listAppend' (listAppend' x y) f))

attribute [local irreducible] group AffineClauseVolume.compatibleDenials in
theorem chart_poly : ComputableInPolyTime (fun p : State × Scope => chart p.1 p.2) Frame T := by
  let onGroup := (((groupedCell_poly (false,false,false)).prod (groupedCell_poly (false,false,true))).prod
    ((groupedCell_poly (false,true,false)).prod (groupedCell_poly (false,true,true)))).prod
    (((groupedCell_poly (true,false,false)).prod (groupedCell_poly (true,false,true))).prod
      ((groupedCell_poly (true,true,false)).prod (groupedCell_poly (true,true,true))))
  let packed := ((fst Q Sc).fst'.prod group_poly).prod (snd Q Sc)
  exact (onGroup.comp packed).of_enc_eq
    (fun p => by simp only [chart,cell,tabulate,Function.comp_apply])

private theorem equation_poly : ComputableInPolyTime (fun p : Scope × Observation => equation p.1 p.2) (encPair Sc W) E := by
  let sc := fst Sc W
  let mask := snd Sc W
  let empty := const ([] : List Nat) (encIn := encPair Sc W) (encOut := K)
  let xs := mask.fst'.ite (cons' sc.fst' empty) empty
  let ys := mask.snd'.fst'.ite (cons' sc.snd'.fst' empty) empty
  let zs := mask.snd'.snd'.ite (cons' sc.snd'.snd' empty) empty
  exact (((listAppend' (listAppend' xs ys) zs).prod (const false))).of_enc_eq (fun _ => rfl)

attribute [local irreducible] chart in
theorem chartRows_poly :
    ComputableInPolyTime (fun p : State × Scope => chartRows p.1 p.2) Frame G := by
  let bag := normals_poly.comp chart_poly
  let arg := (fst Frame W).snd'.prod (snd Frame W)
  exact mapWithInput (f := fun (p : State × Scope) d => equation p.2 d) bag (equation_poly.comp arg)

attribute [local irreducible] scopes chartRows Repair.directions in
theorem directions_poly : ComputableInPolyTime directions Q G := by
  let fixed := Repair.directions_poly.comp ((fst G C).prod uncovered_poly)
  let observed := flatMapWithInput (f := chartRows) scopes_poly chartRows_poly
  exact listAppend' fixed observed

theorem family_poly : ComputableInPolyTime family Qs G :=
  flatMapWithInput (f := fun (_ : List State) p => directions p) id' (directions_poly.comp (snd Qs Q))

attribute [local irreducible] family relax AffineRelativeBasis.select mergeBoards in
theorem reduce_poly : ComputableInPolyTime reduce P P := by
  let localStates := snd G Qs
  let relaxed := Repair.relax_poly.comp ((fst G Qs).prod (family_poly.comp localStates))
  exact (AffineRelativeBasis.select_poly.comp ((mergeBoards_poly.comp localStates).prod relaxed)).prod localStates

attribute [local irreducible] reduce inspect in
theorem tryPlan_poly (cap : Nat) : ComputableInPolyTime (tryPlan cap) P O := by
  let len := (length_list E).comp (fst G Qs)
  let compare := unary_lt' (len.comp reduce_poly) len
  exact (compare.ite ((inspect_poly cap).comp reduce_poly) (const none)).of_enc_eq
    (fun _ => by simp only [tryPlan,Function.comp_apply,decide_eq_true_eq])

theorem tryDirect_poly (cap : Nat) : ComputableInPolyTime (tryDirect cap) Q O :=
  (tryPlan_poly cap).comp (makePlan_poly.comp trim_poly)

def choose (cap : Nat) (p : CNF Nat × State) : Option Bool :=
  (tryDirect cap p.2).orElse fun _ =>
    (Repair.tryDirect cap p.2).orElse fun _ => Syndrome.choose cap p

def solveCNF (cap : Nat) (f : CNF Nat) : Option Bool := choose cap (f,closure f)

theorem solveCNF_exact {cap : Nat} {f : CNF Nat} {b : Bool} (got : solveCNF cap f = some b) :
    b = true ↔ f.Satisfiable := by
  unfold solveCNF choose at got
  cases h : tryDirect cap (closure f) with
  | none =>
    exact Repair.solveCNF_exact (by simpa only [h,Option.orElse_none,Repair.solveCNF] using got)
  | some a =>
    have same : a = b := by simpa only [h,Option.orElse_some,Option.some.injEq] using got
    exact same ▸ ((tryDirect_exact h).trans (closure_sat f))

theorem solveCNF_retains {cap : Nat} {f : CNF Nat} {b : Bool} (old : Repair.solveCNF cap f = some b) :
    solveCNF cap f = some b := by
  unfold solveCNF choose
  cases h : tryDirect cap (closure f) with
  | none => simpa only [h,Option.orElse_none,Repair.solveCNF] using old
  | some a =>
    have same : a = b := Bool.eq_iff_iff.mpr
      (((tryDirect_exact h).trans (closure_sat f)).trans (Repair.solveCNF_exact old).symm)
    simp [same]

attribute [local irreducible] tryDirect Repair.tryDirect Syndrome.choose
  direct decideClosed closure in
theorem solveCNF_poly (cap : Nat) : ComputableInPolyTime (solveCNF cap) C O := by
  have older : ComputableInPolyTime (Syndrome.choose cap) (encPair C Q) O := by
    unfold Syndrome.choose
    exact orElse_poly ((direct_poly cap).comp (snd C Q)) decideClosed_poly
  have withRepair := orElse_poly ((Repair.tryDirect_poly cap).comp (snd C Q)) older
  exact (orElse_poly ((tryDirect_poly cap).comp (snd C Q)) withRepair).comp (id'.prod closure_poly)

end CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded.Boundary.Cover.Raw.Discovery.Partial.Syndrome.Repair.Charts
