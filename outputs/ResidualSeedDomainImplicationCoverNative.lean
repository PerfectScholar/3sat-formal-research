import ResidualSeedDomainImplicationCoverEntry
import ResidualSplitPathBinaryDomainNative
import ResidualProbeSharedSeedPairCoverEliminateBlockOrderNative

namespace CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.BinaryDomain.ImplicationCover

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.PinSummary.ExteriorScope
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch
open Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)
open TwoTerminal (Names outsideRows_poly)
open BranchAgreement (Lit)

set_option maxHeartbeats 650000

private abbrev N := encNat
private abbrev B := encBool
private abbrev L := encPair N B
private abbrev R := encList L
private abbrev C := encCNF
private abbrev K := encList N
private abbrev O := GuardImplicationTable.encOracle
private abbrev U := encPair O R
private abbrev F := encPair O C
private abbrev Z := encPair F L
private abbrev A := encList (encPair B L)
private abbrev J := encPair (encList (encPair (encPair N N) K)) K
private abbrev S := encPair (encPair C R) J
private abbrev E := encPair S C
private abbrev Q := encPair E L

private theorem base_poly : ComputableInPolyTime base C C :=
  filter (unary_le' (length_list L) (const 2))

theorem check_poly : ComputableInPolyTime (fun p : Oracle × Clause Nat =>
    ProjectedPins.Shared.check p.1 p.2) U B := by
  let args := encPair U L
  let outer := fst args L
  let both := (snd U L).comp outer
  let test := ProjectedPins.Shared.compatible_poly.comp
    ((outer.fst'.fst').prod (both.prod (snd args L)))
  have inner : ComputableInPolyTime (fun p : (Oracle × Clause Nat) × Lit =>
      p.1.2.all (ProjectedPins.Shared.compatible p.1.1 p.2)) args B :=
    allWithInput (fst U L).snd' test
  have all : ComputableInPolyTime (fun p : Oracle × Clause Nat =>
      p.2.all fun l => p.2.all (ProjectedPins.Shared.compatible p.1 l)) U B :=
    allWithInput (snd O R) inner
  exact bool_and' (bool_not.comp (fst O R).fst') all

theorem falsifiable_poly : ComputableInPolyTime (fun p : Oracle × Clause Nat => falsifiable p.1 p.2) U B := by
  have negate : ComputableInPolyTime (fun l : Lit => l.negate) L L :=
    (fst N B).prod (bool_not.comp (snd N B))
  exact check_poly.comp ((fst O R).prod ((map negate).comp (snd O R)))

theorem pending_poly : ComputableInPolyTime (fun p : Oracle × CNF Nat => pending p.1 p.2) F C := by
  let r := snd F R
  let wide := unary_lt' (const 2) ((length_list L).comp r)
  have live := falsifiable_poly.comp ((fst F R).fst'.prod r)
  exact filterWithInput (snd O C) (bool_and' wide live)

theorem forces_poly : ComputableInPolyTime (fun p : (Oracle × Lit) × Clause Nat =>
    forces p.1.1 p.1.2 p.2) (encPair (encPair O L) R) B := by
  let input := encPair (encPair O L) R
  let args := (fst input L).fst'
  exact anyWithInput (snd (encPair O L) R)
    (GuardImplicationTable.precedes_poly.comp (args.fst'.prod (args.snd'.prod (snd input L))))

private theorem paysAll_poly : ComputableInPolyTime (fun p : (Oracle × CNF Nat) × Lit =>
    paysAll p.1.1 p.1.2 p.2) Z B := by
  let data := fst F L
  let pins := cons' (snd F L) (const [])
  let live := check_poly.comp (data.fst'.prod pins)
  let q := fst Z R
  have all : ComputableInPolyTime (fun p : (Oracle × CNF Nat) × Lit =>
      p.1.2.all (forces p.1.1 p.2)) Z B :=
    allWithInput data.snd' (forces_poly.comp ((q.fst'.fst'.prod q.snd').prod (snd Z R)))
  exact bool_and' live all

private theorem choose_poly : ComputableInPolyTime (fun p : Oracle × CNF Nat × CNF Nat =>
    choose p.1 p.2.1 p.2.2) (encPair O (encPair C C)) (encOption R) := by
  let I := encPair O (encPair C C)
  let tail := snd O (encPair C C)
  let todo := tail.snd'
  let head := listHeadDWithInput todo (const (encOut := R) ([] : Clause Nat))
  let candidates := listAppend' head (GuardImplicationTable.vertices_poly.comp tail.fst')
  let point := fst I L
  let tests := paysAll_poly.comp ((point.fst'.prod point.snd'.snd').prod (snd I L))
  let found := findWithInput (test := fun (p : Oracle × CNF Nat × CNF Nat) l => paysAll p.1 p.2.2 l) candidates tests
  let package := optionMapWithInput (f := fun (_ : Oracle × CNF Nat × CNF Nat) l => [l])
    found (cons' (snd I L) (const []))
  exact ((listIsEmpty' R).comp todo).ite (const (some [])) package

attribute [local irreducible] choose pending GuardImplicationTable.build base ComputableInPolyTime in
theorem plan_poly : ComputableInPolyTime plan C (encOption C) := by
  let I := encPair C (encPair C O)
  let ahead := snd C (encPair C O)
  let o := ahead.snd'
  let todo := pending_poly.comp (o.prod (fst C (encPair C O)))
  let selected := choose_poly.comp (o.prod ((fst C (encPair C O)).prod todo))
  let units := map (cons' (id' (encIn := L)) (const []))
  have next := listAppend' (fst I R).snd'.fst' (units.comp (snd I R))
  have build := optionMapWithInput (f := fun (p : CNF Nat × CNF Nat × Oracle) pins =>
    p.2.1 ++ ProjectedPins.units pins) selected next
  exact (o.fst'.ite (const none) build).comp
    (id'.prod (base_poly.prod (GuardImplicationTable.build_poly.comp base_poly)))

private theorem hasSubclause_poly : ComputableInPolyTime (fun p : CNF Nat × Clause Nat =>
    hasSubclause p.1 p.2) (encPair C R) B := by
  let I := encPair C R
  let J := encPair I R
  let test := contains (fst J L).fst'.snd' (snd J L)
  have subset : ComputableInPolyTime (fun p : (CNF Nat × Clause Nat) × Clause Nat =>
      p.2.all p.1.2.contains) J B := allWithInput (snd I R) test
  exact anyWithInput (fst C R) subset

private theorem unmatched_poly : ComputableInPolyTime (fun p : CNF Nat × CNF Nat =>
    unmatched p.1 p.2) (encPair C C) C := by
  let input := encPair C C
  let r := snd input R
  let wide := unary_lt' (const 2) ((length_list L).comp r)
  let redundant := hasSubclause_poly.comp ((fst input R).fst'.prod r)
  exact filterWithInput (snd C C) (bool_and' wide (bool_not.comp redundant))

attribute [local irreducible] unmatched base ComputableInPolyTime in
theorem cheapPlan_poly : ComputableInPolyTime cheapPlan C (encOption C) := by
  let input := encPair C C
  let left := snd C C
  let head := listHeadDWithInput left (const (encOut := R) ([] : Clause Nat))
  let item := encPair input L
  let hit := contains (snd item R) (fst item R).snd'
  have all : ComputableInPolyTime (fun p : (CNF Nat × CNF Nat) × Lit =>
      p.1.2.all (·.contains p.2)) item B := allWithInput (fst input L).snd' hit
  let l := findWithInput (test := fun (p : CNF Nat × CNF Nat) l => p.2.all (·.contains l)) head all
  let unit := cons' (snd input L) (const [])
  let emit := optionMapWithInput (f := fun (p : CNF Nat × CNF Nat) l => [l] :: p.1)
    l (cons' unit (fst input L).fst')
  have answer := ((listIsEmpty' R).comp left).ite ((optionSome C).comp (fst C C)) emit
  exact answer.comp (base_poly.prod (unmatched_poly.comp (base_poly.prod id')))

private theorem unitClash_poly : ComputableInPolyTime unitClash C B := by
  let r := snd C R
  let l := listHeadDWithInput r (const (encOut := L) (0,false))
  let opposite := l.fst'.prod (bool_not.comp l.snd')
  let one := beq ((length_list L).comp r) (const 1)
  exact anyWithInput id' (bool_and' one (contains (fst C R) (cons' opposite (const []))))

private theorem scope_poly : ComputableInPolyTime (fun p : CNF Nat × Clause Nat =>
    decode p.1 (fun v => p.2.contains (v,true))) (encPair C R) K := by
  let data := fst (encPair C R) N
  let name := snd (encPair C R) N
  let picked := (binary_mul' (const 3) name).prod (const (encOut := B) true)
  exact filterWithInput (test := fun (p : CNF Nat × Clause Nat) v => p.2.contains (present v true))
    ((CNF.computableInPolyTime_distinctVars N).comp (fst C R)) (contains data.snd' picked)

attribute [local irreducible] TwoSAT.chosenLiterals decode passes ComputableInPolyTime in
private theorem pickScope_poly : ComputableInPolyTime (fun p : (CNF Nat × Lit) × CNF Nat =>
    pickScope p.1.1 p.1.2 p.2) (encPair (encPair C L) C) (encOption K) := by
  let H := encPair C L
  let data := fst H C
  let model := TwoSAT.computableInPolyTime_chosenLiterals.comp (snd H C)
  let scope := scope_poly.comp (data.fst'.prod model)
  let inputs := encPair H K
  let hs := fst H K
  let d := snd H K
  let check := bool_and' (contains d hs.snd'.fst') (passes_poly.comp (hs.fst'.prod d))
  have pack : ComputableInPolyTime (fun p : (CNF Nat × Lit) × Names =>
      if p.2.contains p.1.2.1 && passes p.1.1 p.2 then some p.2 else none) inputs (encOption K) :=
    check.ite ((optionSome K).comp d) (const none)
  exact pack.comp (data.prod scope)

private theorem seededFormula_poly : ComputableInPolyTime (fun p : (SeedBoundary.Context × CNF Nat) × Lit =>
    seededFormula p.1.1 p.1.2 p.2) Q C :=
  BinaryDomain.condition_poly.comp ((fst E L).snd'.prod
    (BranchAgreement.close_poly.comp ((fst E L).fst'.prod (snd E L))))

attribute [local irreducible] pickScope ComputableInPolyTime in
private theorem pickFrom_poly : ComputableInPolyTime (fun p : (CNF Nat × Lit) × Option (CNF Nat) =>
    pickFrom p.1.1 p.1.2 p.2) (encPair (encPair C L) (encOption C)) (encOption K) := by
  let H := encPair C L
  let I := encPair H (encOption C)
  let q := fst I C
  let pick := pickScope_poly.comp (q.fst'.prod (snd I C))
  refine (optionElimWithInput (body := fun (p : (CNF Nat × Lit) × Option (CNF Nat)) b =>
    pickScope p.1.1 p.1.2 b) (snd H (encOption C)) (const none) pick).of_enc_eq ?_
  intro p
  cases p.2 <;> simp [pickFrom]

attribute [local irreducible] cheapPlan plan seededFormula pickFrom ComputableInPolyTime in
theorem trySeed_poly : ComputableInPolyTime (fun p : (SeedBoundary.Context × CNF Nat) × Lit =>
    trySeed p.1.1 p.1.2 p.2) Q (encOption K) := by
  let q := fst Q C
  let seed := q.fst'.fst'.fst'.fst'.prod q.snd'
  let src := snd Q C
  let I := encPair Q C
  let quick := pickFrom_poly.comp (seed.prod (cheapPlan_poly.comp src))
  let other := pickFrom_poly.comp (seed.prod (plan_poly.comp src))
  let keep := (optionSome K).comp (snd I K)
  let fallback := optionElimWithInput (body := fun (_ : ((SeedBoundary.Context × CNF Nat) × Lit) × CNF Nat) b =>
    some b) quick other keep
  let run := (unitClash_poly.comp src).ite (const none) fallback
  refine (run.comp (id'.prod seededFormula_poly)).of_enc_eq ?_
  intro p
  cases no : unitClash (seededFormula p.1.1 p.1.2 p.2) <;>
  cases h : pickFrom p.1.1.1.1 p.2 (cheapPlan (seededFormula p.1.1 p.1.2 p.2)) <;>
    simp [trySeed,Function.comp_apply,no,h]

attribute [local irreducible] trySeed SeedBoundary.setup compile ComputableInPolyTime in
theorem first_poly : ComputableInPolyTime first C (encOption K) :=
  (findSome_poly (offer := fun (p : SeedBoundary.Context × CNF Nat) l => trySeed p.1 p.2 l)
    (fst S C).fst'.snd' trySeed_poly).comp
    (SeedBoundary.setup_poly.prod BinaryDomain.compile_poly)

theorem erase_poly : ComputableInPolyTime erase C C :=
  outsideRows_poly.comp (id'.prod (optionGetDWithInput first_poly (const [])))

private theorem retry_poly : ComputableInPolyTime retry C (encOption B) :=
  optionElimWithInput (body := fun (_ : CNF Nat) b => some b) (BranchAgreement.attempt_poly.comp erase_poly)
    BinaryDomain.attempt_poly ((optionSome B).comp (snd C B))

theorem attempt_poly : ComputableInPolyTime attempt C (encOption B) :=
  optionElimWithInput (body := fun (_ : CNF Nat) b => some b) BranchAgreement.attempt_poly
    retry_poly ((optionSome B).comp (snd C B))

end CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.BinaryDomain.ImplicationCover
