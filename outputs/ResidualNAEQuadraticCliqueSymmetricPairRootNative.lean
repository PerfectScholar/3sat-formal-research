import ResidualNAEQuadraticCliqueSymmetricPairRootSplit

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.RootDebit

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Cslib.LinearAlgebra
open scoped LinearSystemInput LinearSolveResult
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover
open ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.IncidentEquality.Batch
  (aliases_poly lookup lookup_poly)
open Iteration (Feasible)

set_option maxHeartbeats 2900000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev U := encUnary
private abbrev I := encIntBin
private abbrev B := encBool
private abbrev O := encOption I
private abbrev K := encKey
private abbrev Ks := encList K
private abbrev Kss := encList Ks
private abbrev Ws := encList encCoupling
private abbrev Q := encPair K K
private abbrev C := encPair Ws Ks
private abbrev P := encPair K Ks
private abbrev S := encPair Ws P
private abbrev R := encPair C K
private abbrev Data := List Coupling × List Key
private abbrev Stage := List Coupling × (Key × List Key)
private abbrev Ts := SignedInteraction.encRows
private abbrev TermCode := encPair K (encPair N (encPair N (encPair N N)))
private abbrev E := encEnergy

private theorem bias_poly : ComputableInPolyTime (fun p : List Coupling × (Key × Key) =>
    bias p.1 p.2.1 p.2.2) (encPair Ws Q) I :=
  intBin_sub' parallel_poly crossed_poly

private theorem matrix_debit_poly : ComputableInPolyTime
    (fun p : Stage => matrixDebit p.1 p.2.1 p.2.2) S O := by
  let Rs := encList encRat
  have sol : ComputableInPolyTime LinearSolveResult.solution LinearSolveResult.enc (encOption Rs) := by
    fun_prop
  let run := sol.comp (ratSolve_computableInPolyTime.comp MatrixGuard.system_poly)
  let tail := MatrixGuard.check_poly.comp ((fst Ws P).prod (snd Ws P).snd')
  let amount := rat_floor.comp (listGetDWithInput (snd S Rs) (const (encOut := U) 0) (0 : ℚ))
  let someAmount := optionMapWithInput (f := fun (_ : Stage) x => (x.getD 0 0).floor) run amount
  exact tail.ite someAmount (const none)

private theorem root_term_poly : ComputableInPolyTime
    (fun p : (List Coupling × Key) × Key => rootTerm p.1.1 p.1.2 p.2)
    (encPair (encPair Ws K) K) TermCode := by
  let src := fst (encPair Ws K) K
  let q := snd (encPair Ws K) K
  let weight := binary_mul' (const 2) (intBin_natAbs.comp
    (bias_poly.comp (src.fst'.prod (src.snd'.prod q))))
  exact (q.fst'.prod q.fst').prod (weight.prod ((const 0).prod ((const 0).prod (const 0))))

private theorem cut_debit_poly : ComputableInPolyTime
    (fun p : Stage => cutDebit p.1 p.2.1 p.2.2) S O := by
  let tail := (fst Ws P).prod (snd Ws P).snd'
  let ps := (snd Ws P).snd'
  let ctx := fst S K
  let next := snd S K
  let term := root_term_poly.comp ((ctx.fst'.prod ctx.snd'.fst').prod next)
  let links := mapWithInput (f := fun (p : Stage) q => rootTerm p.1 p.2.1 q) ps term
  let rows := listAppend' (terms_poly.comp tail) links
  let base := intBin_natCast.comp (baseline_poly.comp rows)
  let least := intBin_natCast.comp (SignedInteraction.prepared_price_poly.comp rows)
  exact (support_check_poly.comp tail).ite ((optionSome I).comp (intBin_sub' base least)) (const none)

private theorem best_poly : ComputableInPolyTime (fun p : Option Int × Option Int => best p.1 p.2)
    (encPair O O) O := by
  let C := encPair O O
  let D := encPair C I
  let x := (fst D I).snd'
  let y := snd D I
  have least : ComputableInPolyTime (fun q : ((Option Int × Option Int) × Int) × Int => min q.1.2 q.2)
      (encPair D I) I := ((intBin_le' x y).ite x y).of_enc_eq (fun p => by simp [min_def])
  let next := optionElimWithInput (body := fun (q : (Option Int × Option Int) × Int) y => some (min q.2 y))
    (fst C I).snd' ((optionSome I).comp (snd C I)) ((optionSome I).comp least)
  have basic := optionElimWithInput (body := fun (p : Option Int × Option Int) x =>
    p.2.elim (some x) (fun y => some (min x y))) (fst O O) (snd O O) next
  exact basic.of_enc_eq (fun p => by cases p.1 <;> cases p.2 <;> rfl)

theorem debit_poly : ComputableInPolyTime (fun p : Stage => debit p.1 p.2.1 p.2.2) S O :=
  best_poly.comp (matrix_debit_poly.prod cut_debit_poly)

private theorem graph_poly : ComputableInPolyTime (fun p : Data => graph p.1 p.2) C Ks := by
  let x := snd C Q
  let es := (fst C Q).fst'
  let coeff := bias_poly.comp (es.prod x)
  let test := bool_not.comp (beq coeff (const 0))
  let edges := filterWithInput (test := fun (p : Data) (pq : Key × Key) => bias p.1 pq.1 pq.2 != 0)
    ((pairs_poly K).comp (snd Ws Ks)) test
  let project := (fst K K).fst'.prod (snd K K).fst'
  exact (map project).comp edges

theorem branches_poly : ComputableInPolyTime (fun p : Data => branches p.1 p.2) C Kss := by
  let table := aliases_poly.comp graph_poly
  let L := encPair Ks Ks
  let l := fst L K
  let p := snd L K
  let label := lookup_poly.comp (l.snd'.prod p.fst')
  let ls := mapWithInput (f := fun (p : List Key × List (Nat × Nat)) (q : Key) => lookup p.2 q.1)
    (fst Ks Ks) label
  let ctx := fst (encPair L N) N
  let seen := eraseDupsByWithInput (r := fun (_ : List Key × List (Nat × Nat)) x y => x == y)
    ls (beq ctx.snd' (snd (encPair L N) N))
  let row := fst (encPair L N) K
  let val := lookup_poly.comp (row.fst'.snd'.prod (snd (encPair L N) K).fst')
  let block := filterWithInput (test := fun (p : (List Key × List (Nat × Nat)) × Nat) (q : Key) =>
    lookup p.1.2 q.1 == p.2) (fst L N).fst' (beq val row.snd')
  let split := mapWithInput (f := fun (p : List Key × List (Nat × Nat)) key => blockFor p.1 p.2 key) seen block
  exact split.comp ((snd Ws Ks).prod table)

theorem erase_poly : ComputableInPolyTime (fun p : List Key × Key => p.1.erase p.2)
    (encPair Ks K) Ks := by
  let I := encPair Ks K
  let J := encPair K U
  let job := fst I J
  let loc := snd I J
  let indices := (zipIdx K).comp (fst Ks K)
  let found := findWithInput (test := fun (p : List Key × Key) (q : Key × Nat) => q.1 == p.2)
    indices (beq loc.fst' job.snd')
  let rest := listAppend' (listTakeWithInput job.fst' loc.snd')
    (listDropWithInput job.fst' (unary_add' loc.snd' (const 1)))
  refine (optionElimWithInput (body := fun p q => p.1.take q.2 ++ p.1.drop (q.2+1))
    found (fst Ks K) rest).of_enc_eq ?_
  intro p
  simp only [Function.comp_def]
  rw [List.erase_eq_eraseIdx,List.idxOf?,List.findIdx?_eq_fst_find?_zipIdx]
  cases p.1.zipIdx.find? (fun q => q.1 == p.2) with
  | none => rfl
  | some loc => simp only [Option.elim_some,Option.map_some,List.eraseIdx_eq_take_drop_succ]

private theorem penalty_poly : ComputableInPolyTime (fun p : List Coupling × Key => penalty p.1 p.2)
    (encPair Ws K) I :=
  intBin_mul' (const (-2)) lock_poly

private theorem accept_root_poly : ComputableInPolyTime (fun p : Data × Key =>
    acceptRoot p.1.1 p.1.2 p.2) R B := by
  let src := fst C K
  let p := snd C K
  let rest := erase_poly.comp (src.snd'.prod p)
  let blocks := branches_poly.comp (src.fst'.prod rest)
  let ctx := fst R Ks
  let ds := mapWithInput (f := fun (p : Data × Key) qs => debit p.1.1 p.2 qs) blocks
    (debit_poly.comp (ctx.fst'.fst'.prod (ctx.snd'.prod (snd R Ks))))
  let opts := encList O
  let here := snd opts O
  let all := allWithInput (test := fun (_ : List (Option Int)) x => x.isSome) (id' (encIn := opts))
    (optionIsSome here)
  let amount := optionGetDWithInput (id' (encIn := O)) (const 0)
  let total := intBin_sum.comp ((map amount).comp ds)
  let cap := penalty_poly.comp (src.fst'.prod p)
  exact bool_and' (all.comp ds) (intBin_le' total cap)

theorem symmetric_bias_poly : ComputableInPolyTime (fun p : Data => symmetricBias p.1 p.2) C B := by
  let base := fst (encPair C K) K
  let es := base.fst'.fst'
  let p := base.snd'
  let q := snd (encPair C K) K
  let pq := bias_poly.comp (es.prod (p.prod q))
  let qp := bias_poly.comp (es.prod (q.prod p))
  let inner := allWithInput (test := fun (p : Data × Key) q => bias p.1.1 p.2 q == bias p.1.1 q p.2)
    (fst C K).snd' (beq pq qp)
  exact allWithInput (test := fun (p : Data) q => p.2.all (fun r => bias p.1 q r == bias p.1 r q))
    (snd Ws Ks) inner

theorem root_check_poly : ComputableInPolyTime (fun p : Data => rootCheck p.1 p.2) C B :=
  bool_and' symmetric_bias_poly (anyWithInput (test := fun (p : Data) q => acceptRoot p.1 p.2 q)
    (snd Ws Ks) accept_root_poly)

theorem recognize_by_root_poly : ComputableInPolyTime recognizeByRoot E (encOption E) :=
  recognize_with_poly (bool_or' MatrixGuard.combined_check_poly root_check_poly)

def retractByRoot (e : Energy) : Energy := (recognizeByRoot e).getD e

theorem retract_by_root_exact (e : Energy) : Feasible (retractByRoot e) ↔ Feasible e := by
  cases hit : recognizeByRoot e with
  | none => simp only [retractByRoot,hit,Option.getD_none]
  | some q => simpa only [retractByRoot,hit,Option.getD_some] using recognize_by_root_exact hit

theorem retract_by_root_poly : ComputableInPolyTime retractByRoot E E := by
  have route := optionElimWithInput (body := fun (_ : Energy) q => q) recognize_by_root_poly
    (id' (encIn := E)) (snd E E)
  exact route.of_enc_eq (fun e => by cases hit : recognizeByRoot e <;> simp [retractByRoot,hit])

#print axioms debit_poly
#print axioms root_check_poly
#print axioms recognize_by_root_poly
#print axioms retract_by_root_exact
#print axioms retract_by_root_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.RootDebit
