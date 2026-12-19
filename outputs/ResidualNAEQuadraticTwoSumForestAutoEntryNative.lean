import ResidualNAEQuadraticTwoSumForestBuildNative
import ResidualNAEQuadraticTwoSumForestDiscoverNative
import ResidualNAEQuadraticTwoSumForestEntryNative
import ResidualNAEQuadraticTwoSumSparseEntryNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.ClassCounts.TwoSum.Forest

open Cslib Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 1050000
set_option maxRecDepth 15700
attribute [local irreducible] ComputableInPolyTime

private abbrev K := Match.keyCode
private abbrev Ks := Match.rosterCode
private abbrev W := Match.rowsCode
private abbrev L := Match.layoutCode
private abbrev I := encIntBin
private abbrev E := encEnergy
private abbrev O := encOption encBool
private abbrev P := programCode
private abbrev D := Match.sourceCode
private abbrev R := encPair L Ks
private abbrev T := encPair D I
private abbrev Subject := List Coupling × List Key
private abbrev Found := (Subject × Int) × Recovered
private abbrev FoundCode := encPair T R

private theorem opcode_keys_poly : ComputableInPolyTime (List.filterMap (id : Option Key → Option Key)) P Ks := by
  have one := optionElimWithInput (body := fun (_ : Program × Option Key) (k : Key) => [k])
    (snd P commandCode) (const []) (cons' (snd (encPair P commandCode) K) (const []))
  have every := flatMapWithInput (f := fun (_ : Program) (cmd : Option Key) => cmd.elim [] (·::[])) id' one
  refine every.of_enc_eq ?_
  intro code
  apply congrArg Ks
  rw [List.filterMap_eq_flatMap_toList]
  apply congrArg (List.flatMap · code)
  funext p
  cases p <;> rfl

private abbrev Job := ((List Coupling × Layout) × Int) × Program
private abbrev JobCode := encPair (encPair (encPair W L) I) P
private abbrev SolverIn := (List Coupling × (Layout × List Key × Program)) × Int
private abbrev SolverCode := encPair (encPair W (encPair L (encPair Ks P))) I

private theorem verified_solve_poly : ComputableInPolyTime (fun p : SolverIn =>
    solve p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 p.2) SolverCode O := solve_poly

private theorem program_solve_poly : ComputableInPolyTime (fun p : Job =>
    solve p.1.1.1 p.1.1.2 (p.2.filterMap id) p.2 p.1.2) JobCode O := by
  let env := fst (encPair (encPair W L) I) P
  let code := snd (encPair (encPair W L) I) P
  let ps := opcode_keys_poly.comp code
  have job : ComputableInPolyTime (fun p : Job =>
    ((p.1.1.1,(p.1.1.2,p.2.filterMap id,p.2)),p.1.2)) JobCode SolverCode :=
    (env.fst'.fst'.prod (env.fst'.snd'.prod (ps.prod code))).prod env.snd'
  exact (ComputableInPolyTime.comp (encMid := SolverCode) verified_solve_poly job).of_enc_eq (fun _ => rfl)

private theorem after_discovery_poly : ComputableInPolyTime (fun p : Found =>
    let code := synthesize (Sparse.adjacency p.1.1.1 p.2.1) p.2.2
    solve p.1.1.1 p.2.1 (code.filterMap id) code p.1.2) FoundCode O := by
  let env := fst T R
  let found := snd T R
  let es := env.fst'.fst'
  let l := found.fst'
  have src : ComputableInPolyTime (fun p : Found => ((p.1.1.1,p.2.2),p.2.1))
      FoundCode Match.candidateCode := (es.prod found.snd').prod l
  let code := ComputableInPolyTime.comp (encMid := Match.candidateCode) synthesize_poly src
  have job : ComputableInPolyTime (fun p : Found =>
    (((p.1.1.1,p.2.1),p.1.2),synthesize (Sparse.adjacency p.1.1.1 p.2.1) p.2.2)) FoundCode JobCode :=
    ((es.prod l).prod env.snd').prod code
  exact (ComputableInPolyTime.comp (encMid := JobCode) program_solve_poly job).of_enc_eq (fun _ => rfl)

theorem auto_solve_poly : ComputableInPolyTime (fun p : Subject × Int => autoSolve p.1.1 p.1.2 p.2) T O := by
  let env := fst D I
  let ps := env.snd'
  let t := snd D I
  let empty := beq ((length_list K).comp ps) (const (encOut := encUnary) 0)
  let short := (optionSome encBool).comp (intBin_le' (const 0) t)
  let sym := RootDebit.symmetric_bias_poly.comp env
  let discovered := discover_poly.comp env
  let answer := optionElimWithInput (body := fun (p : Subject × Int) (out : Recovered) =>
    let code := synthesize (Sparse.adjacency p.1.1 out.1) out.2
    solve p.1.1 out.1 (code.filterMap id) code p.2) discovered (const none) after_discovery_poly
  refine (empty.ite short (sym.ite answer (const none))).of_enc_eq ?_
  rintro ⟨⟨es,ps⟩,t⟩
  apply congrArg O
  cases ps with
  | nil => rfl
  | cons p ps =>
    cases sym : RootDebit.symmetricBias es (p::ps) <;> simp [autoSolve,sym]
    cases discover es (p::ps) <;> rfl

private theorem auto_check_poly : ComputableInPolyTime (fun p : Subject => autoCheck p.1 p.2) D encBool :=
  beq (auto_solve_poly.comp ((id' (encIn := D)).prod (const (-1)))) (const (encOut := O) (some false))

theorem recognize_forest_poly : ComputableInPolyTime recognizeForest E (encOption E) :=
  recognize_with_poly auto_check_poly

theorem recognize_with_forest_poly : ComputableInPolyTime recognizeWithForest E (encOption E) := by
  let accepted := (optionSome E).comp (snd E E)
  refine (optionElimWithInput (body := fun (_ : Energy) q => some q)
    recognize_forest_poly Sparse.recognize_with_sparse_poly accepted).of_enc_eq ?_
  intro p
  cases h : recognizeForest p <;> simp [recognizeWithForest,h]

#print axioms auto_solve_poly
#print axioms recognize_forest_poly
#print axioms recognize_with_forest_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.ClassCounts.TwoSum.Forest
