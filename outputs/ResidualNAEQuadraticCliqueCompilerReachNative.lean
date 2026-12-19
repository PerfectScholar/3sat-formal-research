import ResidualNAEQuadraticCliqueCompilerReach
import ResidualNAEQuadraticCliqueRecoverNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.Recover.Scaled

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 3300000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev U := encUnary
private abbrev I := encIntBin
private abbrev B := encBool
private abbrev W := encCoupling
private abbrev Ws := encList W
private abbrev V := encPair N N
private abbrev Vs := encList V
private abbrev Ns := encList N
private abbrev D := encPair Ws Ns
private abbrev A := encPair N (encPair N N)
private abbrev F := encPair N Vs
private abbrev Q := encPair Ns I
private abbrev E := encEnergy
private abbrev O := encOption B

private theorem candidate_poly : ComputableInPolyTime (fun p : List Coupling × List Nat => candidate p.1 p.2) D F := by
  let es := fst Ws Ns
  let ns := snd Ws Ns
  let a := anchor_names_poly.comp ns
  let read {u v : List Coupling × List Nat → Nat}
      (x : ComputableInPolyTime u D N) (y : ComputableInPolyTime v D N) :=
    weight_at_poly.comp (es.prod (edge_poly.comp (x.prod y)))
  let leading := binary_mul' (read a.fst' a.snd'.fst') (read a.fst' a.snd'.snd')
  let third := read a.snd'.fst' a.snd'.snd'
  let H := encPair (encPair Ws A) Ns
  let L := encPair H N
  let context := (fst H N).fst'
  let x := snd H N
  let head := context.snd'.fst'
  let second := context.snd'.snd'.fst'
  let last := context.snd'.snd'.snd'
  let fetch {u v : ((List Coupling × (Nat × Nat × Nat)) × List Nat) × Nat → Nat}
      (f : ComputableInPolyTime u L N) (g : ComputableInPolyTime v L N) :=
    weight_at_poly.comp (context.fst'.prod (edge_poly.comp (f.prod g)))
  let firstScore := binary_mul' (fetch head second) (fetch head last)
  let laterScore := binary_mul' (fetch head x) (fetch second last)
  let choose := (beq x head).ite firstScore laterScore
  have labels := mapWithInput (f := fun (p : (List Coupling × (Nat × Nat × Nat)) × List Nat) v =>
    (v,score p.1.1 p.1.2 v)) (snd (encPair Ws A) Ns) (x.prod choose)
  exact (binary_mul' leading third).prod (labels.comp ((es.prod a).prod ns))

private theorem scale_rows_poly : ComputableInPolyTime (fun p : Nat × List Coupling => scaleRows p.1 p.2)
    (encPair N Ws) Ws := by
  let L := encPair (encPair N Ws) W
  let q := fst (encPair N Ws) W
  let r := snd (encPair N Ws) W
  let factor := intBin_mul' (const 2) (intBin_natCast.comp q.fst')
  have emit : ComputableInPolyTime (fun p : (Nat × List Coupling) × Coupling => scaleRow p.1.1 p.2) L W :=
    r.fst'.prod (intBin_mul' factor r.snd')
  exact mapWithInput (f := fun (p : Nat × List Coupling) r => scaleRow p.1 r) (snd N Ws) emit

theorem recover_on_poly : ComputableInPolyTime (fun p : List Coupling × List Nat => recoverOn p.1 p.2)
    D (encOption F) := by
  let fs := snd Ws F
  let es := fst Ws F
  let focus := scale_rows_poly.comp (fs.fst'.prod es)
  let valid := validate_poly.comp (focus.prod fs.snd')
  let ok := bool_and' (binary_lt' (const 0) fs.fst') valid
  exact (ok.ite ((optionSome F).comp fs) (const none)).comp ((fst Ws Ns).prod candidate_poly)

private theorem reach_step_poly : ComputableInPolyTime
    (fun p : (List Nat × List Nat) × Nat => reachStep p.1.1 p.1.2 p.2)
    (encPair (encPair Ns Ns) N) Ns := by
  let Pair := encPair Ns Ns
  let X := encPair Pair N
  let ctx := fst X N
  let old := ctx.fst'.snd'
  let w := ctx.snd'
  let s := snd X N
  let test := bool_or' (contains old s) (bool_and' (binary_le' w s) (contains old (binary_sub' s w)))
  exact filterWithInput (test := fun (p : (List Nat × List Nat) × Nat) s => canReach p.1.2 p.2 s)
    (fst Pair N).fst' test

theorem reach_poly : ComputableInPolyTime (fun p : List Nat × List Nat => reachSums p.1 p.2)
    (encPair Ns Ns) Ns := by
  let S := encPair Ns Ns
  let box := fst Ns Ns
  let scan := (listReverse N).comp (snd Ns Ns)
  let inv (p : List Nat × List Nat) (_ : List Nat) (acc : List Nat) := acc = [0] ∨ acc.Sublist p.1
  exact (foldlWith_spec (step := reachStep) box scan
    (const (encIn := S) (encOut := Ns) [0]) reach_step_poly inv (fun _ => Or.inl rfl)
    (fun _ _ _ _ _ _ => Or.inr List.filter_sublist)
    (size := fun p => (Ns [0]).length + (Ns p.1).length)
    ((PolyBounded.const _).add box.polyBounded_length)
    (by intro p _ acc _ h; rcases h with rfl | sub
        · exact Nat.le_add_right ..
        · exact (length_encList_sublist N sub).trans (Nat.le_add_left ..))).1

private theorem meets_poly : ComputableInPolyTime (fun p : SumQuery × Nat => meets p.1 p.2) (encPair Q N) B := by
  let q := fst Q N
  let s := snd Q N
  let sum := binary_sum.comp q.fst'
  let imbalance := intBin_sub' (intBin_mul' (const 2) (intBin_natCast.comp s)) (intBin_natCast.comp sum)
  have test := intBin_le' (intBin_mul' imbalance imbalance) q.snd'
  exact test.of_enc_eq (fun _ => by simp [meets,pow_two])

theorem decide_sums_poly : ComputableInPolyTime (fun p : SumQuery × Nat => decideSums p.1 p.2)
    (encPair Q U) O := by
  let S := encPair Q U
  let q := fst Q U
  let xs := q.fst'
  let cap := snd Q U
  let sum := binary_sum.comp xs
  have bounded : ComputableInPolyTime (fun p : SumQuery × Nat => min p.1.1.sum p.2) S U :=
    (binary_min_unary' cap sum).of_enc_eq (fun p => by simp [min_comm])
  let box := unary_to_binary.map.comp (unary_range' (unary_add' bounded (const 1)))
  let gathered := reach_poly.comp (box.prod xs)
  let run := anyWithInput (test := fun (p : SumQuery × Nat) s => meets p.1 s) gathered
    (meets_poly.comp ((fst S N).fst'.prod (snd S N)))
  have check : ComputableInPolyTime (fun p : SumQuery × Nat =>
      (reachSums (List.range (min p.1.1.sum p.2+1)) p.1.1).any (meets p.1)) S B :=
    run.of_enc_eq (fun p => by simp)
  exact (intBin_lt' q.snd' (const 0)).ite_decide (const (some false))
    ((binary_le' sum (unary_to_binary.comp cap)).ite_decide ((optionSome B).comp check) (const none))

theorem limit_poly : ComputableInPolyTime (fun p : Nat × Nat => limit p.1 p.2) (encPair U U) U :=
  unary_mul' (snd U U) ((unary_pow 2).comp (unary_mul' (const 3) (fst U U)))

private theorem query_poly : ComputableInPolyTime (fun p : Int × Factors => makeQuery p.1 p.2) (encPair I F) Q := by
  let fs := snd I F
  let w := fs.snd'
  let d := intBin_natCast.comp fs.fst'
  let scaled := intBin_mul' (intBin_mul' (const 2) d) (fst I F)
  exact ((map (snd N N)).comp w).prod (intBin_add' scaled (intBin_natCast.comp (diagonal_poly.comp w)))

attribute [local irreducible] Scaled.recoverOn liveNames

theorem live_recovery_poly :
    ComputableInPolyTime (fun es : List Coupling => Scaled.recoverOn es (liveNames es)) Ws (encOption F) := by
  have names : ComputableInPolyTime liveNames Ws Ns := CliqueBalance.live_poly
  have input : ComputableInPolyTime (fun es : List Coupling => (es,liveNames es)) Ws D :=
    (id' (encIn := Ws)).prod names
  exact ComputableInPolyTime.comp
    (f := fun p : List Coupling × List Nat => Scaled.recoverOn p.1 p.2)
    (g := fun es : List Coupling => (es,liveNames es)) Scaled.recover_on_poly input

theorem fast_canonical_poly : ComputableInPolyTime (fun p : Nat × Energy => fastCanonical p.1 p.2)
    (encPair U E) O := by
  let P := encPair U E
  have es : ComputableInPolyTime (fun p : Nat × Energy => p.2.2) P Ws := (snd U E).snd'
  have proposal : ComputableInPolyTime (fun p : Nat × Energy => Scaled.recoverOn p.2.2 (liveNames p.2.2)) P
      (encOption F) := live_recovery_poly.comp es
  let src := fst P F
  let fs := snd P F
  let q := query_poly.comp (src.snd'.fst'.prod fs)
  let bound := limit_poly.comp (src.fst'.prod ((length_list V).comp fs.snd'))
  have check : ComputableInPolyTime (fun p : (Nat × Energy) × Factors =>
      decideSums (makeQuery p.1.2.1 p.2) (limit p.1.1 p.2.2.length)) (encPair P F) O :=
    decide_sums_poly.comp (q.prod bound)
  have lifted := optionElimWithInput (body := fun (p : Nat × Energy) fs =>
     decideSums (makeQuery p.2.1 fs) (limit p.1 fs.2.length)) proposal (const none) check
  exact lifted.of_enc_eq (fun p => by unfold fastCanonical; cases recoverOn p.2.2 (liveNames p.2.2) <;> rfl)

theorem fast_compiled_poly : ComputableInPolyTime (fun p : Nat × Energy => fastCompiled p.1 p.2)
    (encPair U E) O :=
  fast_canonical_poly.comp ((fst U E).prod (normalize_poly.comp (snd U E)))

theorem solve_poly : ComputableInPolyTime solve encCNF O := by
  let P := encPair encCNF E
  let e := snd encCNF E
  have lengthCNF : ComputableInPolyTime (fun f : CNF Nat => f.length) encCNF U := length_list _
  let request := ((lengthCNF.comp (fst encCNF E)).prod e)
  let branch := fast_compiled_poly.comp request
  have onMiss := (Recover.run_poly 1).comp e
  have both := optionElimWithInput (body := fun (_ : CNF Nat × Energy) b => some b)
    branch onMiss ((optionSome B).comp (snd P B))
  have dispatch : ComputableInPolyTime (fun p : CNF Nat × Energy =>
      (fastCompiled p.1.length p.2).orElse (fun _ => Recover.run 1 p.2)) P O :=
    both.of_enc_eq (fun p => by cases h : fastCompiled p.1.length p.2 <;> simp [h])
  have ready := optionElimWithInput (body := fun (f : CNF Nat) e =>
    (fastCompiled f.length e).orElse (fun _ => Recover.run 1 e)) compile_poly (const none) dispatch
  exact ready.of_enc_eq (fun f => by cases h : compile f <;> simp [solve,h])

#print axioms recover_on_poly
#print axioms decide_sums_poly
#print axioms fast_compiled_poly
#print axioms solve_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.Recover.Scaled
