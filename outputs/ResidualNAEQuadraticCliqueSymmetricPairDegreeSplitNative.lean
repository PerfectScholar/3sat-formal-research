import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitSupport
import ResidualNAEQuadraticTwoSumMatchSidesNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit

open Cslib Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM ComputableInPolyTime
open Iteration (Feasible)

set_option maxHeartbeats 1100000
set_option maxRecDepth 15700
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev U := encUnary
private abbrev I := encIntBin
private abbrev K := encKey
private abbrev Ks := encList K
private abbrev W := encCoupling
private abbrev Ws := encList W
private abbrev D := encPair N I
private abbrev Ds := encList D
private abbrev Ns := encList N
private abbrev M := encPair Ds Ws
private abbrev F := Activation.encFrame

private theorem vertices_poly : ComputableInPolyTime vertices M Ns := by
  let units := (map (fst N I)).comp (fst Ds Ws)
  let e := (snd M W).fst'
  let sides := cons' e.fst' (cons' e.snd' (const []))
  let rows := flatMapWithInput (f := fun (_ : Model) r => [r.1.1,r.1.2]) (snd Ds Ws) sides
  exact (ClassCounts.TwoSum.Match.dedup_poly N (beq (fst N N) (snd N N))).comp (listAppend' units rows)

private theorem span_poly : ComputableInPolyTime span M U :=
  unary_add' (unary_mul' (const 2) ((length_list W).comp (snd Ds Ws))) (const 2)

private theorem ridge_size_poly : ComputableInPolyTime (fun m => span m-1) M U := by
  let bound := unary_add' (unary_mul' (const 2) ((length_list W).comp (snd Ds Ws))) (const 1)
  exact bound.of_enc_eq (fun m => congrArg U (by change span m-1 = 2*m.2.length+1; unfold span; omega))

private theorem copy_poly : ComputableInPolyTime (fun p : (Model × Nat) × Nat => atCopy p.1.1 p.1.2 p.2)
    (encPair (encPair M N) N) N := by
  let env := fst (encPair M N) N
  let width := (unary_to_binary.comp span_poly).comp env.fst'
  exact binary_add' (binary_mul' env.snd' width) (snd (encPair M N) N)

private theorem ridge_poly : ComputableInPolyTime (fun p : Model × Nat => ridge p.1 p.2) (encPair M N) Ks := by
  let B := encPair M N
  let slots := unary_range' (ridge_size_poly.comp (fst M N))
  let num := unary_to_binary.comp (snd B U)
  let copy := copy_poly.comp ((fst B U).prod num)
  have unit : ComputableInPolyTime (fun p : (Model × Nat) × Nat =>
    (atCopy p.1.1 p.1.2 p.2,atCopy p.1.1 p.1.2 (p.2+1))) (encPair B U) K :=
    (copy.prod (binary_add' copy (const 1))).of_enc_eq (fun p => by simp [atCopy,Nat.add_assoc])
  exact mapWithInput (f := fun (p : Model × Nat) i => (atCopy p.1 p.2 i,atCopy p.1 p.2 (i+1))) slots unit

private theorem wires_poly : ComputableInPolyTime wires M Ks :=
  flatMapWithInput (f := fun (m : Model) v => ridge m v) vertices_poly ridge_poly

private theorem copy_names_poly : ComputableInPolyTime copyNames M Ns := by
  let B := encPair M N
  let slots := unary_range' (span_poly.comp (fst M N))
  let position := unary_to_binary.comp (snd B U)
  let copy := copy_poly.comp ((fst B U).prod position)
  have per := mapWithInput (f := fun (p : Model × Nat) i => atCopy p.1 p.2 i) slots copy
  exact flatMapWithInput (f := fun (m : Model) v => (List.range (span m)).map (atCopy m v)) vertices_poly per

private theorem keys_poly : ComputableInPolyTime keys M Ks := by
  let x := binary_mul' (const 2) (id' (encIn := N))
  have pair : ComputableInPolyTime pairOf N K := x.prod (binary_add' x (const 1))
  exact (map pair).comp copy_names_poly

private theorem lifted_units_poly : ComputableInPolyTime (fun p : Model => (lifted p).1) M Ds := by
  let r := snd M D
  let before := (fst M D).prod r.fst'
  let home := copy_poly.comp (before.prod (const 0))
  exact mapWithInput (f := fun (p : Model) (r : Nat × Int) => (atCopy p r.1 0,r.2)) (fst Ds Ws) (home.prod r.snd')

private theorem moved_poly : ComputableInPolyTime (fun p : Model × (Coupling × Nat) => movedBond p.1 p.2)
    (encPair M (encPair W U)) W := by
  let row := snd M (encPair W U)
  let env := fst M (encPair W U)
  let even := binary_mul' (const 2) (unary_to_binary.comp row.snd')
  let odd := binary_add' even (const 1)
  let a := copy_poly.comp ((env.prod row.fst'.fst'.fst').prod even)
  let b := copy_poly.comp ((env.prod row.fst'.fst'.snd').prod odd)
  exact (edge_poly.comp (a.prod b)).prod row.fst'.snd'

private theorem lifted_poly : ComputableInPolyTime lifted M M := by
  let indexed := (zipIdx W).comp (snd Ds Ws)
  have links := mapWithInput (f := fun (p : Model) r => movedBond p r) indexed moved_poly
  exact lifted_units_poly.prod links

private theorem strength_poly : ComputableInPolyTime strength M I := by
  let a := binary_sum.comp ((map (intBin_natAbs.comp (snd N I))).comp (fst Ds Ws))
  let b := binary_sum.comp ((map (intBin_natAbs.comp (snd K I))).comp (snd Ds Ws))
  exact intBin_add' (intBin_natCast.comp (binary_add' a b)) (const 1)

private abbrev Prep := Model × (Int × List Key)
private abbrev PrepCode := encPair M (encPair I Ks)

private theorem assemble_poly : ComputableInPolyTime (fun p : Prep =>
    (p.1.1++glueCharges p.2.1 p.2.2,p.1.2++glueBonds p.2.1 p.2.2)) PrepCode M := by
  let source := fst M (encPair I Ks)
  let ws := (snd M (encPair I Ks)).snd'
  let ctx := fst PrepCode K
  let k := ctx.snd'.fst'
  let e := snd PrepCode K
  let charges := cons' (e.fst'.prod k) (cons' (e.snd'.prod k) (const []))
  let edges := e.prod (intBin_mul' (const (-2)) k)
  let ds := flatMapWithInput (f := fun (p : Prep) (r : Key) => [(r.1,p.2.1),(r.2,p.2.1)]) ws charges
  let bs := mapWithInput (f := fun (p : Prep) (r : Key) => (r,-2*p.2.1)) ws edges
  exact (listAppend' source.fst' ds).prod (listAppend' source.snd' bs)

theorem split_poly : ComputableInPolyTime split M M := by
  have prep : ComputableInPolyTime (fun m => (lifted m,strength m,wires m)) M PrepCode :=
    lifted_poly.prod (strength_poly.prod wires_poly)
  exact (ComputableInPolyTime.comp (encMid := PrepCode) assemble_poly prep).of_enc_eq (fun _ => rfl)

private theorem compile_poly : ComputableInPolyTime (fun m : Model => (constant m.1-1,compile m)) M encEnergy := by
  let units := (map (intBin_mul' (const (-2)) (snd N I))).comp (fst Ds Ws)
  let off := intBin_sub' (intBin_sum.comp units) (const 1)
  exact off.prod compile_coefficients_poly

theorem vertices_native_poly : ComputableInPolyTime vertices M Ns := vertices_poly

theorem model_energy_poly :
    ComputableInPolyTime (fun m : Model => (constant m.1-1,compile m)) M encEnergy :=
  compile_poly

theorem output_poly : ComputableInPolyTime output M F :=
  (compile_poly.comp split_poly).prod keys_poly

def instanceOf (xs : List Nat) : Energy × List Key := output (fromPartition xs)

theorem instance_poly : ComputableInPolyTime instanceOf Ns F := output_poly.comp coefficient_lists_poly

theorem subcubic_feasible_hard : NPHard F {q | SparseFrame q ∧ Feasible q.1} := by
  apply Partition_npHard.trans
  refine ⟨instanceOf,instance_poly,fun xs => ?_⟩
  exact (output_partition xs).symm.trans ⟨fun h => ⟨partition_output_sparse xs,h⟩,And.right⟩

theorem subcubic_contraction_coNP_hard : coNPHard F {q | SparseFrame q ∧ SoundContraction q} := by
  apply Partition_npHard.compl.trans
  refine ⟨instanceOf,instance_poly,fun xs => ?_⟩
  have iff := (output_sound_iff (fromPartition_positive xs)).trans (not_congr (output_partition xs))
  exact iff.symm.trans ⟨fun h => ⟨partition_output_sparse xs,h⟩,And.right⟩

theorem subcubic_fixed_threshold_coNP_hard : coNPHard F {q | SparseFrame q ∧ PreservesThreshold q} := by
  apply Partition_npHard.compl.trans
  refine ⟨instanceOf,instance_poly,fun xs => ?_⟩
  have iff := (output_fixed_threshold_iff (fromPartition_positive xs)).trans (not_congr (output_partition xs))
  exact iff.symm.trans ⟨fun h => ⟨partition_output_sparse xs,h⟩,And.right⟩

theorem from_threeSAT : PolyTimeReducible encCNF F ThreeSAT {q | SparseFrame q ∧ Feasible q.1} :=
  subcubic_feasible_hard encCNF ThreeSAT ThreeSAT_npComplete.1

theorem P_eq_NP_of_subcubic_solver (solve : (Energy × List Key) → Bool)
    (cost : ComputableInPolyTime solve F encBool) (exactly : ∀ q, SparseFrame q → (solve q = true ↔ Feasible q.1))
    {α : Type} (enc : α ↪ List Bool) : P enc = NP enc := by
  apply Partition_npComplete.P_eq_NP_of_mem_P _ enc
  exact ⟨solve ∘ instanceOf,cost.comp instance_poly,fun xs =>
    ((exactly (instanceOf xs) (partition_output_sparse xs)).trans (output_partition xs)).symm⟩

#print axioms split_poly
#print axioms output_poly
#print axioms instance_poly
#print axioms subcubic_feasible_hard
#print axioms subcubic_contraction_coNP_hard
#print axioms subcubic_fixed_threshold_coNP_hard
#print axioms from_threeSAT
#print axioms P_eq_NP_of_subcubic_solver

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit
