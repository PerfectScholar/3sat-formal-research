import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmZeroGapMatching
import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmCenteredPatch

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

open OneSidedObjective
set_option maxHeartbeats 3500000

def perturbRow (d : GridRow) : Nat×Int := (d.1,d.2.1+d.2.2)

def perturbedRows (rows : GridRows) : Charges := rows.map perturbRow

theorem perturb_field_add (rows : GridRows) (s : Nat→Int) :
    fieldRows (perturbedRows rows) s=fieldRows (gridCoarse rows) s+fieldRows (gridFine rows) s := by
  induction rows with
  | nil => simp [perturbedRows,gridCoarse,gridFine,fieldRows]
  | cons d rows ih =>
    simp only [perturbedRows,perturbRow,gridCoarse,gridFine,fieldRows,List.map_cons,List.sum_cons] at ih ⊢
    linarith only [ih]

theorem perturb_profile_identity {rs : Ramps} {rows : GridRows} {u r : Nat}
    (radius : baseRadius (gridFine rows)≤r) (zero : signedProfile rs (r:Int)=0)
    (head : HeadFits rs (u,(r:Int)) (gridCoarse rows)) (s : Nat→Int) (valid : Ternary s) :
    (r:Int)*signedProfile rs (fieldRows (perturbedRows rows) s)=
      (r:Int)*signedProfile rs (fieldRows (gridCoarse rows) s)+
        fieldRows (gridFine rows) s*derivativeField rs (u,(r:Int)) (gridCoarse rows) s := by
  let x := fieldRows (gridCoarse rows) s
  let z := fieldRows (gridFine rows) s
  have bound : z.natAbs≤r := (field_radius (gridFine rows) s valid).trans radius
  have mid := proxy_head_midpoint zero head s valid
  have line := midpoint_linear rs x (r:Int) z (by omega) (by omega) mid
  have plus := head s valid
  change signedProfile rs ((r:Int)+x)=signedProfile rs x+signedProfile rs (r:Int)+
    derivativeField rs (u,(r:Int)) (gridCoarse rows) s at plus
  rw [add_comm (r:Int) x,zero,add_zero] at plus
  rw [perturb_field_add]
  change (r:Int)*signedProfile rs (x+z)=_
  rw [plus] at line
  linarith only [line]

theorem perturb_labels (rows : GridRows) :
    (gridCoarse rows).map Prod.fst=rows.map Prod.fst ∧
      (gridFine rows).map Prod.fst=rows.map Prod.fst ∧
      (perturbedRows rows).map Prod.fst=rows.map Prod.fst := by
  simp [gridCoarse,gridFine,perturbedRows,perturbRow,List.map_map,Function.comp_def]

def perturbDerivative (rs : Ramps) (r : Nat) (d : GridRow) : Int :=
  patchPairValue rs (r:Int) d.2.1

theorem perturb_single_coefficient {rs : Ramps} {rows : GridRows} {u r : Nat}
    (unique : (rows.map Prod.fst).Nodup) (radius : baseRadius (gridFine rows)≤r)
    (zero : signedProfile rs (r:Int)=0) (head : HeadFits rs (u,(r:Int)) (gridCoarse rows))
    {d : GridRow} (mem : d∈rows) :
    (r:Int)*(signedProfile rs (perturbRow d).2-signedProfile rs d.2.1)=
      d.2.2*perturbDerivative rs r d := by
  have nd := perturb_labels rows
  have baseND : ((gridCoarse rows).map Prod.fst).Nodup := by rwa [nd.1]
  have fineND : ((gridFine rows).map Prod.fst).Nodup := by rwa [nd.2.1]
  have actualND : ((perturbedRows rows).map Prod.fst).Nodup := by rwa [nd.2.2]
  have baseMem : (d.1,d.2.1)∈gridCoarse rows := List.mem_map_of_mem mem
  have fineMem : (d.1,d.2.2)∈gridFine rows := List.mem_map_of_mem mem
  have actualMem : perturbRow d∈perturbedRows rows := List.mem_map_of_mem mem
  have h := perturb_profile_identity radius zero head (singleSpin d.1 1) (single_spin_ternary _ (by simp [SpinValue]))
  have actRead : fieldRows (perturbedRows rows) (singleSpin d.1 1)=(perturbRow d).2*1 :=
    field_single_row actualND actualMem 1
  rw [field_single_row baseND baseMem,field_single_row fineND fineMem,actRead,
    derivative_single_row rs (u,(r:Int)) baseND baseMem] at h
  simp only [mul_one,perturbDerivative] at h ⊢
  linarith only [h]

theorem perturb_pair_coefficient {rs : Ramps} {rows : GridRows} {u r : Nat}
    (unique : (rows.map Prod.fst).Nodup) (radius : baseRadius (gridFine rows)≤r)
    (zero : signedProfile rs (r:Int)=0) (head : HeadFits rs (u,(r:Int)) (gridCoarse rows))
    {d e : GridRow} (dm : d∈rows) (em : e∈rows) (apart : d.1≠e.1) :
    (r:Int)*(patchPairValue rs (perturbRow d).2 (perturbRow e).2-patchPairValue rs d.2.1 e.2.1)=
      d.2.2*perturbDerivative rs r e+e.2.2*perturbDerivative rs r d := by
  have nd := perturb_labels rows
  have baseND : ((gridCoarse rows).map Prod.fst).Nodup := by rwa [nd.1]
  have fineND : ((gridFine rows).map Prod.fst).Nodup := by rwa [nd.2.1]
  have actualND : ((perturbedRows rows).map Prod.fst).Nodup := by rwa [nd.2.2]
  have baseD : (d.1,d.2.1)∈gridCoarse rows := List.mem_map_of_mem dm
  have baseE : (e.1,e.2.1)∈gridCoarse rows := List.mem_map_of_mem em
  have fineD : (d.1,d.2.2)∈gridFine rows := List.mem_map_of_mem dm
  have fineE : (e.1,e.2.2)∈gridFine rows := List.mem_map_of_mem em
  have actD : perturbRow d∈perturbedRows rows := List.mem_map_of_mem dm
  have actE : perturbRow e∈perturbedRows rows := List.mem_map_of_mem em
  let s := singleSpin d.1 1
  let t := singleSpin e.1 1
  have hs : Ternary s := single_spin_ternary _ (by simp [SpinValue])
  have ht : Ternary t := single_spin_ternary _ (by simp [SpinValue])
  have disjoint : DisjointSpinSupports s t := by
    intro i
    by_cases eq : i=d.1
    · exact Or.inr (by simp [t,singleSpin,eq,apart])
    · exact Or.inl (by simp [s,singleSpin,eq])
  have h := perturb_profile_identity radius zero head (fun i=>s i+t i) (disjoint_spin_add_ternary hs ht disjoint)
  have deriv :
      derivativeField rs (u,(r:Int)) (gridCoarse rows) (fun i=>s i+t i)=
        derivativeField rs (u,(r:Int)) (gridCoarse rows) s+
        derivativeField rs (u,(r:Int)) (gridCoarse rows) t := field_add_spin _ s t
  rw [field_add_spin,field_add_spin,field_add_spin,deriv] at h
  change (r:Int)*signedProfile rs
      (fieldRows (perturbedRows rows) (singleSpin d.1 1)+fieldRows (perturbedRows rows) (singleSpin e.1 1))=_
      at h
  dsimp only [s,t] at h
  have actReadD : fieldRows (perturbedRows rows) (singleSpin d.1 1)=(perturbRow d).2*1 :=
    field_single_row actualND actD 1
  have actReadE : fieldRows (perturbedRows rows) (singleSpin e.1 1)=(perturbRow e).2*1 :=
    field_single_row actualND actE 1
  rw [field_single_row baseND baseD,field_single_row baseND baseE,
    field_single_row fineND fineD,field_single_row fineND fineE,
    actReadD,actReadE,
    derivative_single_row rs (u,(r:Int)) baseND baseD,
    derivative_single_row rs (u,(r:Int)) baseND baseE] at h
  have hd := perturb_single_coefficient unique radius zero head dm
  have he := perturb_single_coefficient unique radius zero head em
  simp only [mul_one,perturbDerivative] at h hd he ⊢
  unfold patchPairValue at h hd he ⊢
  linear_combination h-hd-he

#print axioms perturb_profile_identity
#print axioms perturb_single_coefficient
#print axioms perturb_pair_coefficient

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective
