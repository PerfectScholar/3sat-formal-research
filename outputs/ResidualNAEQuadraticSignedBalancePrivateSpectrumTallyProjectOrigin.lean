import ResidualNAEQuadraticSignedBalancePrivateSpectrumTallyProjectNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.TallyProject

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Constraint (encVertices)
open Gram (Vector Weight)
open Global (MaskRow MaskState encMaskState encMaskRows)
open Direction (TallyRow TallyState)
set_option maxHeartbeats 2000000
set_option maxRecDepth 18000
attribute [local irreducible] ComputableInPolyTime

theorem primitive_names (v : Vector) : names (PrimitiveModFour.primitive v)=names v := by
  simp [names,PrimitiveModFour.primitive,PrimitiveModFour.divide,List.map_map,Function.comp_def]

theorem ordered_names (v : Vector) : (names (Direction.prepared v)).Perm (names v) := by
  have perm : (Direction.prepared v).Perm (PrimitiveModFour.primitive v) := List.perm_insertionSort ..
  rw [←primitive_names v]
  exact perm.map Prod.fst

theorem direction_names (v : Vector) : (names (Direction.direction v)).Perm (names v) := by
  unfold Direction.direction
  split
  · have same : names (Direction.negate (Direction.prepared v))=names (Direction.prepared v) := by
      simp [names,Direction.negate,List.map_map,Function.comp_def]
    rw [same]
    exact ordered_names v
  · exact ordered_names v

theorem primitive_mass (v : Vector) : mass (PrimitiveModFour.primitive v)≤mass v := by
  unfold mass Reach.magnitudes PrimitiveModFour.primitive
  rw [List.map_map]
  apply List.sum_le_sum
  intro p pm
  have eq := congrArg Int.natAbs (Int.ediv_mul_cancel (PrimitiveModFour.scale_dvd v p pm))
  have scaled : (p.2/(PrimitiveModFour.scale v:Int)).natAbs*PrimitiveModFour.scale v=p.2.natAbs := by
    simpa only [Int.natAbs_mul,Int.natAbs_natCast] using eq
  change (p.2/(PrimitiveModFour.scale v:Int)).natAbs≤p.2.natAbs
  exact (Nat.le_mul_of_pos_right _ (PrimitiveModFour.scale_positive v)).trans_eq scaled

theorem prepared_mass (v : Vector) : mass (Direction.prepared v)=mass (PrimitiveModFour.primitive v) := by
  have perm : (Direction.prepared v).Perm (PrimitiveModFour.primitive v) := List.perm_insertionSort ..
  exact (perm.map (fun p=>p.2.natAbs)).sum_eq

theorem direction_mass (v : Vector) : mass (Direction.direction v)≤mass v := by
  unfold Direction.direction
  split
  · have same : mass (Direction.negate (Direction.prepared v))=mass (Direction.prepared v) := by
      simp [mass,Reach.magnitudes,Direction.negate,List.map_map,Function.comp_def]
    rw [same,prepared_mass]
    exact primitive_mass v
  · rw [prepared_mass]
    exact primitive_mass v

theorem normalized_valid (r : MaskRow) (cap : Nat) (bound : r.1.length≤cap) : Valid cap (Direction.normalize r) := by
  refine ⟨(direction_names (Gram.vector r.1)).nodup_iff.mpr (Reach.vector_nodup r.1),?_⟩
  exact (direction_mass _).trans ((Reach.magnitude_bound r.1).trans bound)

def budget (s : MaskState) : Nat := (s.2.flatMap Prod.fst).length

theorem budget_bound (s : MaskState) (r : MaskRow) (rm : r∈s.2) : r.1.length≤budget s := by
  unfold budget
  rw [List.length_flatMap]
  exact List.single_le_sum (fun _ _=>Nat.zero_le _) _ (List.mem_map_of_mem rm)

theorem reduce_valid (s : MaskState) (r : TallyRow) (rm : r∈(Direction.reduce s).2) : Valid (budget s) r := by
  obtain ⟨v,vm,rfl⟩ := List.mem_map.mp rm
  obtain ⟨q,qm,eq⟩ := List.mem_map.mp (List.mem_dedup.mp vm)
  obtain ⟨raw,rawm,hr⟩ := List.mem_map.mp qm
  have valid := normalized_valid raw (budget s) (budget_bound s raw rawm)
  change (names v).Nodup ∧ mass v≤budget s
  rw [←eq,←hr]
  exact valid

theorem budget_poly : ComputableInPolyTime budget encMaskState encUnary := by
  let rows := (snd XORSAT.encoding encMaskRows)
  let flat := (flatten (encPair encNat encBool)).comp ((map (fst encVertices (encList encNat))).comp rows)
  refine ((length_list (encPair encNat encBool)).comp flat).of_enc_eq ?_
  intro s
  simp [budget,List.flatMap_def,Function.comp_apply]

theorem two_stage_exact (cap : Nat) (r : TallyRow) (big small : List Nat) (sub : small⊆big)
    (valid : Valid cap r) (a : Nat→Bool) :
    Direction.Holds a (project cap (project cap r big) small)↔Direction.Holds a (project cap r small) := by
  rw [←local_exact cap (project cap r big) small (projected_valid cap r big valid),←local_exact cap r small valid]
  constructor
  · rintro ⟨b,smallAgree,fit⟩
    obtain ⟨c,bigAgree,old⟩ := (local_exact cap r big valid b).mpr fit
    exact ⟨c,fun x xm=>(bigAgree x (sub xm)).trans (smallAgree x xm),old⟩
  · rintro ⟨b,same,fit⟩
    exact ⟨b,same,(local_exact cap r big valid b).mp ⟨b,fun _ _=>rfl,fit⟩⟩

#print axioms direction_names
#print axioms direction_mass
#print axioms reduce_valid
#print axioms budget_poly
#print axioms two_stage_exact

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.TallyProject
