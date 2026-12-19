import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitCutRepairVolumeProfile

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.CutRepair

namespace FixedDemand

set_option maxHeartbeats 1700000

def bit (b : Bool) : Nat := if b then 1 else 0

def packet (edge : Nat → Nat → Bool) (p : Nat × Nat) : Wires :=
  if edge p.1 p.2 then [((p.1+1,p.2+1),1)]
  else [((p.1+1,0),1),((p.2+1,0),1)]

def selectedArcs (edge : Nat → Nat → Bool) (s : Nat → Bool) (ps : List (Nat × Nat)) : Nat :=
  (ps.map fun p => bit (edge p.1 p.2 && s (p.1+1) && s (p.2+1))).sum

private theorem packet_capacity (edge : Nat → Nat → Bool) (s : Nat → Bool) (pin : s 0 = false)
    (p : Nat × Nat) :
    capacity (packet edge p) s + 2*bit (edge p.1 p.2 && s (p.1+1) && s (p.2+1)) =
      bit (s (p.1+1))+bit (s (p.2+1)) := by
  cases a : edge p.1 p.2 <;> cases b : s (p.1+1) <;> cases c : s (p.2+1) <;>
    simp [capacity,packet,bit,pin,a,b,c]

theorem packet_cut_identity (edge : Nat → Nat → Bool) (s : Nat → Bool) (pin : s 0 = false)
    (ps : List (Nat × Nat)) :
    capacity (ps.flatMap (packet edge)) s+2*selectedArcs edge s ps =
      (ps.map fun p => bit (s (p.1+1)) + bit (s (p.2+1))).sum := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    have head := packet_capacity edge s pin p
    simp only [List.flatMap_cons,capacity_append,selectedArcs,List.map_cons,List.sum_cons,Nat.mul_add] at ih ⊢
    omega

def frame (vs : List Nat) (edge : Nat → Nat → Bool) : Network :=
  (vs.map fun v => (v+1,1), (vs.flatMap fun u => vs.map (u, ·)).flatMap (packet edge))

private theorem cross_sum (as bs : List Nat) (f g : Nat → Nat) :
    (((as.flatMap fun a => bs.map (a, ·)).map fun p => f p.1+g p.2)).sum =
      bs.length*(as.map f).sum+as.length*(bs.map g).sum := by
  induction as with
  | nil => simp
  | cons a as ih =>
    simp only [List.flatMap_cons,List.map_append,List.sum_append,List.map_cons,List.sum_cons,List.length_cons,ih,
      List.map_map,Function.comp_def]
    rw [List.sum_map_add,List.map_const',List.sum_replicate,Nat.nsmul_eq_mul,Nat.mul_add,Nat.add_mul]
    omega

theorem frame_cut_identity (vs : List Nat) (edge : Nat → Nat → Bool) (s : Nat → Bool) (pin : s 0 = false) :
    capacity (frame vs edge).2 s +
      2*selectedArcs edge s (vs.flatMap fun u => vs.map (u, ·)) =
      2*vs.length*mass (frame vs edge).1 s := by
  have raw := packet_cut_identity edge s pin (vs.flatMap fun u => vs.map (u, ·))
  rw [cross_sum vs vs (fun v => bit (s (v+1))) (fun v => bit (s (v+1)))] at raw
  change capacity (frame vs edge).2 s + _ = _ at raw
  have loads : mass (frame vs edge).1 s = (vs.map fun v => bit (s (v+1))).sum := by
    simp only [mass,frame,bit,List.map_map,Function.comp_def]
  rw [loads]
  simpa only [Nat.mul_assoc,two_mul,Nat.add_mul] using raw

theorem frame_size (vs : List Nat) (edge : Nat → Nat → Bool) :
    (frame vs edge).1.length = vs.length ∧ (frame vs edge).2.length ≤ 2*vs.length^2 := by
  refine ⟨by simp [frame],?_⟩
  let pairs := vs.flatMap fun u => vs.map (u, ·)
  have size : pairs.length = vs.length*vs.length := by
    simp [pairs,List.length_flatMap,List.map_const',List.sum_replicate]
  have each (p : Nat × Nat) : (packet edge p).length ≤ 2 := by
    unfold packet
    split <;> simp
  have fit : (pairs.map fun p => (packet edge p).length).sum ≤ (pairs.map fun _ => 2).sum :=
    List.sum_le_sum (fun p _ => each p)
  change (pairs.flatMap (packet edge)).length ≤ 2*vs.length^2
  rw [List.length_flatMap]
  simpa [List.map_const',List.sum_replicate,Nat.nsmul_eq_mul,size,pow_two,Nat.mul_comm,Nat.mul_left_comm] using fit

#print axioms packet_cut_identity
#print axioms frame_cut_identity
#print axioms frame_size

end FixedDemand
end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.CutRepair
