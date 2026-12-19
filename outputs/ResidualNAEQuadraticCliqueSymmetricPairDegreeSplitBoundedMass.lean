import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitBoundedSource

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit

open DensePairs.SoftLock.PairBand (linkRows)

set_option maxHeartbeats 1900000

private def chargeMass (ds : Charges) : Nat := (ds.map fun d => d.2.natAbs).sum

private theorem magnitude_eq (m : Model) : magnitude m = chargeMass m.1+Budget.edgeMass m.2 := rfl

private theorem sum_abs_le (xs : List Int) : xs.sum.natAbs ≤ (xs.map Int.natAbs).sum := by
  induction xs with
  | nil => exact le_rfl
  | cons x xs ih => exact (Int.natAbs_add_le ..).trans (Nat.add_le_add_left ih _)

private theorem constant_abs_bound (ds : Charges) : (constant ds).natAbs ≤ 2*chargeMass ds := by
  apply (sum_abs_le (ds.map fun d => -2*d.2)).trans
  simp only [List.map_map,Function.comp_def,Int.natAbs_mul,show (-2:Int).natAbs = 2 from rfl,chargeMass,List.sum_map_mul_left,le_refl]

private theorem rows_mass (m : Model) : Budget.edgeMass (compile m) = 2*chargeMass m.1+4*Budget.edgeMass m.2 := by
  have flat (bs : List Coupling) : Budget.edgeMass (bs.flatMap bondRows) = 4*Budget.edgeMass bs := by
    induction bs with
    | nil => rfl
    | cons r tail ih =>
      simp only [Budget.edgeMass,List.flatMap_cons,List.map_append,List.sum_append,bondRows,linkRows,uniformRow,
        List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.natAbs_neg]
      change _ + Budget.edgeMass (tail.flatMap bondRows) = _
      rw [ih]
      unfold Budget.edgeMass
      ring
  simp only [compile,Budget.edgeMass,List.map_append,List.sum_append,List.map_map,Function.comp_def,lockRow,uniformRow,
    Int.natAbs_mul,show (-2:Int).natAbs = 2 from rfl,List.sum_map_mul_left,chargeMass]
  exact congrArg (_ + ·) (flat m.2)

private theorem output_mass_bound (m : Model) : Budget.mass (output m).1 ≤ 4*magnitude (split m)+1 := by
  let z := split m
  have edge := rows_mass z
  have base := constant_abs_bound z.1
  have t : (constant z.1-1).natAbs ≤ (constant z.1).natAbs+1 := by
    rw [sub_eq_add_neg]
    exact Int.natAbs_add_le ..
  change (constant z.1-1).natAbs+Budget.edgeMass (compile z) ≤ _
  rw [edge,magnitude_eq]
  change _ ≤ 4*(chargeMass z.1+Budget.edgeMass z.2)+1
  omega

private theorem split_mass_exact (m : Model) :
    magnitude (split m) = magnitude m+4*(magnitude m+1)*(wires m).length := by
  let k := strength m
  have nat : k.natAbs = magnitude m+1 := by
    have eq : k = (↑(magnitude m+1) : Int) := by simp [k,strength]
    rw [eq,Int.natAbs_natCast]
  have charge (ws : List Key) : chargeMass (glueCharges k ws) = 2*k.natAbs*ws.length := by
    induction ws with
    | nil => simp [chargeMass,glueCharges]
    | cons r tail ih =>
      change k.natAbs+(k.natAbs+chargeMass (glueCharges k tail)) = 2*k.natAbs*(tail.length+1)
      rw [ih]
      ring
  have bonds (ws : List Key) : Budget.edgeMass (glueBonds k ws) = 2*k.natAbs*ws.length := by
    simp only [Budget.edgeMass,glueBonds,List.map_map,Function.comp_def,Int.natAbs_mul,
      show (-2:Int).natAbs = 2 from rfl,List.map_const',List.sum_replicate]
    ring
  have join : magnitude (split m) = magnitude (lifted m)+chargeMass (glueCharges k (wires m))+
      Budget.edgeMass (glueBonds k (wires m)) := by
    simp only [split,magnitude,chargeMass,Budget.edgeMass,List.map_append,List.sum_append,k]
    ring
  rw [join,magnitude_lifted,charge,bonds,nat]
  ring

private theorem endpoints_length_cap (es : List Coupling) : (liveNames es).length ≤ 2*es.length := by
  unfold liveNames
  apply (List.eraseDups_sublist _).length_le.trans
  simp [List.length_flatMap,List.map_const',List.sum_replicate,Nat.mul_comm]

private theorem rows_length_mass {es : List Coupling} (nonzero : ∀ r ∈ es, r.2 ≠ 0) : es.length ≤ Budget.edgeMass es := by
  induction es with
  | nil => rfl
  | cons r rest ih =>
    have one : 1 ≤ r.2.natAbs := Nat.pos_of_ne_zero (fun h => nonzero r List.mem_cons_self (Int.natAbs_eq_zero.mp h))
    have restBound := ih (fun q h => nonzero q (List.mem_cons_of_mem _ h))
    change rest.length+1 ≤ r.2.natAbs+Budget.edgeMass rest
    omega

private theorem wire_count_bound (m : Model) :
    (wires m).length ≤ (m.1.length+2*m.2.length)*(2*m.2.length+1) := by
  have copies : (vertices m).length ≤ m.1.length+2*m.2.length := by
    unfold vertices
    apply (List.eraseDups_sublist _).length_le.trans
    simp [List.length_flatMap,List.map_const',List.sum_replicate,Nat.mul_comm]
  have wiresCount : (wires m).length = (vertices m).length*(2*m.2.length+1) := by
    have spanEq : span m-1 = 2*m.2.length+1 := by unfold span; omega
    simp [wires,ridge,List.length_flatMap,spanEq,List.map_const',List.sum_replicate]
  rw [wiresCount]
  exact Nat.mul_le_mul_right _ copies

private theorem gate_charge_mass (k : Int) (vs : List Nat) : chargeMass (gateCharges k vs) = 5*k.natAbs*vs.length := by
  induction vs with
  | nil => simp [chargeMass,gateCharges]
  | cons v tail ih =>
    simp only [gateCharges,List.flatMap_cons,unaryItems,List.map_cons,List.map_nil,List.map_append,chargeMass,
      List.sum_append,List.sum_cons,List.sum_nil,scaleCharge,Int.natAbs_mul,Int.natCast_zero,
      zero_pow (by decide : (2 : Nat) ≠ 0),zero_add,List.length_cons] at ih ⊢
    rw [ih]
    norm_num
    ring

private theorem gate_bond_mass (k : Int) (vs : List Nat) : Budget.edgeMass (gateInteractions k vs) = 8*k.natAbs*vs.length := by
  induction vs with
  | nil => simp [Budget.edgeMass,gateInteractions]
  | cons v tail ih =>
    simp only [gateInteractions,List.flatMap_cons,localBonds,List.map_cons,List.map_nil,List.map_append,Budget.edgeMass,
      List.sum_append,List.sum_cons,List.sum_nil,scaleInteraction,Int.natAbs_mul,List.length_cons] at ih ⊢
    rw [ih]
    norm_num
    ring

def activatedMassCap (b : Nat) : Nat :=
  let n := 1+2*b
  let r := b+4*n
  let mass := 14*(b+2)*n+2*b+1
  let wires := (1+3*n+2*r)*(2*r+1)
  4*(mass+4*(mass+1)*wires)+1

theorem activated_mass_cap {e : Energy} (clean : Fixed.Canonical e.2) {b : Nat} (budget : Budget.mass e ≤ b) :
    Budget.mass (output (activateEnergy e)).1 ≤ activatedMassCap b := by
  let m := activateEnergy e
  let n := 1+2*b
  let r := b+4*n
  let bound := 14*(b+2)*n+2*b+1
  have rows : e.2.length ≤ b := (rows_length_mass fun r hr => (clean.2 r hr).2).trans (by unfold Budget.mass at budget; omega)
  have gates : (gateNames e.2).length ≤ n := by
    have live := endpoints_length_cap e.2
    simp only [gateNames,List.length_cons,n]
    omega
  have scale : (gateScale e).natAbs ≤ b+2 := by
    have eq : gateScale e = (↑(Budget.mass e+2) : Int) := by simp [gateScale]
    rw [eq,Int.natAbs_natCast]
    omega
  have rootCharge : (gateAnchor e).natAbs ≤ (b+2)*n+b+1 := by
    unfold gateAnchor
    rw [sub_eq_add_neg]
    have size := Int.natAbs_add_le (gateScale e*(gateNames e.2).length) (-(e.1+1))
    rw [Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_neg] at size
    have t := Int.natAbs_add_le e.1 1
    have s := Nat.mul_le_mul scale gates
    have fee : e.1.natAbs ≤ b := by unfold Budget.mass at budget; omega
    omega
  have sumCharges : chargeMass m.1 ≤ (b+2)*n+b+1+5*(b+2)*n := by
    have glue := Nat.mul_le_mul (Nat.mul_le_mul_left 5 scale) gates
    change (gateAnchor e).natAbs+chargeMass (gateCharges (gateScale e) (gateNames e.2)) ≤ _
    rw [gate_charge_mass]
    omega
  have sumBonds : Budget.edgeMass m.2 ≤ b+8*(b+2)*n := by
    have glue := Nat.mul_le_mul (Nat.mul_le_mul_left 8 scale) gates
    have old : Budget.edgeMass e.2 ≤ b := by unfold Budget.mass at budget; omega
    have eq : Budget.edgeMass m.2 = Budget.edgeMass e.2+Budget.edgeMass (gateInteractions (gateScale e) (gateNames e.2)) := by
      simp only [m,activateEnergy,Budget.edgeMass,List.map_append,List.sum_append,List.map_map,Function.comp_def,renamedInteraction]
    rw [eq,gate_bond_mass]
    omega
  have mass : magnitude m ≤ bound := by
    rw [magnitude_eq]
    exact (Nat.add_le_add sumCharges sumBonds).trans (le_of_eq (by dsimp only [bound]; ring))
  have chargesLength : m.1.length ≤ 1+3*n := by
    have exactLen : m.1.length = 1+3*(gateNames e.2).length := by
      simp [m,activateEnergy,gateCharges,unaryItems,List.length_flatMap,List.map_const',List.sum_replicate,Nat.mul_comm,Nat.add_comm]
    omega
  have bondsLength : m.2.length ≤ r := by
    have exactLen : m.2.length = e.2.length+4*(gateNames e.2).length := by
      simp [m,activateEnergy,gateInteractions,localBonds,List.length_flatMap,List.map_const',List.sum_replicate,Nat.mul_comm]
    dsimp only [r]
    omega
  have count : (wires m).length ≤ (1+3*n+2*r)*(2*r+1) :=
    (wire_count_bound m).trans (Nat.mul_le_mul (by omega) (by omega))
  have splitBound : magnitude (split m) ≤ bound+4*(bound+1)*((1+3*n+2*r)*(2*r+1)) := by
    rw [split_mass_exact]
    exact Nat.add_le_add mass (Nat.mul_le_mul (Nat.mul_le_mul_left 4 (Nat.add_le_add_right mass 1)) count)
  exact (output_mass_bound m).trans (Nat.add_le_add_right (Nat.mul_le_mul_left 4 splitBound) 1)

#print axioms activated_mass_cap

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit
