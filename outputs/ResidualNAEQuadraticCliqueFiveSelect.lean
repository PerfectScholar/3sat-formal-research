import ResidualNAEQuadraticCliqueFiveRewrite
import ResidualNAEQuadraticCliqueFourSelectMass

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.Recover.FiveBoundary.Select

open Iteration (evalInteger)
open FourBoundary.Select (best box total)

abbrev BalanceKey := FourBoundary.Select.Key

set_option maxHeartbeats 4800000

/-- The radix after a coordinate is larger than every nonzero value that
    coordinate can contribute to an admissible partial sum. -/
def pack (mass : State → Nat) (value : State → Int) : List State → Int
  | [] => 0
  | k::ks => value k + (2*(mass k : Int)+1)*pack mass value ks

private theorem digit_zero {d tail : Int} {mass : Nat} (small : d.natAbs ≤ mass)
    (zero : d + (2*(mass : Int)+1)*tail = 0) : d = 0 ∧ tail = 0 := by
  have size : (2*(mass : Int)+1).natAbs = 2*mass+1 := by omega
  have eq : d = -((2*(mass : Int)+1)*tail) := by omega
  have bound := congrArg Int.natAbs eq
  rw [Int.natAbs_neg,Int.natAbs_mul,size] at bound
  have empty : tail.natAbs = 0 := by
    by_contra h
    have big := Nat.mul_le_mul_left (2*mass+1) (show 1 ≤ tail.natAbs by omega)
    omega
  have t : tail = 0 := Int.natAbs_eq_zero.mp empty
  exact ⟨by simpa [t] using zero,t⟩

theorem pack_zero_iff {mass : State → Nat} {value : State → Int} {ks : List State}
    (bounded : ∀ k ∈ ks, (value k).natAbs ≤ mass k) :
    pack mass value ks = 0 ↔ ∀ k ∈ ks, value k = 0 := by
  induction ks with
  | nil => simp [pack]
  | cons k ks ih =>
    have sub := ih (fun j hj => bounded j (List.mem_cons_of_mem _ hj))
    constructor
    · intro z
      obtain ⟨head,tail⟩ := digit_zero (bounded k List.mem_cons_self) z
      simpa only [List.forall_mem_cons,head,true_and] using sub.mp tail
    · intro z
      rw [pack,z k List.mem_cons_self,sub.mpr (fun j hj => z j (List.mem_cons_of_mem _ hj))]
      simp

private theorem pack_sum {α : Type} (mass : State → Nat) (val : α → State → Int)
    (xs : List α) (ks : List State) :
    (xs.map fun x => pack mass (val x) ks).sum = pack mass (fun k => (xs.map fun x => val x k).sum) ks := by
  induction ks with
  | nil => simp [pack,List.map_const']
  | cons k ks ih => simp only [pack,List.sum_map_add,List.sum_map_mul_left,ih]

private theorem sum_abs_le {α : Type} (xs : List α) (f : α → Int) :
    (xs.map f).sum.natAbs ≤ (xs.map fun x => (f x).natAbs).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons]
    exact (Int.natAbs_add_le ..).trans (Nat.add_le_add_left ih _)

def value (r : Record) (k : State) : Int := (r.1.map fun m => numerator m k).getD 0

def axisMass (rs : List Record) (k : State) : Nat := (rs.map fun r => (value r k).natAbs).sum

def covered (r : Record) : Nat := if r.1.isSome then r.2.length else 0

private theorem spin_add (b : Bool) (x y : Int) :
    intSpin b (x+y) = intSpin b x + intSpin b y := by
  cases b <;> simp [intSpin,add_comm]

private theorem analysis_add (f g : State → Int) (k : State) :
    analysis (fun s => f s + g s) k = analysis f k + analysis g k := by
  simp only [analysis,analyseFace,spin_add,List.sum_map_add]
  ring

theorem pool_coordinate (rs : List Record) (k : State) :
    numerator (pooled rs) k = (rs.map fun r => value r k).sum := by
  induction rs with
  | nil => rcases k with ⟨_ | _,_ | _,_ | _,_ | _⟩ <;> decide
  | cons r rs ih =>
    rcases r with ⟨m,ys⟩
    cases m with
    | none => simpa [pooled,profiles,value] using ih
    | some m =>
      have readAdd : read (pooled ((some m,ys)::rs)) =
          fun s => read m s + read (pooled rs) s := by
        funext s
        simp only [pooled,profiles,List.filterMap_cons,sum_read,List.map_cons,List.sum_cons]
      change analysis (read (pooled ((some m,ys)::rs))) k = _
      rw [readAdd,analysis_add]
      change numerator m k + numerator (pooled rs) k = _
      simpa only [value,Option.map_some,Option.getD_some,List.map_cons,List.sum_cons] using
        congrArg (numerator m k + ·) ih

def key (rs : List Record) (r : Record) : BalanceKey :=
  (pack (axisMass rs) (value r) highMasks,covered r)

theorem packed_iff {rs ws : List Record} (sub : ws.Sublist rs) :
    (total (key rs) ws).1 = 0 ↔ vanishes (pooled ws) = true := by
  have small (k : State) : (ws.map fun r => value r k).sum.natAbs ≤ axisMass rs k :=
    (sum_abs_le ws (fun r => value r k)).trans
      (List.Sublist.sum_le_sum (sub.map _) (fun n _ => Nat.zero_le n))
  change (ws.map fun r => pack (axisMass rs) (value r) highMasks).sum = 0 ↔ _
  rw [pack_sum,pack_zero_iff (fun k _ => small k)]
  simp only [vanishes,List.all_eq_true,beq_iff_eq,pool_coordinate]

private theorem face_bound (f : FourBoundary.State → Int) (k : FourBoundary.State) (mass : Nat)
    (small : ∀ s, (f s).natAbs ≤ mass) : (analyseFace f k).natAbs ≤ 8*mass := by
  let term := fun s => intSpin (signBit k s) (f s)
  have each (s : FourBoundary.State) : (term s).natAbs ≤ mass := by
    cases h : signBit k s <;> simpa [term,intSpin,h] using small s
  have sums := List.sum_le_sum (fun s (_ : s ∈ masks) => each s)
  have size : masks.length = 8 := by decide
  exact (sum_abs_le masks term).trans (by
    rw [List.map_const',List.sum_replicate,size] at sums
    rw [nsmul_eq_mul] at sums
    change _ ≤ 8*mass at sums
    exact sums)

theorem numerator_bound {clauses : Nat} {p : Names} {xs : List Coupling} {m : Profile}
    (ordered : Ordered p) (found : profile clauses p xs = some m) (k : State) :
    (numerator m k).natAbs ≤ 16*Budget.edgeMass xs := by
  have small (s : State) : (read m s).natAbs ≤ Budget.edgeMass xs := by
    obtain ⟨a,_,h⟩ := (relative_profile_exact ordered found s).1
    rw [← h]
    exact PairBoundary.Summary.eval_mass xs a
  have hi := face_bound (fun s => read m (true,s)) k.2 _ (fun s => small (true,s))
  have lo := face_bound (fun s => read m (false,s)) k.2 _ (fun s => small (false,s))
  apply (Int.natAbs_add_le ..).trans
  have spin (b : Bool) (z : Int) : (intSpin b z).natAbs = z.natAbs := by cases b <;> simp [intSpin]
  rw [spin]
  omega

theorem records_axis_bound {clauses : Nat} {p : Names} (ordered : Ordered p) (xs : List Coupling) (k : State) :
    axisMass (records clauses p xs) k ≤ 16*Budget.edgeMass xs := by
  have each (ys : List Coupling) : (value (profile clauses p ys,ys) k).natAbs ≤ 16*Budget.edgeMass ys := by
    cases h : profile clauses p ys with
    | none => simp [value]
    | some m => simpa [value,h] using numerator_bound ordered h k
  unfold axisMass records recordsWith
  simp only [List.map_map,Function.comp_def]
  refine (List.sum_le_sum (fun ys _ => each ys)).trans_eq ?_
  rw [List.sum_map_mul_left]
  congr 1
  exact PortPartition.sum_pieces (portNames p) xs (fun r => r.2.natAbs)

/-- A common unary cap for a DP of fixed arity. The executable box also
    clips this cap by the actual sum of packed absolute values. -/
def scalarCap (cap : Nat) : Nat := (3*cap+2)^5

theorem packed_mass_bound (rs : List Record) {cap : Nat} (h : ∀ k ∈ highMasks, axisMass rs k ≤ cap) :
    (rs.map fun r => (key rs r).1.natAbs).sum ≤ scalarCap cap := by
  have bound (ks : List State) (h : ∀ k ∈ ks, axisMass rs k ≤ cap) :
      (rs.map fun r => (pack (axisMass rs) (value r) ks).natAbs).sum ≤ (3*cap+2)^ks.length := by
    induction ks with
    | nil => simp [pack,List.map_const']
    | cons k ks ih =>
      let rad := 2*axisMass rs k+1
      let b := (3*cap+2)^ks.length
      have rcast : (2*(axisMass rs k : Int)+1).natAbs = rad := by dsimp [rad]; omega
      have bpos : 1 ≤ b := Nat.one_le_pow _ _ (by omega)
      have kcap := h k List.mem_cons_self
      have rc : rad ≤ 2*cap+1 := by dsimp [rad]; omega
      have each (r : Record) : (pack (axisMass rs) (value r) (k::ks)).natAbs ≤
          (value r k).natAbs + rad * (pack (axisMass rs) (value r) ks).natAbs := by
        rw [pack]
        exact (Int.natAbs_add_le ..).trans_eq (by rw [Int.natAbs_mul,rcast])
      refine (List.sum_le_sum (fun r _ => each r)).trans ?_
      rw [List.sum_map_add,List.sum_map_mul_left,List.length_cons,pow_succ']
      change axisMass rs k + rad * _ ≤ (3*cap+2)*b
      have tail := ih (fun j hj => h j (List.mem_cons_of_mem _ hj))
      change _ ≤ b at tail
      calc
        _ ≤ cap + (2*cap+1)*b := Nat.add_le_add kcap (Nat.mul_le_mul rc tail)
        _ ≤ cap*b + (2*cap+1)*b := Nat.add_le_add_right (by simpa using Nat.mul_le_mul_left cap bpos) _
        _ ≤ _ := by rw [← Nat.add_mul]; exact Nat.mul_le_mul_right b (by omega)
  exact bound highMasks h

def decorated (rs : List Record) : List (BalanceKey × Record) := rs.map fun r => (key rs r,r)

def packedMass (ds : List (BalanceKey × Record)) : Nat := (ds.map fun d => d.1.1.natAbs).sum

def choose (cap rows : Nat) (rs : List Record) : List Record :=
  let ds := decorated rs
  (best Prod.fst (box (min (scalarCap cap) (packedMass ds)) rows) ds).map Prod.snd

theorem choose_sound (cap rows : Nat) (rs : List Record) :
    (choose cap rows rs).Sublist rs ∧ vanishes (pooled (choose cap rows rs)) = true := by
  let ds := decorated rs
  let winners := best Prod.fst (box (min (scalarCap cap) (packedMass ds)) rows) ds
  obtain ⟨sub,z⟩ := FourBoundary.Select.best_sound Prod.fst (box _ rows) ds
  change winners.Sublist (rs.map fun r => (key rs r,r)) at sub
  obtain ⟨ws,inside,eq⟩ := List.sublist_map_iff.mp sub
  have picked : choose cap rows rs = ws := by
    change winners.map Prod.snd = ws
    rw [eq,List.map_map]
    exact List.map_id ws
  rw [picked]
  refine ⟨inside,packed_iff inside |>.mp ?_⟩
  change (total Prod.fst winners).1 = 0 at z
  rw [eq] at z
  simpa only [total,List.map_map,Function.comp_def] using z

theorem choose_optimal {cap rows : Nat} {rs ws : List Record}
    (mass : ∀ k ∈ highMasks, axisMass rs k ≤ cap) (room : (rs.map covered).sum ≤ rows)
    (sub : ws.Sublist rs) (zero : vanishes (pooled ws) = true) :
    (ws.map covered).sum ≤ ((choose cap rows rs).map covered).sum := by
  let ds := decorated rs
  let df := fun r => (key rs r,r)
  let cells := box (min (scalarCap cap) (packedMass ds)) rows
  let winners := best Prod.fst cells ds
  have within : FourBoundary.Select.ContainsTotals Prod.fst cells ds := by
    apply FourBoundary.Select.box_contains
    · apply le_min _ le_rfl
      simpa only [ds,decorated,List.map_map,Function.comp_def] using packed_mass_bound rs mass
    · simpa only [ds,decorated,total,List.map_map,Function.comp_def,key] using room
  have feasible : (total Prod.fst (ws.map df)).1 = 0 := by
    simpa only [df,total,List.map_map,Function.comp_def] using (packed_iff sub).mpr zero
  have opt := FourBoundary.Select.best_optimal within (sub.map df) feasible
  change _ ≤ (total Prod.fst winners).2 at opt
  obtain ⟨winnerSub,_⟩ := FourBoundary.Select.best_sound Prod.fst cells ds
  change winners.Sublist (rs.map df) at winnerSub
  obtain ⟨ys,_,eq⟩ := List.sublist_map_iff.mp winnerSub
  change (ws.map covered).sum ≤ ((winners.map Prod.snd).map covered).sum
  rw [eq] at opt ⊢
  simpa only [df,total,List.map_map,Function.comp_def,key] using opt

theorem records_reward (clauses : Nat) (p : Names) (xs : List Coupling) :
    ((records clauses p xs).map covered).sum ≤ xs.length := by
  have each : ∀ ys : List Coupling, covered (profile clauses p ys,ys) ≤ ys.length := by
    intro ys
    cases profile clauses p ys <;> simp [covered]
  have charge (ys : List Coupling) : (ys.map (fun _ => (1 : Nat))).sum = ys.length := by
    simp [List.map_const',List.sum_replicate]
  have partition := PortPartition.sum_pieces (portNames p) xs (fun _ => (1 : Nat))
  simp only [charge] at partition
  simpa only [records,recordsWith,List.map_map,Function.comp_def] using
    (List.sum_le_sum (fun ys (_ : ys ∈ pieces p xs) => each ys)).trans_eq partition

#print axioms pack_zero_iff
#print axioms pool_coordinate
#print axioms packed_iff
#print axioms numerator_bound
#print axioms records_axis_bound
#print axioms packed_mass_bound
#print axioms choose_sound
#print axioms choose_optimal
#print axioms records_reward

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.Recover.FiveBoundary.Select
