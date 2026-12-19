import ResidualNAEQuadraticCliqueFourSelect
import ResidualNAEQuadraticCliqueBoundaryClosure

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.Recover.FourBoundary.Select

open Cslib.Logic.PL
open Iteration (evalInteger)

set_option maxHeartbeats 4200000

def box (bound rows : Nat) : List Key :=
  (List.range (2*bound+1)).flatMap fun (i : Nat) =>
    (List.range (rows+1)).map fun count => ((i : Int)-(bound : Int),count)

theorem mem_box {bound rows : Nat} {k : Key} :
    k ∈ box bound rows ↔ k.1.natAbs ≤ bound ∧ k.2 ≤ rows := by
  rcases k with ⟨bal,n⟩
  constructor
  · intro h
    obtain ⟨i,hi,h⟩ := List.mem_flatMap.mp h
    obtain ⟨j,hj,eq⟩ := List.mem_map.mp h
    have iBound := List.mem_range.mp hi
    have jBound := List.mem_range.mp hj
    cases eq
    omega
  · rintro ⟨bounds,hn⟩
    let i := (bal+(bound : Int)).toNat
    have lo : 0 ≤ bal+(bound : Int) := by omega
    have hi : i < 2*bound+1 := by dsimp [i]; omega
    have exact_i : (i : Int)-(bound : Int) = bal := by dsimp [i]; omega
    exact List.mem_flatMap.mpr ⟨i,List.mem_range.mpr hi,
      List.mem_map.mpr ⟨n,List.mem_range.mpr (Nat.lt_succ_of_le hn),by simp [exact_i]⟩⟩

theorem box_length (bound rows : Nat) : (box bound rows).length = (2*bound+1)*(rows+1) := by
  simp [box,List.length_flatMap,List.map_const',List.sum_replicate]

private theorem sum_abs_le {α : Type} (xs : List α) (f : α → Int) :
    (xs.map f).sum.natAbs ≤ (xs.map fun x => (f x).natAbs).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons]
    exact (Int.natAbs_add_le ..).trans (Nat.add_le_add_left ih _)

theorem box_contains {α : Type} {price : α → Key} {xs : List α} {bound rows : Nat}
    (balances : (xs.map fun x => (price x).1.natAbs).sum ≤ bound)
    (rewards : (total price xs).2 ≤ rows) : ContainsTotals price (box bound rows) xs := by
  intro ws sub
  refine mem_box.mpr ⟨?_,?_⟩
  · exact (sum_abs_le ws (fun x => (price x).1)).trans
      ((List.Sublist.sum_le_sum (sub.map _) (fun n _ => Nat.zero_le n)).trans balances)
  · exact (List.Sublist.sum_le_sum (sub.map _) (fun n _ => Nat.zero_le n)).trans rewards

theorem pieces_charge {α : Type} [AddCommMonoid α] (p : Ports) (xs : List Coupling) (f : Coupling → α) :
    ((pieces p xs).map fun ys => (ys.map f).sum).sum = (xs.map f).sum := by
  let t := PortPartition.tag (PortPartition.routing (portNames p) xs) xs
  simpa only [pieces,PortPartition.pieces,PortPartition.tag,t,List.map_map,Function.comp_def] using
    ComponentMinimum.partition_sum t f

theorem pieces_rows (p : Ports) (xs : List Coupling) :
    ((pieces p xs).map List.length).sum = xs.length := by
  have one (ys : List Coupling) : (ys.map (fun _ => (1 : Nat))).sum = ys.length := by
    simp [List.map_const',List.sum_replicate]
  simpa only [one] using pieces_charge p xs (fun _ => (1 : Nat))

theorem profile_quartic_mass {clauses : Nat} {p : Ports} {xs : List Coupling} {m : Profile}
    (order : Ordered p) (found : profile clauses p xs = some m) :
    (quartic m).natAbs ≤ 8*Budget.edgeMass xs := by
  let term := fun s => intSpin (signBit allThree s) (read m s)
  have each (s : State) : (term s).natAbs ≤ Budget.edgeMass xs := by
    obtain ⟨a,_,hit⟩ := (profile_exact order found s).1
    have cap := PairBoundary.Summary.eval_mass xs a
    rw [hit] at cap
    cases bit : signBit allThree s <;> simpa [term,intSpin,bit] using cap
  have terms : (masks.map fun s => (term s).natAbs).sum ≤
      (masks.map fun _ => Budget.edgeMass xs).sum := List.sum_le_sum (fun s _ => each s)
  have size : masks.length = 8 := by decide
  have sumConst : (masks.map fun _ => Budget.edgeMass xs).sum = 8*Budget.edgeMass xs := by
    rw [List.map_const',List.sum_replicate,size]
    simp
  exact (sum_abs_le masks term).trans (terms.trans_eq sumConst)

def price (r : Record) : Key :=
  match r.1 with
  | none => (0,0)
  | some m => (quartic m,r.2.length)

def chargeMass (rs : List Record) : Nat := (rs.map fun r => (price r).1.natAbs).sum

def choose (bound rows : Nat) (rs : List Record) : List Record :=
  best price (box (min bound (chargeMass rs)) rows) rs

def selectedRecords (bound clauses : Nat) (p : Ports) (xs : List Coupling) : List Record :=
  choose bound xs.length (records clauses p xs)

theorem records_charge_mass {clauses : Nat} {p : Ports} (order : Ordered p) (xs : List Coupling) :
    chargeMass (records clauses p xs) ≤ 8*Budget.edgeMass xs := by
  have each (ys : List Coupling) :
      (price (profile clauses p ys,ys)).1.natAbs ≤ 8*Budget.edgeMass ys := by
    cases found : profile clauses p ys with
    | none => simp [price]
    | some m => exact (by simpa [price,found] using profile_quartic_mass order found)
  simp only [chargeMass,records,recordsWith,List.map_map,Function.comp_def]
  calc
    _ ≤ ((pieces p xs).map fun ys => 8*Budget.edgeMass ys).sum :=
      List.sum_le_sum (fun ys _ => each ys)
    _ = 8*Budget.edgeMass xs := by
      rw [List.sum_map_mul_left]
      congr 1
      exact pieces_charge p xs (fun r => r.2.natAbs)

theorem records_rows (clauses : Nat) (p : Ports) (xs : List Coupling) :
    (total price (records clauses p xs)).2 ≤ xs.length := by
  have each (ys : List Coupling) : (price (profile clauses p ys,ys)).2 ≤ ys.length := by
    cases profile clauses p ys <;> simp [price]
  simp only [total,records,recordsWith,List.map_map,Function.comp_def]
  exact (List.sum_le_sum (fun ys _ => each ys)).trans_eq (pieces_rows p xs)

theorem selected_exact (bound clauses : Nat) (p : Ports) (xs : List Coupling) :
    (selectedRecords bound clauses p xs).Sublist (records clauses p xs) ∧
    (total price (selectedRecords bound clauses p xs)).1 = 0 :=
  best_sound price (box _ xs.length) (records clauses p xs)

theorem selected_maximal {bound clauses : Nat} {p : Ports} {xs : List Coupling} {rs : List Record}
    (order : Ordered p) (cap : 8*Budget.edgeMass xs ≤ bound) (sub : rs.Sublist (records clauses p xs))
    (zero : (total price rs).1 = 0) :
    (total price rs).2 ≤ (total price (selectedRecords bound clauses p xs)).2 :=
  best_optimal (box_contains (le_min ((records_charge_mass order xs).trans cap) le_rfl)
    (records_rows clauses p xs)) sub zero

theorem compiled_mass {f : CNF Nat} {e : Energy} (fromRaw : compile f = some e) : Budget.mass e ≤ 4*f.length := by
  unfold compile at fromRaw
  split at fromRaw
  · rw [← Option.some.inj fromRaw]
    have edges := (coalesced_mass (occurrences f)).trans (occurrences_bound f)
    change (-(f.length : Int)).natAbs + Budget.edgeMass (coalesce (occurrences f)) ≤ _
    change Budget.edgeMass (coalesce (occurrences f)) ≤ _ at edges
    simp only [Int.natAbs_neg,Int.natAbs_natCast]
    omega
  · simp at fromRaw

theorem compiled_box {f : CNF Nat} {e : Energy} (fromRaw : compile f = some e) :
    8*Budget.edgeMass (BoundaryClosure.close f.length e).2 ≤ 64*f.length := by
  have bound := (BoundaryClosure.intermediate_sharp_mass f.length e e.2.length).2.2
  have input := compiled_mass fromRaw
  change Budget.mass (BoundaryClosure.close f.length e) ≤ _ at bound
  have edges : Budget.edgeMass (BoundaryClosure.close f.length e).2 ≤
      Budget.mass (BoundaryClosure.close f.length e) := Nat.le_add_left ..
  omega

#print axioms box_contains
#print axioms box_length
#print axioms profile_quartic_mass
#print axioms records_charge_mass
#print axioms selected_exact
#print axioms selected_maximal
#print axioms compiled_box

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.Recover.FourBoundary.Select
