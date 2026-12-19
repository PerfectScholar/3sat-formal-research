import ResidualGuardSupportFoldingRun
import ResidualGuardSupportPackingNative
import ResidualGuardSupportFoldingDiscoveryNative

namespace CanonicalResidual.GuardSupport.Folding

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

private abbrev Signal := Literal Nat
private abbrev encSignal := encPair encNat encBool
private abbrev encEnds := encPair encSignal encSignal
private abbrev encPivot := encPair encSignal encEnds
private abbrev encQuery := encPair encCNF encPivot
private abbrev encState := encPair encCNF encUnary
private abbrev encBatch := encList (encPair encPorts encSignal)

private theorem pairRow_poly : ComputableInPolyTime
    (fun q : Clause Nat × Signal × Signal => pairRow q.1 q.2.1 q.2.2)
    (encPair encPorts encEnds) encBool := by
  let arg := encPair encPorts encEnds
  let row := fst encPorts encEnds
  let pair := snd encPorts encEnds
  let ctx := fst arg encSignal
  let elt := snd arg encSignal
  let ends := ctx.snd'
  have all := allWithInput (test := fun (q : Clause Nat × Signal × Signal) p =>
    decide (p = q.2.1) || decide (p = q.2.2)) row
    (bool_or' (decide_eq' elt ends.fst') (decide_eq' elt ends.snd'))
  exact bool_and' (bool_and' (contains row pair.fst') (contains row pair.snd')) all

set_option maxHeartbeats 1600000 in
theorem admissible_poly : ComputableInPolyTime (fun q : CNF Nat × Pivot Signal => admissible q.1 q.2)
    encQuery encBool := by
  let f := fst encCNF encPivot
  let t := snd encCNF encPivot
  let ctx := fst encQuery encPorts
  let row := snd encQuery encPorts
  let v := ctx.snd'.fst'
  let ends := ctx.snd'.snd'
  have left := anyWithInput (test := fun (q : CNF Nat × Pivot Signal) r => pairRow r q.2.1 q.2.2.1)
    f (pairRow_poly.comp (row.prod (v.prod ends.fst')))
  have right := anyWithInput (test := fun (q : CNF Nat × Pivot Signal) r => pairRow r q.2.1 q.2.2.2)
    f (pairRow_poly.comp (row.prod (v.prod ends.snd')))
  have absent : ComputableInPolyTime (fun q : (CNF Nat × Pivot Signal) × Clause Nat => !q.2.contains q.1.2.1)
      (encPair encQuery encPorts) encBool := bool_not.comp (contains row v)
  have kept := allWithInput (test := fun (q : CNF Nat × Pivot Signal) r =>
      !r.contains q.2.1 || r.contains q.2.2.1 || r.contains q.2.2.2) f
    (bool_or' (bool_or' absent (contains row ends.fst')) (contains row ends.snd'))
  have d₁ := bool_not.comp (decide_eq' t.fst' t.snd'.fst')
  have d₂ := bool_not.comp (decide_eq' t.fst' t.snd'.snd')
  have d₃ := bool_not.comp (decide_eq' t.snd'.fst' t.snd'.snd')
  exact bool_and' (bool_and' (bool_and' (bool_and' (bool_and' d₁ d₂) d₃) left) right) kept

set_option maxHeartbeats 1600000 in
private theorem cartesian_poly {α β : Type} (encA : α ↪ List Bool) (encB : β ↪ List Bool) :
    ComputableInPolyTime (fun p : List α × List β => cartesian p.1 p.2)
      (encPair (encList encA) (encList encB)) (encList (encPair encA encB)) := by
  let arg := encPair (encList encA) (encList encB)
  let params := encPair arg encA
  have ys := (snd (encList encA) (encList encB)).comp (fst arg encA)
  have item := ((snd arg encA).comp (fst params encB)).prod (snd params encB)
  have single : ComputableInPolyTime (fun q : (List α × List β) × α => q.1.2.map (fun y => (q.2,y)))
      params (encList (encPair encA encB)) :=
    mapWithInput (f := fun (q : (List α × List β) × α) y => (q.2,y)) ys item
  exact flatMapWithInput (f := fun (p : List α × List β) x => p.2.map (fun y => (x,y)))
    (fst (encList encA) (encList encB)) single

theorem choose_poly : ComputableInPolyTime (choose (α := Signal)) encCNF (encOption encPivot) := by
  let inputs := flatten encSignal
  have pairs := (cartesian_poly encSignal encSignal).comp (inputs.prod inputs)
  have triples := (cartesian_poly encSignal encEnds).comp (inputs.prod pairs)
  exact findWithInput (test := fun f t => admissible f t) triples admissible_poly

set_option maxHeartbeats 1600000 in
private theorem identify_poly : ComputableInPolyTime (fun q : Pivot Signal × Signal => identify q.1 q.2)
    (encPair encPivot encSignal) encSignal := by
  let t := fst encPivot encSignal
  let p := snd encPivot encSignal
  have run := (decide_eq' p t.snd'.snd').ite t.snd'.fst' p
  exact run.of_enc_eq (fun q => by simp [identify])

set_option maxHeartbeats 1600000 in
theorem fold_poly : ComputableInPolyTime (fun q : CNF Nat × Pivot Signal => fold q.1 q.2) encQuery encCNF := by
  let ctx := fst encQuery encPorts
  let row := snd encQuery encPorts
  have absent : ComputableInPolyTime (fun q : (CNF Nat × Pivot Signal) × Clause Nat => !q.2.contains q.1.2.1)
      (encPair encQuery encPorts) encBool := bool_not.comp (contains row ctx.snd'.fst')
  have keep := filterWithInput (test := fun (q : CNF Nat × Pivot Signal) r => !r.contains q.2.1)
    (fst encCNF encPivot) absent
  let rowCtx := encPair encPivot encPorts
  have translate := mapWithInput (f := fun (q : Pivot Signal × Clause Nat) p => identify q.1 p)
    (snd encPivot encPorts) (identify_poly.comp ((fst rowCtx encSignal).fst'.prod (snd rowCtx encSignal)))
  exact mapWithInput (f := fun (q : CNF Nat × Pivot Signal) r => r.map (identify q.2))
    keep (translate.comp (ctx.snd'.prod row))

theorem pickStep_poly : ComputableInPolyTime (pickStep (α := Signal)) encCNF (encOption encState) := by
  let batch := snd encCNF encBatch
  have tail := Packing.remaining_poly.comp (id' (encIn := encPair encCNF encBatch))
  have fromBatch := optionMapWithInput (encC := encState) (f := fun (f : CNF Nat) ps =>
      (Packing.remaining f ps, ps.length)) Packing.choose_poly
    (tail.prod ((length_list (encPair encPorts encSignal)).comp batch))
  have lead := (optionSome encState).comp (fold_poly.prod (const (encOut := encUnary) 1))
  have run := optionElimWithInput (body := fun (f : CNF Nat) t => some (fold f t, 1))
    (chooseDirect_poly admissible_poly) fromBatch lead
  exact run.of_enc_eq (fun f => by cases h : chooseDirect f <;> simp [pickStep,h])

private theorem advance_poly : ComputableInPolyTime (advance (α := Signal)) encState encState := by
  let old := fst encState encState
  let new := snd encState encState
  have run := optionElimWithInput (body := fun (x : State Signal) y => (y.1, y.2 + x.2))
    (pickStep_poly.comp (fst encCNF encUnary)) id' (new.fst'.prod (unary_add' new.snd' old.snd'))
  exact run.of_enc_eq (fun s => by cases h : pickStep s.1 <;> simp [advance,h])

private theorem row_bytes (r : Clause Nat) (n : Nat) (cap : ∀ p ∈ r, (encSignal p).length ≤ n) :
    (encPorts r).length ≤ r.length * (2*n+1) := by
  induction r with
  | nil => simp [encPorts]
  | cons p tail ih =>
    have hp := cap p List.mem_cons_self
    have ht := ih (fun q h => cap q (List.mem_cons_of_mem p h))
    change (encList encSignal (p :: tail)).length ≤ _
    rw [encList_cons,List.length_append,length_frame]
    change 2*(encSignal p).length+1+(encPorts tail).length ≤ (tail.length+1)*(2*n+1)
    rw [Nat.add_mul,Nat.one_mul]
    omega

theorem cnf_bytes (g : CNF Nat) (n : Nat) (cap : ∀ p ∈ g.flatten, (encSignal p).length ≤ n) :
    (encCNF g).length ≤ (g.map List.length).sum * (4*n+2) + g.length := by
  induction g with
  | nil => simp [encCNF]
  | cons r tail ih =>
    have rb := row_bytes r n (fun p hp => cap p (List.mem_flatten.mpr ⟨r,List.mem_cons_self,hp⟩))
    have tb := ih (fun p hp => cap p (List.mem_append_right _ hp))
    change (encList encPorts (r :: tail)).length ≤ _
    rw [encList_cons,List.length_append,length_frame]
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul]
    have calcR : r.length * (4*n+2) = 2 * (r.length * (2*n+1)) := by ring
    rw [calcR]
    change 2*(encPorts r).length+1+(encCNF tail).length ≤ _
    omega

theorem slots_le_bytes (f : CNF Nat) : (f.map List.length).sum ≤ (encCNF f).length := by
  induction f with
  | nil => simp
  | cons r tail ih =>
    have row : r.length ≤ (encPorts r).length := length_le_length_encList encSignal r
    change (List.map List.length (r :: tail)).sum ≤ (encList encPorts (r :: tail)).length
    rw [encList_cons,List.length_append,length_frame]
    simp only [List.map_cons,List.sum_cons]
    change r.length + (tail.map List.length).sum ≤ 2*(encPorts r).length+1+(encCNF tail).length
    omega

theorem sum_le_of_sublist {a b : List Nat} (h : a.Sublist b) : a.sum ≤ b.sum := by
  induction h with
  | slnil => exact le_rfl
  | cons x _ ih => simp only [List.sum_cons]; omega
  | cons_cons x _ ih => simp only [List.sum_cons]; omega

theorem rounds_storage (f : CNF Nat) (k : Nat) (fuel : k ≤ f.length) :
    (encState (rounds f k)).length ≤ 2*((encCNF f).length*(4*(encCNF f).length+2)+(encCNF f).length)+1+
      2*(encCNF f).length := by
  obtain ⟨widths, labels, cost⟩ := rounds_shape f k
  let n := (encCNF f).length
  have rowCount : (rounds f k).1.length ≤ f.length := by simpa only [List.length_map] using widths.length_le
  have slotCount : ((rounds f k).1.map List.length).sum ≤ n := (sum_le_of_sublist widths).trans (slots_le_bytes f)
  have originalRows : f.length ≤ n := length_le_length_encList encPorts f
  have bytes := cnf_bytes (rounds f k).1 n (fun p used => by
    obtain ⟨r, inF, seen⟩ := List.mem_flatten.mp (labels used)
    exact (length_le_encList_of_mem encSignal seen).trans (length_le_encList_of_mem encPorts inF))
  have slots := Nat.mul_le_mul_right (4*n+2) slotCount
  have matrix := bytes.trans (Nat.add_le_add slots (rowCount.trans originalRows))
  have counter := cost.trans (Nat.mul_le_mul_left 2 (fuel.trans originalRows))
  rw [length_encPair,encUnary_apply,List.length_replicate]
  change 2*(encCNF (rounds f k).1).length+1+(rounds f k).2 ≤ 2*(n*(4*n+2)+n)+1+2*n
  exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 2 matrix) 1) counter

theorem reduce_poly : ComputableInPolyTime (reduce (α := Signal)) encCNF encState := by
  let fuel := length_list encPorts
  have init : ComputableInPolyTime (start (α := Signal)) encCNF encState := id'.prod (const 0)
  have base : PolyBounded (fun f : CNF Nat => (encCNF f).length) (fun f => (encCNF f).length) := PolyBounded.self
  have linear := (PolyBounded.const 2).mul base
  have clause := base.mul (((PolyBounded.const 4).mul base).add (.const 2))
  have bound := (((PolyBounded.const 2).mul (clause.add base)).add (.const 1)).add linear
  exact iterate fuel init advance_poly bound (fun f k hk => rounds_storage f k hk)

private theorem answer_poly : ComputableInPolyTime (fun q : State Signal × Nat => answer q.1 q.2)
    (encPair encState encNat) (encOption encBool) := by
  let s := fst encState encNat
  let rows := s.fst'
  have over := binary_lt' (snd encState encNat) (unary_to_binary.comp s.snd')
  have bad := contains rows (const ([] : Clause Nat))
  have empty := decide_eq' rows (const ([] : CNF Nat))
  exact (bool_or' over bad).ite (const (some false)) (empty.ite (const (some true)) (const none))

def solve (q : Packet) : Option Bool := answer (reduce q.1) q.2

theorem solve_exact (q : Packet) {b : Bool} (found : solve q = some b) : b = true ↔ q ∈ SmallSupport :=
  (answer_exact found).trans (rounds_exact q.1 q.1.length q.2)

theorem solve_poly : ComputableInPolyTime solve encPacket (encOption encBool) :=
  answer_poly.comp ((reduce_poly.comp (fst encCNF encNat)).prod (snd encCNF encNat))

def probeThree (f : CNF Nat) : Option Bool :=
  match Packing.probeThree f with
  | some b => some b
  | none => solve (prepareThree f)

theorem probeThree_exact (f : CNF Nat) {b : Bool} (found : probeThree f = some b) : b = true ↔ f ∈ ThreeSAT := by
  cases old : Packing.probeThree f with
  | none =>
    have hit : solve (prepareThree f) = some b := by simpa only [probeThree,old] using found
    exact (solve_exact _ hit).trans (prepareThree_exact f).symm
  | some a =>
    have eq : a = b := by simpa only [probeThree,old,Option.some.injEq] using found
    subst b
    exact Packing.probeThree_exact _ old

theorem probeThree_poly : ComputableInPolyTime probeThree encCNF (encOption encBool) := by
  have run := optionElimWithInput (body := fun (_ : CNF Nat) b => some b) Packing.probeThree_poly
    (solve_poly.comp prepareThree_poly) ((optionSome encBool).comp (snd encCNF encBool))
  exact run.of_enc_eq (fun f => by cases h : Packing.probeThree f <;> simp [probeThree,h])

end CanonicalResidual.GuardSupport.Folding

#print axioms CanonicalResidual.GuardSupport.Folding.probeThree_exact
#print axioms CanonicalResidual.GuardSupport.Folding.probeThree_poly
