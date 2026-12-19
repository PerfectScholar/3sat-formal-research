import ResidualNAEQuadraticCliqueDensePairsPortProfiles
import ResidualNAEQuadraticCliqueDensePairsPortScore

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.DensePairs

open Recover
open Iteration (evalInteger)

set_option maxHeartbeats 5400000
attribute [local irreducible] pad

private theorem option_score {P : Type} (read : P → Int) (rs : List (Option P × List Coupling)) (a : Nat → Bool)
    (known : ∀ m ys, (some m,ys) ∈ rs → read m = evalInteger ys a) :
    ((rs.filterMap Prod.fst).map read).sum +
      evalInteger (rs.flatMap (fun r => if r.1.isSome then [] else r.2)) a =
      (rs.map (fun r => evalInteger r.2 a)).sum := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    have tail := ih (fun m ys seen => known m ys (List.mem_cons_of_mem r seen))
    rcases r with ⟨_ | m,ys⟩
    · simp only [List.filterMap_cons_none,List.flatMap_cons,Option.isSome_none,Bool.false_eq_true,ite_false,
        TripleBoundary.eval_append,List.map_cons,List.sum_cons]
      omega
    · have same := known m ys List.mem_cons_self
      rw [List.filterMap_cons_some (f := Prod.fst) (a := (some m,ys)) (b := m) rfl]
      simp only [List.flatMap_cons,Option.isSome_some,ite_true,List.nil_append,
        List.map_cons,List.sum_cons]
      omega

private theorem default_score {P : Type} (read : P → Int) (zero : P) (empty : read zero = 0)
    (rs : List (Option P × List Coupling)) :
    (rs.map (fun r => read (r.1.getD zero))).sum = ((rs.filterMap Prod.fst).map read).sum := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    rcases r with ⟨_ | m,ys⟩
    · simp only [List.map_cons,List.sum_cons,Option.getD_none,empty,zero_add,List.filterMap_cons_none,ih]
    · rw [List.filterMap_cons_some (f := Prod.fst) (a := (some m,ys)) (b := m) rfl]
      simp only [List.map_cons,List.sum_cons,Option.getD_some,ih]

private theorem triple_agrees {p : TripleBoundary.Ports} {a b : Nat → Bool}
    (h : TripleBoundary.relative p a = TripleBoundary.relative p b) :
    ∀ v ∈ triplePorts p, (a v ^^ a p.1) = (b v ^^ b p.1) := by
  intro v hv
  simp only [triplePorts,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl | rfl | rfl
  · simp
  · simpa [TripleBoundary.relative,Bool.xor_comm] using congrArg Prod.fst h
  · simpa [TripleBoundary.relative,Bool.xor_comm] using congrArg Prod.snd h

private theorem beq_agrees {a b c d : Bool} (h : (a == b) = (c == d)) :
    (b ^^ a) = (d ^^ c) := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all

private theorem four_agrees {p : FourBoundary.Ports} {a b : Nat → Bool}
    (h : FourBoundary.agreement p a = FourBoundary.agreement p b) :
    ∀ v ∈ FourBoundary.portNames p, (a v ^^ a p.1) = (b v ^^ b p.1) := by
  intro v hv
  simp only [FourBoundary.portNames,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl
  · simp
  · exact beq_agrees (congrArg Prod.fst h)
  · exact beq_agrees (congrArg (fun s => s.2.1) h)
  · exact beq_agrees (congrArg (fun s => s.2.2) h)

theorem PortObstruction.triple_raw_score {e : Energy} (shape : PortObstruction e.2) (clauses : Nat) {p : TripleBoundary.Ports} (ordered : TripleBoundary.Ordered p)
    (a : Nat → Bool) :
    let raw := TripleBoundary.rawRewrite clauses p e
    let m := TripleBoundary.pooledProfile clauses p e.2
    evalInteger raw.2 a - raw.1 = TripleBoundary.scale m * (evalInteger e.2 a - e.1) := by
  let xs := e.2
  let raw := TripleBoundary.rawRewrite clauses p e
  let rs := TripleBoundary.records clauses p xs
  let m := TripleBoundary.pooledProfile clauses p xs
  let read := fun p' => TripleBoundary.read p' (TripleBoundary.relative p a)
  obtain ⟨main,seen,cover,others⟩ := shape.port_piece_carries (triplePorts p) (by change 3 ≤ 5; decide)
  have canon := port_piece_canonical shape.canonical seen
  have refuse := shape.triple_profile_refuses canon cover clauses
  have known (m' : TripleBoundary.Profile) (ys : List Coupling) (used : (some m',ys) ∈ rs) :
      read m' = evalInteger ys a := by
    obtain ⟨part,inPieces,eq⟩ := List.mem_map.mp used
    have found : TripleBoundary.profile clauses p part = some m' := congrArg Prod.fst eq
    have same : part = ys := congrArg Prod.snd eq
    subst part
    have off : ys ≠ main := fun eq => by rw [eq,refuse] at found; cases found
    have portSeen : ys ∈ PortPartition.pieces (triplePorts p) xs := by rw [← triple_pieces_ports]; exact inPieces
    obtain ⟨b,agrees,cost⟩ := (TripleBoundary.profile_exact ordered found (TripleBoundary.relative p a)).1
    exact cost.symm.trans (eval_of_port_agreement p.1 (others ys portSeen off) (triple_agrees agrees))
  have empty : read (0,0,0,0) = 0 := by
    unfold read
    rcases TripleBoundary.relative p a with ⟨_ | _,_ | _⟩ <;> rfl
  have merged := option_score read rs a known
  rw [← default_score read (0,0,0,0) empty] at merged
  have pieces : (rs.map (fun r => evalInteger r.2 a)).sum = evalInteger xs a := by
    simp only [rs,TripleBoundary.records,List.map_map,Function.comp_def,TripleBoundary.eval_pieces]
  have exactValue : TripleBoundary.read m (TripleBoundary.relative p a) +
      evalInteger (TripleBoundary.retained rs) a = evalInteger xs a := by
    change TripleBoundary.read (TripleBoundary.sumProfiles (TripleBoundary.menus rs)) (TripleBoundary.relative p a) +
      evalInteger (TripleBoundary.retained rs) a = evalInteger xs a
    rw [TripleBoundary.sum_read]
    simpa only [read,TripleBoundary.menus,TripleBoundary.retained,List.map_map,Function.comp_def,pieces] using merged
  have score := TripleBoundary.assembled_score p e.1 rs
    (TripleBoundary.combined_parity (clauses := clauses) ordered xs) a
  change (TripleBoundary.emit p m).1 + evalInteger raw.2 a =
    TripleBoundary.scale m * (TripleBoundary.read m (TripleBoundary.relative p a) +
      evalInteger (TripleBoundary.retained rs) a) at score
  rw [exactValue] at score
  change evalInteger raw.2 a - (TripleBoundary.scale m * e.1 - (TripleBoundary.emit p m).1) =
    TripleBoundary.scale m * (evalInteger xs a - e.1)
  linear_combination score

theorem PortObstruction.triple_next_refuses {e : Energy} (shape : PortObstruction e.2) (clauses : Nat) : TripleBoundary.next clauses e = none := by
  apply List.findSome?_eq_none_iff.mpr
  intro p seen
  have order := (TripleBoundary.candidate_spec seen).1
  have nonzero : TripleBoundary.scale (TripleBoundary.pooledProfile clauses p e.2) ≠ 0 := by
    unfold TripleBoundary.scale
    split <;> decide
  have bound := rows_of_scaled_score (source := e)
    (ordinary := TripleBoundary.rawRewrite clauses p e)
    shape.canonical nonzero (shape.triple_raw_score clauses order)
  exact ite_eq_right (not_lt.mpr bound)

theorem PortObstruction.four_offered_score {e : Energy} (shape : PortObstruction e.2) {clauses : Nat} {p : FourBoundary.Ports} (ordered : FourBoundary.Ordered p)
    {offer : List Coupling → Option FourBoundary.Profile}
    (valid : ∀ ys m, offer ys = some m → FourBoundary.profile clauses p ys = some m)
    (degree : FourBoundary.quartic (FourBoundary.sumProfiles
      (FourBoundary.menus (FourBoundary.recordsWith p e.2 offer))) = 0) (a : Nat → Bool) :
    let rs := FourBoundary.recordsWith p e.2 offer
    let m := FourBoundary.sumProfiles (FourBoundary.menus rs)
    let raw := FourBoundary.assemble p e.1 rs
    evalInteger raw.2 a - raw.1 = FourBoundary.scale m * (evalInteger e.2 a - e.1) := by
  let xs := e.2
  let rs := FourBoundary.recordsWith p xs offer
  let m := FourBoundary.sumProfiles (FourBoundary.menus rs)
  let raw := FourBoundary.assemble p e.1 rs
  let read := fun m' => FourBoundary.read m' (FourBoundary.agreement p a)
  obtain ⟨main,seen,cover,others⟩ := shape.port_piece_carries (FourBoundary.portNames p) (by change 4 ≤ 5; decide)
  have refuse := shape.four_profile_refuses (port_piece_canonical shape.canonical seen) cover clauses
  have known (m' : FourBoundary.Profile) (ys : List Coupling) (used : (some m',ys) ∈ rs) :
      read m' = evalInteger ys a := by
    obtain ⟨part,inPieces,eq⟩ := List.mem_map.mp used
    have picked : offer part = some m' := congrArg Prod.fst eq
    have same : part = ys := congrArg Prod.snd eq
    subst part
    have found := valid ys m' picked
    have off : ys ≠ main := fun eq => by rw [eq,refuse] at found; cases found
    obtain ⟨b,agrees,cost⟩ := (FourBoundary.profile_exact ordered found (FourBoundary.agreement p a)).1
    exact cost.symm.trans (eval_of_port_agreement p.1 (others ys inPieces off) (four_agrees agrees))
  have empty : read ((0,0,0,0),(0,0,0,0)) = 0 := by
    unfold read
    rcases FourBoundary.agreement p a with ⟨_ | _,_ | _,_ | _⟩ <;> rfl
  have merged := option_score read rs a known
  rw [← default_score read ((0,0,0,0),(0,0,0,0)) empty] at merged
  have pieces : (rs.map (fun r => evalInteger r.2 a)).sum = evalInteger xs a := by
    simp only [rs,FourBoundary.recordsWith,List.map_map,Function.comp_def,FourBoundary.pieces,PortPartition.eval_pieces]
  have exactValue : FourBoundary.read m (FourBoundary.agreement p a) +
      evalInteger (FourBoundary.retained rs) a = evalInteger xs a := by
    change FourBoundary.read (FourBoundary.sumProfiles (FourBoundary.menus rs)) (FourBoundary.agreement p a) +
      evalInteger (FourBoundary.retained rs) a = evalInteger xs a
    rw [FourBoundary.sum_read]
    simpa only [read,FourBoundary.menus,FourBoundary.retained,List.map_map,Function.comp_def,pieces] using merged
  have score := FourBoundary.assembled_score p e.1 rs
    (FourBoundary.combined_parity ordered xs valid) degree a
  change (FourBoundary.emit p m).1 + evalInteger raw.2 a =
    FourBoundary.scale m * (FourBoundary.read m (FourBoundary.agreement p a) +
      evalInteger (FourBoundary.retained rs) a) at score
  rw [exactValue] at score
  change evalInteger raw.2 a - (FourBoundary.scale m * e.1 - (FourBoundary.emit p m).1) =
    FourBoundary.scale m * (evalInteger xs a - e.1)
  linear_combination score

theorem PortObstruction.four_next_refuses {e : Energy} (shape : PortObstruction e.2) (clauses : Nat) : FourBoundary.Select.next clauses e = none := by
  apply List.findSome?_eq_none_iff.mpr
  intro p seen
  have order := FourBoundary.candidate_ordered seen
  obtain ⟨offer,align,valid,degree⟩ := FourBoundary.Select.selected_layout (64*clauses) clauses p e.2
  rw [← align] at degree
  have nonzero : FourBoundary.scale (FourBoundary.sumProfiles
      (FourBoundary.menus (FourBoundary.recordsWith p e.2 offer))) ≠ 0 := by
    unfold FourBoundary.scale
    split <;> decide
  have bound := rows_of_scaled_score shape.canonical nonzero (shape.four_offered_score order valid degree)
  rw [align] at bound
  have short : ¬ (Budget.normalize (FourBoundary.Select.selectedRaw (64*clauses) clauses e p)).2.length <
      e.2.length := not_lt.mpr bound
  simp [FourBoundary.Select.rewriteAt,short]

private theorem sum_same_parity {P : Type} (xs : List P) (f g : P → Int)
    (each : ∀ x ∈ xs, f x % 2 = g x % 2) : (xs.map f).sum % 2 = (xs.map g).sum % 2 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons]
    rw [Int.add_emod (f x),Int.add_emod (g x),each x List.mem_cons_self,
      ih (fun x h => each x (List.mem_cons_of_mem _ h))]

theorem PortObstruction.five_offered_score {e : Energy} (shape : PortObstruction e.2) {clauses : Nat} {p : FiveBoundary.Names} (ordered : FiveBoundary.Ordered p)
    {offer : List Coupling → Option FiveBoundary.Profile}
    (valid : ∀ ys m, offer ys = some m → FiveBoundary.profile clauses p ys = some m)
    (degree : FiveBoundary.vanishes (FiveBoundary.pooled (FiveBoundary.recordsWith p e.2 offer)) = true)
    (a : Nat → Bool) :
    let rs := FiveBoundary.recordsWith p e.2 offer
    let m := FiveBoundary.pooled rs
    let raw := FiveBoundary.assemble p e.1 rs
    evalInteger raw.2 a - raw.1 = FiveBoundary.scale m * (evalInteger e.2 a - e.1) := by
  let xs := e.2
  let rs := FiveBoundary.recordsWith p xs offer
  let m := FiveBoundary.pooled rs
  let raw := FiveBoundary.assemble p e.1 rs
  let read := fun m' => FiveBoundary.read m' (FiveBoundary.relative p a)
  obtain ⟨main,seen,cover,others⟩ := shape.port_piece_carries (FiveBoundary.portNames p) (by change 5 ≤ 5; decide)
  have refuse := shape.five_profile_refuses (port_piece_canonical shape.canonical seen) cover clauses
  have known (m' : FiveBoundary.Profile) (ys : List Coupling) (used : (some m',ys) ∈ rs) :
      read m' = evalInteger ys a := by
    obtain ⟨part,inPieces,eq⟩ := List.mem_map.mp used
    have picked : offer part = some m' := congrArg Prod.fst eq
    have same : part = ys := congrArg Prod.snd eq
    subst part
    have found := valid ys m' picked
    have off : ys ≠ main := fun eq => by rw [eq,refuse] at found; cases found
    obtain ⟨b,agrees,cost⟩ := (FiveBoundary.profile_exact ordered found (fun i => a (FiveBoundary.names p i))).1
    have boundary (v : Nat) (hv : v ∈ FiveBoundary.portNames p) : b v = a v := by
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hv
      exact agrees i
    have constant : evalInteger ys b = evalInteger ys a := by
      unfold evalInteger
      apply congrArg List.sum
      apply List.map_congr_left
      intro r hr
      obtain ⟨one,two⟩ := others ys inPieces off r hr
      simp only [boundary _ one,boundary _ two]
    exact (by simpa only [read,FiveBoundary.relative_eq] using cost.symm.trans constant)
  have merged := option_score read rs a known
  have pieces : (rs.map (fun r => evalInteger r.2 a)).sum = evalInteger xs a := by
    simp only [rs,FiveBoundary.recordsWith,List.map_map,Function.comp_def,FiveBoundary.pieces,PortPartition.eval_pieces]
  have exactValue : FiveBoundary.read m (FiveBoundary.relative p a) +
      evalInteger (FiveBoundary.retained rs) a = evalInteger xs a := by
    change FiveBoundary.read (FiveBoundary.sumProfiles (FiveBoundary.profiles rs)) (FiveBoundary.relative p a) +
      evalInteger (FiveBoundary.retained rs) a = evalInteger xs a
    rw [FiveBoundary.sum_read]
    simpa only [FiveBoundary.profiles,FiveBoundary.retained,pieces] using merged
  have parity (s t : FiveBoundary.State) : FiveBoundary.read m s % 2 = FiveBoundary.read m t % 2 := by
    change FiveBoundary.read (FiveBoundary.sumProfiles (FiveBoundary.profiles rs)) s % 2 =
      FiveBoundary.read (FiveBoundary.sumProfiles (FiveBoundary.profiles rs)) t % 2
    rw [FiveBoundary.sum_read,FiveBoundary.sum_read]
    apply sum_same_parity
    intro m' seen
    obtain ⟨r,hr,read⟩ := List.mem_filterMap.mp seen
    obtain ⟨ys,_,rfl⟩ := List.mem_map.mp hr
    exact FiveBoundary.profile_parity ordered (valid ys m' read) s t
  have value := FiveBoundary.emit_exact p m degree parity a
  have reads : (FiveBoundary.emit p m).1 + evalInteger raw.2 a =
      FiveBoundary.scale m * evalInteger xs a := by
    change (FiveBoundary.emit p m).1 + evalInteger ((FiveBoundary.emit p m).2 ++
      TripleBoundary.scaleRows (FiveBoundary.scale m) (FiveBoundary.retained rs)) a = _
    rw [TripleBoundary.eval_append,TripleBoundary.eval_scale,← add_assoc,value,← mul_add,exactValue]
  change evalInteger raw.2 a - (FiveBoundary.scale m * e.1 - (FiveBoundary.emit p m).1) =
    FiveBoundary.scale m * (evalInteger xs a - e.1)
  linear_combination reads

theorem PortObstruction.five_next_refuses {e : Energy} (shape : PortObstruction e.2) (clauses : Nat) : FiveBoundary.Select.next clauses e = none := by
  apply List.findSome?_eq_none_iff.mpr
  intro p seen
  have order := FiveBoundary.candidate_ordered seen
  obtain ⟨offer,align,valid,degree⟩ := FiveBoundary.Select.selected_layout (128*clauses) clauses p e.2
  rw [← align] at degree
  have nonzero := (FiveBoundary.scale_positive (FiveBoundary.pooled
    (FiveBoundary.recordsWith p e.2 offer))).ne'
  have bound := rows_of_scaled_score shape.canonical nonzero (shape.five_offered_score order valid degree)
  rw [align] at bound
  have short : ¬ (Budget.normalize (FiveBoundary.Select.selectedRaw (128*clauses) clauses e p)).2.length <
      e.2.length := not_lt.mpr bound
  simp [FiveBoundary.Select.rewriteAt,short]

theorem triple_raw_score (e : Energy) (clauses : Nat) {p : TripleBoundary.Ports} (ordered : TripleBoundary.Ordered p)
    (a : Nat → Bool) :
    let raw := TripleBoundary.rawRewrite clauses p (pad e)
    let m := TripleBoundary.pooledProfile clauses p (pad e).2
    evalInteger raw.2 a - raw.1 = TripleBoundary.scale m * (evalInteger (pad e).2 a - (pad e).1) :=
  (pad_port_obstruction e).triple_raw_score clauses ordered a

theorem triple_next_refuses (e : Energy) (clauses : Nat) : TripleBoundary.next clauses (pad e) = none :=
  (pad_port_obstruction e).triple_next_refuses clauses

theorem four_offered_score (e : Energy) {clauses : Nat} {p : FourBoundary.Ports} (ordered : FourBoundary.Ordered p)
    {offer : List Coupling → Option FourBoundary.Profile}
    (valid : ∀ ys m, offer ys = some m → FourBoundary.profile clauses p ys = some m)
    (degree : FourBoundary.quartic (FourBoundary.sumProfiles
      (FourBoundary.menus (FourBoundary.recordsWith p (pad e).2 offer))) = 0) (a : Nat → Bool) :
    let rs := FourBoundary.recordsWith p (pad e).2 offer
    let m := FourBoundary.sumProfiles (FourBoundary.menus rs)
    let raw := FourBoundary.assemble p (pad e).1 rs
    evalInteger raw.2 a - raw.1 = FourBoundary.scale m * (evalInteger (pad e).2 a - (pad e).1) :=
  (pad_port_obstruction e).four_offered_score ordered valid degree a

theorem four_next_refuses (e : Energy) (clauses : Nat) : FourBoundary.Select.next clauses (pad e) = none :=
  (pad_port_obstruction e).four_next_refuses clauses

theorem five_offered_score (e : Energy) {clauses : Nat} {p : FiveBoundary.Names} (ordered : FiveBoundary.Ordered p)
    {offer : List Coupling → Option FiveBoundary.Profile}
    (valid : ∀ ys m, offer ys = some m → FiveBoundary.profile clauses p ys = some m)
    (degree : FiveBoundary.vanishes (FiveBoundary.pooled (FiveBoundary.recordsWith p (pad e).2 offer)) = true)
    (a : Nat → Bool) :
    let rs := FiveBoundary.recordsWith p (pad e).2 offer
    let m := FiveBoundary.pooled rs
    let raw := FiveBoundary.assemble p (pad e).1 rs
    evalInteger raw.2 a - raw.1 = FiveBoundary.scale m * (evalInteger (pad e).2 a - (pad e).1) :=
  (pad_port_obstruction e).five_offered_score ordered valid degree a

theorem five_next_refuses (e : Energy) (clauses : Nat) : FiveBoundary.Select.next clauses (pad e) = none :=
  (pad_port_obstruction e).five_next_refuses clauses

#print axioms PortObstruction.triple_next_refuses
#print axioms PortObstruction.four_next_refuses
#print axioms PortObstruction.five_next_refuses
#print axioms five_offered_score
#print axioms five_next_refuses
#print axioms triple_raw_score
#print axioms triple_next_refuses
#print axioms four_offered_score
#print axioms four_next_refuses

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.DensePairs
