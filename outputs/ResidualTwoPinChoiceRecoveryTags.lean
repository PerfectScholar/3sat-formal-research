import ResidualTwoPinChoiceRecovery

namespace CanonicalResidual.ConditionalPartitionParity.Transversal.Range.TwoPin.Recovery

open Cslib.Logic.PL Cslib.Complexity

set_option maxRecDepth 8500
set_option maxHeartbeats 2450000

private theorem disjoint_slots {c : Axis} {k t i j : Nat}
    (ak : 2 ≤ k ∧ k ≤ 4) (at' : 2 ≤ t ∧ t ≤ 4)
    (same : slotName 0 k i = slotName c t j) :
    c = 0 ∧ k = t ∧ i = j := by
  have limit := c.isLt
  change 3 * (3 * i + k) + 0 = 3 * (3 * j + t) + c.val at same
  have axis : c.val = 0 := by omega
  exact ⟨Fin.ext axis,by omega,by omega⟩

private theorem mark_in_emit {c : Axis} {s r : Clause Nat} {j i k : Nat}
    (kind : k = 3 ∨ k = 4) (used : r ∈ emit c (s,j)) (found : negativeMark k i ∈ r) :
    c = 0 ∧ i = j ∧ r = (emit 0 (s,j)).getD (k-2) [] := by
  have band : 2 ≤ k ∧ k ≤ 4 := by omega
  have lowAxis := c.isLt
  simp only [emit,List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with rfl | rfl | rfl
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at found
    rcases found with left | right | head
    · have eq := congrArg Prod.fst left
      change 3 * (3 * i + k) + 0 = c.val at eq
      omega
    · have eq := congrArg Prod.fst right
      change 3 * (3 * i + k) + 0 = 3 + c.val at eq
      omega
    · exact (Bool.false_ne_true (congrArg Prod.snd head)).elim
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at found
    rcases found with head | lit | tail
    · obtain ⟨rfl,rfl,rfl⟩ := disjoint_slots band (by decide : 2 ≤ 3 ∧ 3 ≤ 4) (congrArg Prod.fst head)
      exact ⟨rfl,rfl,rfl⟩
    · have side := (disjoint_slots band (by decide : 2 ≤ 2 ∧ 2 ≤ 4) (congrArg Prod.fst lit)).2.1
      omega
    · exact (Bool.false_ne_true (congrArg Prod.snd tail)).elim
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at found
    rcases found with tail | lit | lit
    · obtain ⟨rfl,rfl,rfl⟩ := disjoint_slots band (by decide : 2 ≤ 4 ∧ 4 ≤ 4) (congrArg Prod.fst tail)
      exact ⟨rfl,rfl,rfl⟩
    · have side := (disjoint_slots band (by decide : 2 ≤ 2 ∧ 2 ≤ 4) (congrArg Prod.fst lit)).2.1
      omega
    · have side := (disjoint_slots band (by decide : 2 ≤ 2 ∧ 2 ≤ 4) (congrArg Prod.fst lit)).2.1
      omega

private theorem control_names_small :
    ∀ r ∈ switches.relabel visit, ∀ l ∈ r, l.1 < 6 := by
  decide +kernel

private theorem mark_in_copy {c : Axis} {f : CNF Nat} {r : Clause Nat} {i k : Nat}
    (kind : k = 3 ∨ k = 4) (used : r ∈ numberedCopy c f) (found : negativeMark k i ∈ r) :
    c = 0 ∧ ∃ s : Clause Nat, f[i]? = some s ∧ r = (emit 0 (s,i)).getD (k-2) [] := by
  obtain ⟨⟨s,j⟩,src,emitted⟩ := List.mem_flatMap.mp used
  obtain ⟨hc,rfl,same⟩ := mark_in_emit kind emitted found
  exact ⟨hc,s,List.mem_zipIdx_iff_getElem?.mp src,same⟩

private theorem mark_in_assembly {f : CNF Nat} {r : Clause Nat} {i k : Nat}
    (kind : k = 3 ∨ k = 4) (used : r ∈ assemble f) (found : negativeMark k i ∈ r) :
    ∃ s : Clause Nat, f[i]? = some s ∧ r = (emit 0 (s,i)).getD (k-2) [] := by
  simp only [assemble,List.append_assoc,List.mem_append] at used
  rcases used with h | h | h | h
  · have bound := control_names_small r h _ found
    change 3 * (3 * i + k) + 0 < 6 at bound
    omega
  · exact (mark_in_copy kind h found).2
  · exact ((by decide : (1 : Axis) ≠ 0) (mark_in_copy kind h found).1).elim
  · exact ((by decide : (2 : Axis) ≠ 0) (mark_in_copy kind h found).1).elim

private theorem in_numbered {f : CNF Nat} {r : Clause Nat} {i k : Nat}
    (kind : k = 3 ∨ k = 4) (atI : f[i]? = some r) :
    let s := (emit 0 (r,i)).getD (k-2) []
    s ∈ numberedCopy 0 f ∧ negativeMark k i ∈ s := by
  have src : (r,i) ∈ f.zipIdx := List.mem_zipIdx_iff_getElem?.mpr atI
  constructor
  · apply List.mem_flatMap.mpr
    refine ⟨_,src,?_⟩
    rcases kind with rfl | rfl <;> simp [emit]
  · rcases kind with rfl | rfl <;> simp [emit,negativeMark]

private theorem numbered_in_assembly {f : CNF Nat} {r : Clause Nat}
    (used : r ∈ numberedCopy 0 f) : r ∈ assemble f := by
  simp only [assemble,List.append_assoc,List.mem_append]
  exact .inr (.inl used)

private theorem findMark_recovers {f g : CNF Nat}
    (same : ∀ (i k : Nat), k = 3 ∨ k = 4 → ∀ r : Clause Nat,
      negativeMark k i ∈ r → (r ∈ g ↔ r ∈ assemble f))
    (i k : Nat) (kind : k = 3 ∨ k = 4) :
    findMark (g,i) k = f[i]?.map (fun r => (emit 0 (r,i)).getD (k-2) []) := by
  cases h : findMark (g,i) k with
  | none =>
      cases atI : f[i]? with
      | none => rfl
      | some r =>
          obtain ⟨used,present⟩ := in_numbered kind atI
          exact ((List.find?_eq_none.mp h) _ ((same i k kind _ present).mpr (numbered_in_assembly used))
            (List.contains_iff_mem.mpr present)).elim
  | some r =>
      have inG := List.mem_of_find?_eq_some h
      have accepted : r.contains (negativeMark k i) = true :=
        List.find?_some (p := fun r : Clause Nat => r.contains (negativeMark k i)) h
      have hit := List.contains_iff_mem.mp accepted
      obtain ⟨s,atI,eq⟩ := mark_in_assembly kind ((same i k kind r hit).mp inG) hit
      rw [atI,eq]
      rfl

private theorem origin_wire (l : Literal Nat) : origin0 (litName 0 l) = true := by
  change (((3 * (3 * l.1 + 2) + 0) % 9) == 6) = true
  exact beq_iff_eq.mpr (by omega)

private theorem origin_other (i k : Nat) (kind : k = 3 ∨ k = 4) (s : Bool) :
    origin0 (slotName 0 k i,s) = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  have test : (3 * (3 * i + k) + 0) % 9 = 6 := beq_iff_eq.mp h
  omega

private theorem read_wire (l : Literal Nat) : readOrigin (litName 0 l) = l := by
  apply Prod.ext
  · change (3 * (3 * l.1 + 2) + 0) / 9 = l.1
    omega
  · rfl

private theorem read_emit {s : Clause Nat} (shape : s.IsExactThreeDistinct) (i : Nat) :
    readBlock ((emit 0 (s,i)).getD 1 [],(emit 0 (s,i)).getD 2 []) = s := by
  obtain ⟨a,b,c,rfl,_,_,_⟩ := Clause.isExactThreeDistinct_iff.mp shape
  change (([(slotName 0 3 i,false),litName 0 a,(slotName 0 4 i,true),
    (slotName 0 4 i,false),litName 0 b,litName 0 c].filter origin0).map readOrigin) = [a,b,c]
  simp only [List.filter_cons,List.filter_nil,List.map_cons,List.map_nil,origin_other i 3 (.inl rfl),
    origin_other i 4 (.inr rfl),origin_wire,Bool.false_eq_true,ite_false,ite_true,read_wire]

private theorem read_at_exact {f g : CNF Nat}
    (same : ∀ (i k : Nat), k = 3 ∨ k = 4 → ∀ r : Clause Nat,
      negativeMark k i ∈ r → (r ∈ g ↔ r ∈ assemble f))
    (shape : f.IsExactThreeDistinct) (i : Nat) :
    readAt (g,i) = (f[i]?).toList := by
  unfold readAt
  rw [findMark_recovers same i 3 (.inl rfl),findMark_recovers same i 4 (.inr rfl)]
  cases atI : f[i]? with
  | none => rfl
  | some s =>
      change [readBlock ((emit 0 (s,i)).getD 1 [],(emit 0 (s,i)).getD 2 [])] = [s]
      exact congrArg (fun r => [r]) (read_emit (shape s (List.mem_of_getElem? atI)) i)

private theorem gather_indices {α : Type*} (xs : List α) {n : Nat} (covers : xs.length ≤ n) :
    ((List.range n).flatMap fun i => (xs[i]?).toList) = xs := by
  induction n generalizing xs with
  | zero =>
      have no : xs = [] := List.length_eq_zero_iff.mp (by omega)
      subst xs
      rfl
  | succ n ih =>
      cases xs with
      | nil => simp
      | cons x xs =>
          rw [List.range_succ_eq_map,List.flatMap_cons,List.flatMap_map]
          change x :: ((List.range n).flatMap fun i => (xs[i]?).toList) = x :: xs
          exact congrArg (List.cons x) (ih xs (by simpa using covers))

theorem recover_exact {f g : CNF Nat} (shape : f.IsExactThreeDistinct)
    (same : ∀ r : Clause Nat, r ∈ g ↔ r ∈ assemble f) (covers : f.length ≤ g.length) :
    recover g = f := by
  unfold recover
  rw [List.flatMap_congr (fun i _ => read_at_exact (fun _ _ _ r _ => same r) shape i)]
  exact gather_indices f covers

theorem recover_numberedCopy {f g : CNF Nat} (shape : f.IsExactThreeDistinct)
    (same : ∀ r : Clause Nat, r ∈ g ↔ r ∈ numberedCopy 0 f) (covers : f.length ≤ g.length) :
    recover g = f := by
  have marks (i k : Nat) (kind : k = 3 ∨ k = 4) (r : Clause Nat) (present : negativeMark k i ∈ r) :
      r ∈ g ↔ r ∈ assemble f := by
    rw [same]
    refine ⟨numbered_in_assembly,fun used => ?_⟩
    obtain ⟨s,atI,eq⟩ := mark_in_assembly kind used present
    exact eq.symm ▸ (in_numbered kind atI).1
  unfold recover
  rw [List.flatMap_congr (fun i _ => read_at_exact marks shape i)]
  exact gather_indices f covers

theorem unwrap_recovers {f g : CNF Nat} (shape : f.IsExactThreeDistinct)
    (same : ∀ r : Clause Nat, r ∈ g ↔ r ∈ assemble f) (covers : f.length ≤ g.length) :
    unwrap g = some f := by
  have decoded := recover_exact shape same covers
  have accepted : validates (g,f) = true :=
    Bool.and_eq_true_iff.mpr ⟨(EUThreeSAT.syntaxCheck_iff f).mpr shape,sameClauses_of_same_rows same⟩
  simp only [unwrap,decoded,accepted,ite_true]

theorem numberedCopy_size (c : Axis) (f : CNF Nat) : (numberedCopy c f).length = 3 * f.length := by
  have copy (c : Axis) (rows : List (Clause Nat × Nat)) :
      (rows.flatMap (emit c)).length = 3 * rows.length := by
    induction rows with
    | nil => rfl
    | cons x xs ih => simp only [List.flatMap_cons,List.length_append,ih,emit,List.length_cons,
        List.length_nil]; omega
  simp only [numberedCopy,copy,List.length_zipIdx]

theorem assembly_size (f : CNF Nat) : (assemble f).length = 8 + 9 * f.length := by
  have start : (switches.relabel visit).length = 8 := by decide +kernel
  simp only [assemble,List.length_append,start,numberedCopy_size]
  omega

theorem unwrap_reaches_permutation {f g : CNF Nat} (shape : f.IsExactThreeDistinct)
    (perm : g.Perm (encoded f)) : unwrap g = some f := by
  rw [← assemble_eq] at perm
  apply unwrap_recovers shape (fun _ => perm.mem_iff)
  rw [perm.length_eq,assembly_size]
  omega

theorem unwrap_reaches (f : CNF Nat) (shape : f.IsExactThreeDistinct) :
    unwrap (encoded f) = some f :=
  unwrap_reaches_permutation shape (.refl _)

end CanonicalResidual.ConditionalPartitionParity.Transversal.Range.TwoPin.Recovery
