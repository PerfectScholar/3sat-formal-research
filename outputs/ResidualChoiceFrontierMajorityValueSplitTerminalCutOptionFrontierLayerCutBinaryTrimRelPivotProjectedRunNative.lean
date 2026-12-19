import ResidualChoiceFrontierMajorityValueSplitTerminalCutOptionFrontierLayerCutBinaryTrimRelPivotProjectedRun
import ResidualChoiceFrontierMajorityValueSplitTerminalCutOptionFrontierLayerCutBinaryTrimRelPivotProjectedNative
import ResidualJointPhaseHull

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.BinaryTrim.RelPivot.Projected

open SignedSharing (encForm encTriple)
open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 2100000

private abbrev N := encNat
private abbrev B := encBool
private abbrev E := encPair N N
private abbrev Q := encPair encForm E
private abbrev C := encCNF
private abbrev L := encPair N B
private abbrev R := encList L
private abbrev V := encList N
private abbrev S := encPair C encForm
private abbrev H := encPair S V

attribute [local irreducible] advance check seed normalize RelPivot.solve

theorem keys_poly : ComputableInPolyTime keys S V :=
  (AutarkyProfile.dedup_poly N).comp (listAppend'
    ((CNF.computableInPolyTime_distinctVars N).comp (fst C encForm))
    (Pivot.names_poly.comp (snd C encForm)))

theorem start_poly : ComputableInPolyTime start S H := id'.prod keys_poly

theorem applyKey_poly :
    ComputableInPolyTime (fun p : Stage × Nat => applyKey p.1 p.2) (encPair H N) H := by
  let x := fst H N
  let v := snd H N
  let pair := encPair H N
  have above := filterWithInput (test := fun (p : Stage × Nat) w => w != p.2)
    x.snd' (ComputableInPolyTime.bne (snd pair N) (fst pair N).snd')
  exact (advance_poly.comp (x.fst'.prod v)).prod above

theorem pick_poly : ComputableInPolyTime pick H (encOption N) :=
  findWithInput (test := fun (p : Stage) v => check p.1 v) (snd S V)
    (check_poly.comp ((fst H N).fst'.prod (snd H N)))

theorem tick_poly : ComputableInPolyTime tick H H := by
  have run := optionElimWithInput (body := fun (p : Stage) v => applyKey p v) pick_poly id' applyKey_poly
  exact run.of_enc_eq (fun p => by cases h : pick p <;> simp [tick,h])

private theorem key_sublist (s : State) (n : Nat) : ((tick^[n]) (start s)).2.Sublist (keys s) := by
  induction n with
  | zero => exact List.Sublist.refl _
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    cases h : pick ((tick^[n]) (start s)) with
    | none => simpa [tick,h] using ih
    | some p => exact (by
      rw [tick,h,Option.elim_some,applyKey]
      exact List.filter_sublist.trans ih)

private theorem board_shape (s : State) (n : Nat) :
    ((tick^[n]) (start s)).1.1 = s.1 ∨ ((tick^[n]) (start s)).1.1.Nodup := by
  induction n with
  | zero => exact .inl rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    cases h : pick ((tick^[n]) (start s)) with
    | none => simpa [tick,h] using ih
    | some p =>
      rw [tick,h,Option.elim_some,applyKey,advance,project]
      exact .inr (List.nodup_dedup _)

private theorem row_pool {alphabet : List (Literal Nat)} {r : Cslib.Logic.PL.Clause Nat}
    (narrow : r.length ≤ 2) (names : r ⊆ alphabet) :
    r ∈ JointPhaseHull.unaryRows alphabet ++ JointPhaseHull.pairedRows alphabet := by
  rcases r with _ | ⟨x,_ | ⟨y,_ | ⟨z,tail⟩⟩⟩
  · simp [JointPhaseHull.unaryRows]
  · exact List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_map_of_mem (f := fun x => [x])
      (names List.mem_cons_self)))
  · have hx := names List.mem_cons_self
    have hy := names (List.mem_cons_of_mem _ List.mem_cons_self)
    exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨x,hx,List.mem_map_of_mem hy⟩)
  · simp at narrow

private def storage (n : Nat) : Nat :=
  4*((n+(1+n+n^2))*(8*n+5)) + 3*n+3

private theorem storage_bound {s : State} (narrow : Width s) (round : Nat) :
    (H ((tick^[round]) (start s))).length ≤ storage (H (start s)).length := by
  let n := (H (start s)).length
  let out := (tick^[round]) (start s)
  have baseBound : (C s.1).length ≤ n := by
    change (C s.1).length ≤ (H (start s)).length
    simp only [H,S,start,length_encPair]
    omega
  have rawBound : (encForm s.2).length ≤ n := by
    change (encForm s.2).length ≤ (H (start s)).length
    simp only [H,S,start,length_encPair]
    omega
  have keyBound : (V (keys s)).length ≤ n := by
    change (V (keys s)).length ≤ (H (start s)).length
    simp only [H,start,length_encPair]
    omega
  obtain ⟨removed,trace,_⟩ := progress_iterate narrow round
  have vocab := history_labels trace
  have rank := history_width narrow trace
  have count : out.1.1.length ≤ n + (1+n+n^2) := by
    rcases board_shape s round with same | unique
    · change out.1.1 = s.1 at same
      rw [same]
      exact ((length_le_length_encList R s.1).trans baseBound).trans (by omega)
    · have contained : out.1.1 ⊆ JointPhaseHull.unaryRows s.1.flatten ++ JointPhaseHull.pairedRows s.1.flatten :=
        fun r hr => row_pool (rank r hr) (fun l hl => vocab (List.mem_flatten.mpr ⟨r,hr,hl⟩))
      have enough := unique.length_le_of_subset contained
      rw [JointPhaseHull.candidates_length] at enough
      have flat : s.1.flatten.length ≤ n := by
        have slots : s.1.flatten.length ≤ (C s.1).length := by
          simpa [List.length_flatten] using GuardSupport.Folding.slots_le_bytes s.1
        exact slots.trans baseBound
      exact enough.trans ((Nat.add_le_add (Nat.add_le_add_left flat 1) (Nat.pow_le_pow_left flat 2)).trans
        (Nat.le_add_left _ _))
  have clauseBits (r : Cslib.Logic.PL.Clause Nat) (used : r ∈ out.1.1) : (R r).length ≤ 4*n+2 := by
    have literalBits (l : Literal Nat) (appears : l ∈ r) : (L l).length ≤ n := by
      obtain ⟨old,listed,part⟩ := List.mem_flatten.mp (vocab (List.mem_flatten.mpr ⟨r,used,appears⟩))
      exact ((length_le_encList_of_mem L part).trans (length_le_encList_of_mem R listed)).trans baseBound
    have bound : (R r).length ≤ 2*(2*n+1) :=
      (length_encList_le L r literalBits).trans (Nat.mul_le_mul_right (2*n+1) (rank r used))
    omega
  have frameCap := (length_encList_le R out.1.1 clauseBits).trans (Nat.mul_le_mul_right (2*(4*n+2)+1) count)
  rw [show 2*(4*n+2)+1 = 8*n+5 by omega] at frameCap
  have rawCap := (length_encList_sublist encTriple (history_rows trace)).trans rawBound
  have keysCap := (length_encList_sublist N (key_sublist s round)).trans keyBound
  change (C out.1.1).length ≤ (n+(1+n+n^2))*(8*n+5) at frameCap
  change (encForm out.1.2).length ≤ n at rawCap
  change (V out.2).length ≤ n at keysCap
  change (H out).length ≤ storage n
  simp only [H,S,length_encPair,storage]
  omega

theorem normalize_poly : ComputableInPolyTime normalize Q H := by
  let first := start_poly.comp initial_poly
  let num := (length_list N).comp (first.snd')
  have n := first.polyBounded_length
  have size := ((PolyBounded.const 4).mul
      ((n.add (((PolyBounded.const 1).add n).add (n.mul n))).mul
        (((PolyBounded.const 8).mul n).add (.const 5)))).add
        (((PolyBounded.const 3).mul n).add (.const 3))
  have bound : PolyBounded (fun q : Query => (Q q).length)
      (fun q => storage (H (start (initial q))).length) := by
    simpa only [storage,pow_two,Nat.add_assoc,Function.comp_apply] using size
  have run := iterate num first tick_poly bound (fun q k _ => storage_bound (initial_width q) k)
  exact run.of_enc_eq (fun q => by unfold normalize core; rfl)

theorem solve_poly (cap : Nat) : ComputableInPolyTime (solve cap) Q (encOption B) := by
  have extract := normalize_poly.fst'
  have empty := (listIsEmpty' encTriple).comp extract.snd'
  have run := (optionSome B).comp (TwoSAT.computableInPolyTime_solve.comp extract.fst')
  exact empty.ite run (RelPivot.solve_poly cap)

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.BinaryTrim.RelPivot.Projected
