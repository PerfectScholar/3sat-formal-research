import ResidualUnitBankAdaptiveSharedGateMajorityPocketRepairConflictNative

/-! Encode the width condition of a simultaneous thaw by requiring at
least one candidate name in each long row to stay at its frozen value. -/
namespace CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.RelaxationClosure.MajorityPocket.Repair.Conflict.WidthGuard

open Cslib.Logic.PL Cslib.Complexity
open TwoTerminal (Names)

set_option maxHeartbeats 750000

abbrev Query := Plan × Names

def openAll (s : Plan) (allowed : Names) : Plan := (s.1,s.2.1,s.2.2 ++ allowed)

def changed (votes allowed : Names) (a : Nat → Bool) : Names :=
  allowed.filter fun v => a v != votes.contains v

def realize (s : Plan) (allowed : Names) (a : Nat → Bool) : Plan :=
  (s.1,s.2.1,s.2.2 ++ changed s.2.1 allowed a)

def frame (p : Query) : CNF Nat := trim (openAll p.1 p.2)

def stay (s : Plan) (r : Clause Nat) : Clause Nat :=
  ((r.filter fun l => !s.2.2.contains l.1).map fun l => (l.1,s.2.1.contains l.1)).dedup

def guards (p : Query) : CNF Nat :=
  ((frame p).filter fun r => decide (2 < r.length)).map (stay p.1)

def joint (p : Query) : CNF Nat := CrossDenials.smallRows (frame p) ++ guards p

private theorem editable_realize (p : Query) (a : Nat → Bool) (v : Nat) :
    v ∈ (realize p.1 p.2 a).2.2 ↔ v ∈ p.1.2.2 ∨ v ∈ p.2 ∧ a v ≠ p.1.2.1.contains v := by
  simp [realize,changed,List.mem_filter,List.mem_append,bne_iff_ne]

private theorem realize_subset (p : Query) (a : Nat → Bool) :
    (realize p.1 p.2 a).2.2 ⊆ (openAll p.1 p.2).2.2 := by
  intro v hv
  rcases (editable_realize p a v).mp hv with old | new
  · exact List.mem_append_left _ old
  · exact List.mem_append_right _ new.1

private theorem project_subset {s t : Names} (sub : s ⊆ t) (r : Clause Nat) :
    project s r = (project t r).filter (fun l => s.contains l.1) := by
  rw [project,project,List.filter_filter]
  apply List.filter_congr
  intro l _
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true,List.contains_iff_mem]
  exact ⟨fun h => ⟨h,sub h⟩,And.left⟩

private theorem keep_mono {s t votes : Names} {r : Clause Nat} (sub : s ⊆ t)
    (before : !(r.any (fixedTrue votes s)) = true) : !(r.any (fixedTrue votes t)) = true := by
  cases bad : r.any (fixedTrue votes t) with
  | false => rfl
  | true =>
    obtain ⟨l,hl,found⟩ := List.any_eq_true.mp bad
    obtain ⟨off,sign⟩ := Bool.and_eq_true_iff.mp found
    have apart : l.1 ∉ t := by simpa using off
    have away : l.1 ∉ s := fun h => apart (sub h)
    have early : r.any (fixedTrue votes s) = true :=
      List.any_eq_true.mpr ⟨l,hl,Bool.and_eq_true_iff.mpr ⟨by simp [away],sign⟩⟩
    simp [early] at before

private theorem in_stay {s : Plan} {r : Clause Nat} {l : Literal Nat} :
    l ∈ stay s r ↔ ∃ q ∈ r,q.1 ∉ s.2.2 ∧ l = (q.1,s.2.1.contains q.1) := by
  simp only [stay,List.mem_dedup,List.mem_map,List.mem_filter]
  constructor
  · rintro ⟨q,⟨hq,off⟩,rfl⟩
    exact ⟨q,hq,by simpa using off,rfl⟩
  · rintro ⟨q,hq,off,rfl⟩
    exact ⟨q,⟨hq,by simpa using off⟩,rfl⟩

private theorem kept_to_frame {p : Query} {a : Nat → Bool} {r : Clause Nat}
    (listed : r ∈ p.1.1) (kept : !(r.any (fixedTrue p.1.2.1 (realize p.1 p.2 a).2.2)) = true) :
    project (openAll p.1 p.2).2.2 r ∈ frame p :=
  List.mem_map_of_mem (List.mem_filter.mpr ⟨listed,keep_mono (realize_subset p a) kept⟩)

theorem guards_cover_width {p : Query} {a : Nat → Bool}
    (width : ∀ c ∈ frame p,c.length ≤ 3) (legal : (guards p).eval a = true) :
    ∀ c ∈ trim (realize p.1 p.2 a),c.length ≤ 2 := by
  intro c used
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp used
  obtain ⟨listed,kept⟩ := List.mem_filter.mp hr
  let larger := project (openAll p.1 p.2).2.2 r
  have inFrame : larger ∈ frame p := kept_to_frame listed kept
  have eq : project (realize p.1 p.2 a).2.2 r = larger.filter (fun l => (realize p.1 p.2 a).2.2.contains l.1) :=
    project_subset (realize_subset p a) r
  rw [eq]
  by_cases small : larger.length ≤ 2
  · exact (List.length_filter_le ..).trans small
  · have required : stay p.1 larger ∈ guards p := List.mem_map_of_mem
      (List.mem_filter.mpr ⟨inFrame,decide_eq_true (by omega)⟩)
    obtain ⟨l,hl,yes⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp legal _ required)
    obtain ⟨q,hq,off,rfl⟩ := in_stay.mp hl
    have missing : q.1 ∉ (realize p.1 p.2 a).2.2 := by
      intro active
      rcases (editable_realize p a _).mp active with old | moved
      · exact off old
      · exact moved.2 yes
    have drop : (larger.filter (fun l => (realize p.1 p.2 a).2.2.contains l.1)).length < larger.length :=
      List.length_filter_lt_length_iff_exists.mpr
      ⟨q,hq,by simp [missing]⟩
    have cap := width larger inFrame
    omega

theorem width_forces_guards {p : Query} {a : Nat → Bool}
    (fits : ∀ c ∈ trim (realize p.1 p.2 a),c.length ≤ 2) : (guards p).eval a = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro c hc
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hc
  obtain ⟨listed,large⟩ := List.mem_filter.mp hr
  by_contra no
  have every (l : Literal Nat) (used : l ∈ r) : l.1 ∈ (realize p.1 p.2 a).2.2 := by
    apply (editable_realize p a _).mpr
    by_cases old : l.1 ∈ p.1.2.2
    · exact .inl old
    · have guardLit : (l.1,p.1.2.1.contains l.1) ∈ stay p.1 r := in_stay.mpr ⟨l,used,old,rfl⟩
      have differ : a l.1 ≠ p.1.2.1.contains l.1 := by
        intro same
        exact no ((Clause.eval_eq_true_iff ..).mpr ⟨_,guardLit,same⟩)
      obtain ⟨src,_,rEq⟩ := List.mem_map.mp listed
      have fromProjection : l ∈ project (openAll p.1 p.2).2.2 src := rEq.symm ▸ used
      have inFull : l.1 ∈ (openAll p.1 p.2).2.2 :=
        List.contains_iff_mem.mp (List.mem_filter.mp fromProjection).2
      exact .inr ⟨(List.mem_append.mp inFull).resolve_left old,differ⟩
  obtain ⟨src,hs,rfl⟩ := List.mem_map.mp listed
  obtain ⟨inBody,kept⟩ := List.mem_filter.mp hs
  let full := project (openAll p.1 p.2).2.2 src
  have same : project (realize p.1 p.2 a).2.2 src = full := by
    rw [project_subset (realize_subset p a)]
    exact List.filter_eq_self.mpr (fun l hl => List.contains_iff_mem.mpr (every l hl))
  have noNew : !(src.any (fixedTrue p.1.2.1 (realize p.1 p.2 a).2.2)) = true := by
    cases bad : src.any (fixedTrue p.1.2.1 (realize p.1 p.2 a).2.2) with
    | false => rfl
    | true =>
      exfalso
      obtain ⟨l,hl,correct⟩ := List.any_eq_true.mp bad
      obtain ⟨outside,sign⟩ := Bool.and_eq_true_iff.mp correct
      by_cases inAll : l.1 ∈ (openAll p.1 p.2).2.2
      · have yes := every l (List.mem_filter.mpr ⟨hl,List.contains_iff_mem.mpr inAll⟩)
        have notThere : l.1 ∉ (realize p.1 p.2 a).2.2 := by simpa using outside
        exact notThere yes
      · have original : src.any (fixedTrue p.1.2.1 (openAll p.1 p.2).2.2) = true :=
          List.any_eq_true.mpr ⟨l,hl,Bool.and_eq_true_iff.mpr ⟨by simp [inAll],sign⟩⟩
        change (!(src.any (fixedTrue p.1.2.1 (openAll p.1 p.2).2.2))) = true at kept
        rw [original] at kept
        contradiction
  have keptRow : full ∈ trim (realize p.1 p.2 a) :=
    List.mem_map.mpr ⟨src,List.mem_filter.mpr ⟨inBody,noNew⟩,same⟩
  exact (not_lt_of_ge (fits _ keptRow)) (of_decide_eq_true large)

theorem joint_exact {p : Query} (width : ∀ c ∈ frame p,c.length ≤ 3) (a : Nat → Bool) :
    (joint p).eval a = true ↔ (CrossDenials.smallRows (frame p)).eval a = true ∧
      ∀ c ∈ trim (realize p.1 p.2 a),c.length ≤ 2 := by
  rw [joint,CNF.eval_append,Bool.and_eq_true]
  exact and_congr Iff.rfl ⟨guards_cover_width width,width_forces_guards⟩

theorem realized_eval (p : Query) (a : Nat → Bool) :
    (trim (realize p.1 p.2 a)).eval a = true ↔ (frame p).eval a = true := by
  rw [trim_exact,frame,trim_exact]
  change p.1.1.eval (compose p.1.2.1 (realize p.1 p.2 a).2.2 a) = true ↔
    p.1.1.eval (compose p.1.2.1 (openAll p.1 p.2).2.2 a) = true
  have agreement : compose p.1.2.1 (realize p.1 p.2 a).2.2 a =
      compose p.1.2.1 (openAll p.1 p.2).2.2 a := by
    funext v
    by_cases live : v ∈ (realize p.1 p.2 a).2.2
    · have both := realize_subset p a live
      simp [compose,live,both]
    · by_cases allowed : v ∈ (openAll p.1 p.2).2.2
      · have same : a v = p.1.2.1.contains v := by
          rcases List.mem_append.mp allowed with old | new
          · exact (live ((editable_realize ..).mpr (.inl old))).elim
          · by_contra diff
            exact live ((editable_realize ..).mpr (.inr ⟨new,diff⟩))
        simp [compose,live,allowed,same]
      · simp [compose,live,allowed]
  rw [agreement]

def model (p : Query) : Names := BinaryFrameMonomials.center (joint p)

def pick (p : Query) : Option Plan :=
  if NAE.SharedSelectors.widthCheck (frame p) && BinaryCells.binary (joint p) then
    let a := (model p).contains
    if (joint p).eval a && (frame p).eval a then some (realize p.1 p.2 a) else none
  else none

theorem pick_result {p : Query} {s : Plan} (hit : pick p = some s) :
    s = realize p.1 p.2 (model p).contains ∧ feasible s = true := by
  unfold pick at hit
  split at hit
  · rename_i ready
    change (if (joint p).eval (model p).contains && (frame p).eval (model p).contains then
      some (realize p.1 p.2 (model p).contains) else none) = some s at hit
    split at hit
    · rename_i tested
      obtain rfl := Option.some.inj hit.symm
      obtain ⟨wide,_⟩ := Bool.and_eq_true_iff.mp ready
      obtain ⟨guarded,works⟩ := Bool.and_eq_true_iff.mp tested
      have small := ((joint_exact ((ScopeProjection.width_iff _).mp wide) (model p).contains).mp guarded).2
      exact ⟨rfl,(feasible_exact _).mpr ⟨small,_,(realized_eval ..).mpr works⟩⟩
    · contradiction
  · contradiction

theorem pick_complete_of_entailment (p : Query)
    (wide : ∀ c ∈ frame p,c.length ≤ 3) (bin : ∀ c ∈ joint p,c.length ≤ 2)
    (entails : ∀ a : Nat → Bool,(joint p).eval a = true → (frame p).eval a = true)
    (possible : (joint p).Satisfiable) : ∃ s,pick p = some s := by
  have good : (joint p).eval (model p).contains = true := by
    unfold model
    rw [BinaryFrameMonomials.center_reads]
    exact TwoSAT.eval_assignment_of_satisfiable bin possible
  have both : ((joint p).eval (model p).contains && (frame p).eval (model p).contains) = true :=
    Bool.and_eq_true_iff.mpr ⟨good,entails _ good⟩
  have ready := Bool.and_eq_true_iff.mpr ⟨(ScopeProjection.width_iff _).mpr wide,(BinaryCells.binary_iff _).mpr bin⟩
  exact ⟨realize p.1 p.2 (model p).contains,by simp only [pick,ready,ite_true,both]⟩

end CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.RelaxationClosure.MajorityPocket.Repair.Conflict.WidthGuard
