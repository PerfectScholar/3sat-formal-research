import ResidualChoiceAffinePairStrictInput

namespace CanonicalResidual.ProjectionWidth.AffinePairSaturation.BinaryReplay

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM
open AffinePhaseClosure (cofactor)
open Certificate

def pinned (f : CNF Nat) (l m : Literal Nat) : CNF Nat :=
  cofactor (cofactor f (Unate.flip l)) (Unate.flip m)

def checks (f : CNF Nat) : Clause Nat → Bool
  | [l,m] => decide (l.1 < m.1) && f.vars.contains l.1 && f.vars.contains m.1 && Probe.scan 0 (pinned f l m)
  | _ => false

private theorem checks_learned_pair {f : CNF Nat} {l m : Literal Nat}
    (yes : checks f [l,m] = true) : [l,m] ∈ AffinePairClosure.learned f := by
  have facts : ((l.1 < m.1 ∧ l.1 ∈ f.vars) ∧ m.1 ∈ f.vars) ∧ Probe.scan 0 (pinned f l m) = true := by
    simpa only [checks,Bool.and_eq_true,decide_eq_true_eq,List.contains_iff_mem] using yes
  have scope (k : Literal Nat) (h : k.1 ∈ f.vars) : Unate.flip k ∈ BinaryAffine.boundary f := by
    rcases k with ⟨v,b⟩
    exact ConsequenceClosure.signedNames_mem.mpr (CNF.mem_distinctVars.mpr h)
  have bad : AffinePhaseClosure.failed (cofactor f (Unate.flip l)) (Unate.flip m) = true :=
    (Bool.or_eq_true _ _).mpr (Or.inl facts.2)
  have order : (Unate.flip l).1 < (Unate.flip m).1 := by
    cases l
    cases m
    exact facts.1.1.1
  exact AffinePairClosure.learned_exact.mpr ⟨_,scope l facts.1.1.2,_,scope m facts.1.2,order,bad,
    by simp [AffinePairClosure.denial,BinaryAffine.flip_involutive]⟩

theorem checks_learned {f : CNF Nat} {r : Clause Nat} (yes : checks f r = true) :
    r ∈ AffinePairClosure.learned f := by
  cases r with
  | nil => simp [checks] at yes
  | cons l rest =>
    cases rest with
    | nil => simp [checks] at yes
    | cons m rest =>
      cases rest with
      | nil => exact checks_learned_pair yes
      | cons _ _ => simp [checks] at yes

theorem scan_mono {f g : CNF Nat} (included : f ⊆ g) {l m : Literal Nat}
    (yes : Probe.scan 0 (pinned f l m) = true) : Probe.scan 0 (pinned g l m) = true := by
  apply (Probe.scan_iff 0 _).mpr
  exact ((Probe.scan_iff 0 _).mp yes).mono
    (Probe.restrict_mono (Probe.restrict_mono included _ _) _ _)

theorem checks_mono {f g : CNF Nat} (included : f ⊆ g) {r : Clause Nat}
    (yes : checks f r = true) : checks g r = true := by
  have names : f.vars ⊆ g.vars := by
    intro v used
    obtain ⟨row,hr,b,hb⟩ := CNF.mem_vars.mp used
    exact CNF.mem_vars.mpr ⟨row,included hr,b,hb⟩
  rcases r with _ | ⟨l,_ | ⟨m,_ | ⟨_,_⟩⟩⟩ <;> simp only [checks] at yes ⊢
  all_goals try contradiction
  case cons.cons.nil =>
    simp only [Bool.and_eq_true,List.contains_iff_mem] at yes ⊢
    exact ⟨⟨⟨yes.1.1.1,names yes.1.1.2⟩,names yes.1.2⟩,scan_mono included yes.2⟩

theorem learned_retained (f : CNF Nat) : AffinePairClosure.learned f ⊆ appendFresh f := by
  intro r used
  by_cases listed : r ∈ f
  · exact List.mem_append_left _ listed
  · exact List.mem_append_right _ (mem_fresh.mpr ⟨used,listed⟩)

theorem checked_retained {f : CNF Nat} {r : Clause Nat} (yes : checks f r = true) :
    r ∈ appendFresh f := learned_retained f (checks_learned yes)

def rejectAfterTwo (f : CNF Nat) : Bool :=
  AffinePairClosure.binaryReject (appendFresh (appendFresh f))

theorem rejectAfterTwo_sound {f : CNF Nat} (no : rejectAfterTwo f = true) : ¬ f.Satisfiable := by
  rintro ⟨a,model⟩
  exact AffinePairClosure.binaryReject_sound no ⟨a,
    (append_exact (appendFresh f) a).mpr ((append_exact f a).mpr model)⟩

theorem rejectAfterTwo_poly :
    ComputableInPolyTime rejectAfterTwo encCNF encBool :=
  AffinePairClosure.binaryReject_poly.comp (appendFresh_poly.comp appendFresh_poly)

def intermediate : CNF Nat :=
  [[(2,true),(4,true)],[(2,true),(5,false)],[(2,false),(6,true)],[(2,false),(7,false)],
   [(3,true),(8,true)],[(3,true),(9,false)],[(3,false),(10,true)],[(3,false),(11,false)],
   [(3,true),(12,true)],[(3,true),(13,false)],[(3,false),(14,true)],[(3,false),(15,false)]]

def visibleCycle : CNF Nat :=
  [[(1,true),(2,true)],[(1,false),(2,false)],
   [(2,true),(3,true)],[(2,false),(3,false)],
   [(1,true),(3,true)],[(1,false),(3,false)]]

theorem checked_intermediate :
    intermediate.all (checks Strict.input) = true := by decide +kernel

theorem intermediate_in_first : intermediate ⊆ appendFresh Strict.input :=
  fun _ used => checked_retained (List.all_eq_true.mp checked_intermediate _ used)

theorem checked_visible :
    visibleCycle.all (checks (Strict.input ++ intermediate)) = true := by decide +kernel

theorem visible_in_second : visibleCycle ⊆ appendFresh (appendFresh Strict.input) := by
  intro r hv
  have sub : (Strict.input ++ intermediate : CNF Nat) ⊆ appendFresh Strict.input :=
    fun _ h => (List.mem_append.mp h).elim (List.mem_append_left _) (intermediate_in_first ·)
  exact checked_retained (checks_mono sub (List.all_eq_true.mp checked_visible r hv))

theorem visible_cycle_unsat : ¬ visibleCycle.Satisfiable := by
  rintro ⟨a,model⟩
  cases h1 : a 1 <;> cases h2 : a 2 <;> cases h3 : a 3 <;>
    simp_all [visibleCycle,CNF.eval_cons,Clause.eval_cons,Literal.eval]

theorem input_rejected_after_two : rejectAfterTwo Strict.input = true := by
  apply (AffinePairClosure.binaryReject_exact _).mpr
  intro has
  obtain ⟨a,model⟩ := has
  apply visible_cycle_unsat
  refine ⟨a,(CNF.eval_eq_true_iff ..).mpr ?_⟩
  intro r used
  have short : r.length ≤ 2 := by
    simp [visibleCycle] at used
    rcases used with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  exact (CNF.eval_eq_true_iff ..).mp model r
    (List.mem_filter.mpr ⟨visible_in_second used,decide_eq_true short⟩)

def missed (f : CNF Nat) : Clause Nat → Bool
  | [l,m] => !Packed.refutes (pinned f l m)
  | _ => false

theorem missed_not_learned {f : CNF Nat} {r : Clause Nat} (miss : missed f r = true) :
    r ∉ AffinePairClosure.learned f := by
  intro used
  obtain ⟨l,_,m,_,_,bad,rfl⟩ := AffinePairClosure.learned_exact.mp used
  have hit : Packed.refutes (pinned f (Unate.flip l) (Unate.flip m)) = true := by
    simpa [Packed.refutes_exact,pinned,BinaryAffine.flip_involutive,AffinePhaseClosure.failed] using bad
  simp [missed,AffinePairClosure.denial,hit] at miss


private def missesEdge (u v : Nat) : Bool :=
  missed Strict.input [(u,true),(v,true)] && missed Strict.input [(u,false),(v,false)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 24000000 in
private theorem misses12 : missesEdge 1 2 = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 24000000 in
private theorem misses23 : missesEdge 2 3 = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 24000000 in
private theorem misses13 : missesEdge 1 3 = true := by decide +kernel

theorem visible_absent_after_one {r : Clause Nat} (used : r ∈ visibleCycle) :
    r ∉ appendFresh Strict.input := by
  have ab := (Bool.and_eq_true _ _).mp misses12
  have bc := (Bool.and_eq_true _ _).mp misses23
  have ac := (Bool.and_eq_true _ _).mp misses13
  have missedAll : visibleCycle.all (missed Strict.input) = true := by
    simp only [visibleCycle,List.all_cons,List.all_nil,ab.1,ab.2,bc.1,bc.2,ac.1,ac.2,Bool.true_and]
  have no := missed_not_learned (List.all_eq_true.mp missedAll _ used)
  intro existsRow
  rcases List.mem_append.mp existsRow with original | added
  · have three := Strict.input_width_three _ original
    have two : r.length = 2 := by
      simp only [visibleCycle,List.mem_cons,List.not_mem_nil,or_false] at used
      rcases used with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    exact (by decide : ¬ ((2 : Nat) = 3)) (two.symm.trans three)
  · exact no (mem_fresh.mp added).1

end CanonicalResidual.ProjectionWidth.AffinePairSaturation.BinaryReplay
