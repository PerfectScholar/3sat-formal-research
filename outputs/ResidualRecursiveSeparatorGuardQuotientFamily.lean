import ResidualRecursiveSeparatorGuardQuotient

namespace CanonicalResidual.FourCube.RecursiveSeparator.GuardQuotient.Examples

open Cslib.Logic.PL ProjectionWidth
open Guarded (Query)
open DepthExamples (guards triple)

def signedFrame (m : Nat) (left right : Bool) : CNF Nat :=
  (List.range (3*m)).flatMap fun u =>
    ((List.range (3*m)).filter fun v => v != u).map fun v => [(u,left),(v,right)]

def signedQuery (m : Nat) (left right : Bool) : Query := (signedFrame m left right,guards m,([],[],[],[]))

def frame (m : Nat) : CNF Nat := signedFrame m false true

def query (m : Nat) : Query := signedQuery m false true

theorem signed_row {m : Nat} {left right : Bool} {r : Clause Nat} (hr : r ∈ signedFrame m left right) :
    ∃ u < 3*m,∃ v < 3*m,u ≠ v ∧ r = [(u,left),(v,right)] := by
  obtain ⟨u,hu,next⟩ := List.mem_flatMap.mp hr
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp next
  have different : v ≠ u := by simpa using (List.mem_filter.mp hv).2
  exact ⟨u,List.mem_range.mp hu,v,List.mem_range.mp (List.mem_filter.mp hv).1,Ne.symm different,rfl⟩

private theorem frame_row {m : Nat} {r : Clause Nat} (hr : r ∈ frame m) :
    ∃ u < 3*m,∃ v < 3*m,r = [(u,false),(v,true)] := by
  obtain ⟨u,hu,v,hv,_,same⟩ := signed_row hr
  exact ⟨u,hu,v,hv,same⟩

theorem guard_range {m : Nat} {r : Clause Nat} {v : Nat} {b : Bool}
    (hr : r ∈ guards m) (hl : (v,b) ∈ r) : v < 3*m := by
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hr
  have valid := List.mem_range.mp hi
  simp [triple] at hl
  rcases hl with ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> omega

theorem signed_link {m u v : Nat} {left right : Bool}
    (first : u < 3*m) (second : v < 3*m) (ne : u ≠ v) :
    [(u,left),(v,right)] ∈ signedFrame m left right := by
  exact List.mem_flatMap.mpr ⟨u,List.mem_range.mpr first,List.mem_map.mpr
    ⟨v,List.mem_filter.mpr ⟨List.mem_range.mpr second,by simp [ne.symm]⟩,rfl⟩⟩

private theorem link {m u v : Nat} (first : u < 3*m) (second : v < 3*m) (ne : u ≠ v) :
    [(u,false),(v,true)] ∈ frame m :=
  signed_link first second ne

theorem signed_binary (m : Nat) (left right : Bool) : Context.Binary (signedQuery m left right).1 := by
  intro r hr
  obtain ⟨_,_,_,_,_,rfl⟩ := signed_row hr
  simp

theorem frame_binary (m : Nat) : Context.Binary (query m).1 :=
  signed_binary m false true

theorem frame_agrees {m : Nat} {a : Nat → Bool} (base : (frame m).eval a = true)
    {u v : Nat} (hu : u < 3*m) (hv : v < 3*m) : a u = a v := by
  by_cases eq : u = v
  · rw [eq]
  · have forward := (CNF.eval_eq_true_iff ..).mp base _ (link hu hv eq)
    have backward := (CNF.eval_eq_true_iff ..).mp base _ (link hv hu (Ne.symm eq))
    cases ua : a u <;> cases va : a v
    · rfl
    · simp [Clause.eval_cons,Literal.eval,ua,va] at backward
    · simp [Clause.eval_cons,Literal.eval,ua,va] at forward
    · rfl

theorem every_guard_copies_root {m : Nat} {r : Clause Nat} (hr : r ∈ guards m) (a : Nat → Bool)
    (base : (frame m).eval a = true) : r.eval a = a 0 := by
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hr
  have valid := List.mem_range.mp hi
  have root : 0 < 3*m := by omega
  have eq₀ := frame_agrees base (show 3*i < 3*m by omega) root
  have eq₁ := frame_agrees base (show 3*i+1 < 3*m by omega) root
  have eq₂ := frame_agrees base (show 3*i+2 < 3*m by omega) root
  simp [triple,Clause.eval_cons,Literal.eval,eq₀,eq₁,eq₂]

private theorem uniform_frame (m : Nat) (b : Bool) : (frame m).eval (fun _ => b) = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r hr
  obtain ⟨_,_,_,_,rfl⟩ := frame_row hr
  cases b <;> simp [Clause.eval_cons,Literal.eval]

theorem pruning_unchanged (m : Nat) : pruneImplied (query m) = query m := by
  let q := query m
  have eq : q.2.1.filter (fun r => !excludes (table q) r) = q.2.1 := by
    apply List.filter_eq_self.mpr
    intro r hr
    have cannot : excludes (table q) r ≠ true := by
      intro yes
      have need := (excluded_exact (frame_binary m) hr).mp yes (fun _ => false) (uniform_frame m false)
      rw [every_guard_copies_root hr _ (uniform_frame m false)] at need
      contradiction
    simp [cannot]
  change (q.1,q.2.1.filter (fun r => !excludes (table q) r),q.2.2) = (q.1,q.2.1,q.2.2)
  rw [eq]

theorem signed_joined (m : Nat) (left right : Bool) :
    JoinedBy (ComponentFrames.frame (signedQuery m left right)) left right := by
  refine ⟨?_,DepthExamples.guards_disjoint m,?_⟩
  · intro r hr
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hr
    simp [triple]
  · intro u hu v hv ne
    obtain ⟨r,hr,b,hb⟩ := CNF.mem_vars.mp hu
    obtain ⟨s,hs,c,hc⟩ := CNF.mem_vars.mp hv
    exact signed_link (guard_range hr hb) (guard_range hs hc) ne

theorem joined (m : Nat) : JoinedBy (ComponentFrames.frame (query m)) false true :=
  signed_joined m false true

private theorem source_range {m v : Nat} {left right : Bool}
    (hv : v ∈ (RecursiveSeparator.Examples.bg (signedQuery m left right)).distinctVars) :
    v < 3*m := by
  obtain ⟨r,hr,b,hb⟩ := CNF.mem_vars.mp (CNF.mem_distinctVars.mp hv)
  rcases List.mem_append.mp hr with inside | guard
  · obtain ⟨u,hu,w,hw,_,rfl⟩ := signed_row inside
    simp at hb
    rcases hb with ⟨rfl,_⟩ | ⟨rfl,_⟩
    · exact hu
    · exact hw
  · exact guard_range guard hb

private theorem first_guard {m : Nat} (pos : 0 < m) : triple 0 ∈ guards m :=
  List.mem_map_of_mem (List.mem_range.mpr pos)

private theorem whole_part {m : Nat} {left right : Bool} (pos : 0 < m) :
    ComponentFrames.frame (signedQuery m left right) ∈ ComponentFrames.parts (signedQuery m left right) := by
  have live : 0 ∈ (RecursiveSeparator.Examples.bg (signedQuery m left right)).distinctVars :=
    CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr
      ⟨triple 0,List.mem_append_right _ (first_guard pos),true,by simp [triple]⟩)
  have noBase : ([] : Clause Nat) ∉ signedFrame m left right := by
    intro found
    obtain ⟨_,_,_,_,_,impossible⟩ := signed_row found
    contradiction
  have noGuard : ([] : Clause Nat) ∉ guards m := fun found => (signed_joined m left right).nonempty [] found rfl
  have nonempty : ComponentFrames.noEmpty (ComponentFrames.frame (signedQuery m left right)) = true := by
    simpa [ComponentFrames.noEmpty,ComponentFrames.frame,signedQuery] using And.intro noBase noGuard
  exact (RecursiveSeparator.Examples.single_part_of_links live
    (fun _ hw ne => List.mem_append_left _ (signed_link (left := left) (right := right)
      (by omega) (source_range hw) (Ne.symm ne))) nonempty _).mpr rfl

theorem signed_plan_incomplete {m k : Nat} (left right : Bool) (many : k+12 ≤ m) :
    complete (assembled k (signedQuery m left right)) ≠ true := by
  intro ok
  obtain ⟨t,compiled⟩ := complete_iff.mp ok _ (whole_part (by omega))
  have no := discover_none_if_depth_below_signed (signed_joined m left right) k
    (by simpa [ComponentFrames.frame,signedQuery,DepthExamples.row_count] using many)
  rw [no] at compiled
  contradiction

theorem pruned_refused {m k : Nat} (many : k+12 ≤ m) : synthPruned k (query m) = none := by
  have impossible : complete (assembled k (query m)) ≠ true := signed_plan_incomplete false true many
  simp [synthPruned,pruning_unchanged,synth,attempt,ready,impossible]

theorem merge_to_one (m : Nat) : (merge (query (m+1))).2.1 = [triple 0] := by
  have head : (query (m+1)).2.1 = triple 0 :: ((List.range m).map (fun i => triple (i+1))) := by
    simp [query,signedQuery,guards,List.range_succ_eq_map,List.map_map,Function.comp_def,Nat.succ_eq_add_one]
  apply merge_one_class (frame_binary (m+1)) head
  intro r hr a base
  exact (every_guard_copies_root hr a base).trans
    (every_guard_copies_root (first_guard (by omega) : triple 0 ∈ guards (m+1)) a base).symm

theorem model_exact {m : Nat} (pos : 0 < m) (a : Nat → Bool) :
    Guarded.Holds (query m) a ↔ (frame m).eval a = true ∧ a 0 = true := by
  constructor
  · intro h
    have needed := (CNF.eval_eq_true_iff ..).mp h.2.1 _ (first_guard pos)
    exact ⟨h.1,(every_guard_copies_root (first_guard pos) a h.1).symm.trans needed⟩
  · rintro ⟨base,root⟩
    refine ⟨base,(CNF.eval_eq_true_iff ..).mpr ?_,⟨[],List.mem_cons_self,by simp [BoundaryStates.Fits]⟩⟩
    exact fun r hr => (every_guard_copies_root hr a base).trans root

theorem merged_succeeds (m : Nat) : ∃ g,synthMerged 0 (query (m+1)) = some g := by
  let q := query (m+1)
  let reduced := merge q
  have thin : Context.Binary q.1 := frame_binary (m+1)
  have ok := ready_of_single_guard (q := reduced) thin (merge_to_one m) (by decide)
  let binary : CNF Nat := [(0,true)] :: frame (m+1)
  have exactModel (a : Nat → Bool) : Guarded.Holds reduced a ↔ binary.eval a = true := by
    rw [merge_preserves thin,model_exact (by omega)]
    simp [binary,CNF.eval_cons,Clause.eval_cons,Literal.eval,and_comm]
  have width : Context.Binary binary := by
    intro r hr
    rcases List.mem_cons.mp hr with rfl | rest
    · decide
    · exact thin _ rest
  have closed : BoundaryStates.MajorityClosed (Guarded.Holds reduced) := by
    intro a b c va vb vc
    exact (exactModel _).mpr (BinaryCoreSummary.widthTwo_majority binary width _ _ _
      ((exactModel a).mp va) ((exactModel b).mp vb) ((exactModel c).mp vc))
  obtain ⟨g,result⟩ := synth_of_majority ok closed
  refine ⟨g,?_⟩
  change synthMerged 0 q = some g
  simpa only [synthMerged,(Context.widthCheck_exact _).mpr thin,ite_true] using result

theorem family_satisfiable {m : Nat} (pos : 0 < m) : ∃ a,Guarded.Holds (query m) a :=
  ⟨fun _ => true,(model_exact pos _).mpr ⟨uniform_frame m true,rfl⟩⟩

theorem merged_decides_yes (m : Nat) : decideMerged 0 (query (m+1)) = some true := by
  have ok := ready_of_single_guard (q := merge (query (m+1))) (frame_binary (m+1))
    (merge_to_one m) (by decide)
  obtain ⟨b,out⟩ := decideQuery_of_ready ok
  have exactOut : decideMerged 0 (query (m+1)) = some b := out
  have yes := (decideMerged_exact exactOut).mpr (family_satisfiable (Nat.zero_lt_succ m))
  simpa only [yes] using exactOut

def plainTriple : Query := ([],[triple 0],([],[],[],[]))

private theorem plain_holds (a : Nat → Bool) :
    Guarded.Holds plainTriple a ↔ (a 0 || a 1 || a 2) = true := by
  simp [plainTriple,Guarded.Holds,triple,CNF.eval_cons,Clause.eval_cons,Literal.eval,
    FourCube.Models,FourCube.terms,BoundaryStates.Fits,Bool.or_assoc]

theorem plain_decides : decideMerged 0 plainTriple = some true := by
  obtain ⟨b,out⟩ := decideMerged_of_one_class (q := plainTriple) (r := triple 0) (rest := [])
    (by simp [plainTriple,Context.Binary]) rfl (by decide) (by simp [plainTriple])
  have yes := (decideMerged_exact out).mpr ⟨fun _ => true,(plain_holds _).mpr rfl⟩
  simpa only [yes] using out

theorem plain_never_binary (k : Nat) : synthMerged k plainTriple = none := by
  cases hit : synthMerged k plainTriple with
  | none => rfl
  | some g =>
    obtain ⟨thin,model⟩ := synthMerged_exact hit
    let a (i v : Nat) := decide (v = i)
    have yes (i : Nat) (hi : i = 0 ∨ i = 1 ∨ i = 2) : g.eval (a i) = true := by
      apply (model _).mpr
      apply (plain_holds _).mpr
      rcases hi with rfl | rfl | rfl <;> rfl
    have joined := BinaryCoreSummary.widthTwo_majority g thin (a 0) (a 1) (a 2)
      (yes 0 (by simp)) (yes 1 (by simp)) (yes 2 (by simp))
    have impossible := (plain_holds _).mp ((model _).mp joined)
    simp [a,BoundaryStates.majority] at impossible

end CanonicalResidual.FourCube.RecursiveSeparator.GuardQuotient.Examples
