import ResidualScopeGuardKnockoutNative

/-! Compress the conflict sets in each exterior component before combining them. -/
namespace CanonicalResidual.PinSummary.ExteriorScope.GuardFactor

open Cslib.Logic.PL
open GuardComponents (Block Query splitRows insideRows outsideRows splitComponents accepts)
open GuardKnockout (Conflicts classify emit classify_shape emit_exact)

abbrev Reports := List (Option Conflicts)
abbrev Plan := CNF Nat × List Block

def plan (q : Query) : Plan :=
  let b := splitRows q
  (insideRows b,splitComponents (outsideRows b))

def reports (blocks : List Block) : Reports := blocks.map classify

def readReport (r : Option Conflicts) : CNF Nat := emit (r.getD [])

def assemble (pure : CNF Nat) (rs : Reports) : Option (CNF Nat) :=
  if rs.all Option.isSome then some (pure ++ rs.flatMap readReport) else none

def compile (q : Query) : Option (CNF Nat) :=
  let p := plan q
  assemble p.1 (reports p.2)

private theorem block_model (b : Block) (x a : Nat → Bool) :
    accepts b x a ↔ (insideRows b).eval x = true ∧ ∀ c ∈ splitComponents (outsideRows b), accepts c x a := by
  have coverage := GuardComponents.components_cover (outsideRows b)
  constructor
  · intro yes
    refine ⟨(CNF.eval_eq_true_iff ..).mpr ?_,fun c seen r used => ?_⟩
    · intro c seen
      obtain ⟨r,listed,rfl⟩ := List.mem_map.mp seen
      obtain ⟨live,empty⟩ := List.mem_filter.mp listed
      exact (yes r live).resolve_right (by simp [List.isEmpty_iff.mp empty])
    · have seenIn := coverage.mem_iff.mp (List.mem_flatten.mpr ⟨c,seen,used⟩)
      exact yes r (List.mem_filter.mp seenIn).1
  · rintro ⟨pure,all⟩ r live
    by_cases empty : r.2.isEmpty = true
    · exact Or.inl ((CNF.eval_eq_true_iff ..).mp pure r.1 (List.mem_map_of_mem (List.mem_filter.mpr ⟨live,empty⟩)))
    · have inRows : r ∈ outsideRows b := List.mem_filter.mpr ⟨live,by simpa using empty⟩
      obtain ⟨c,seen,used⟩ := List.mem_flatten.mp (coverage.mem_iff.mpr inRows)
      exact all c seen r used

private theorem split_model (q : Query) (x a : Nat → Bool) :
    accepts (splitRows q) x a ↔ q.1.eval (blend q.2 x a) = true := by
  constructor
  · intro good
    apply (CNF.eval_eq_true_iff ..).mpr
    intro c used
    rw [eval_blend,Bool.or_eq_true]
    exact good _ (List.mem_map_of_mem used)
  · intro good r seen
    obtain ⟨c,used,rfl⟩ := List.mem_map.mp seen
    have out := (CNF.eval_eq_true_iff ..).mp good c used
    rwa [eval_blend,Bool.or_eq_true] at out

private theorem report_eval {bs : List Block} (all : (reports bs).all Option.isSome = true) (x : Nat → Bool) :
    CNF.eval x ((reports bs).flatMap readReport) = true ↔ ∀ b ∈ bs, ∃ a, accepts b x a := by
  have local_ (b : Block) (used : b ∈ bs) : (readReport (classify b)).eval x = true ↔ ∃ a, accepts b x a := by
    have okay := List.all_eq_true.mp all (classify b) (List.mem_map_of_mem used)
    cases status : classify b with
    | none => simp [status] at okay
    | some cs => simpa [readReport,status] using emit_exact status x
  simp only [reports,List.flatMap_map,CNF.eval_flatMap_eq_true_iff]
  exact ⟨fun model b seen => (local_ b seen).mp (model b seen),
    fun model b seen => (local_ b seen).mpr (model b seen)⟩

theorem compile_ready (q : Query) :
    (compile q).isSome = true ↔ ∀ b ∈ (plan q).2, (classify b).isSome = true := by
  unfold compile assemble
  by_cases yes : (reports (plan q).2).all Option.isSome = true
  · simp only [yes,ite_true,Option.isSome_some,true_iff]
    intro b used
    exact List.all_eq_true.mp yes (classify b) (List.mem_map_of_mem used)
  · simp only [yes,ite_false,Option.isSome_none,Bool.false_eq_true,false_iff]
    intro all
    apply yes
    apply List.all_eq_true.mpr
    intro o used
    obtain ⟨b,seen,rfl⟩ := List.mem_map.mp used
    exact all b seen

theorem compile_exact {q : Query} {f : CNF Nat} (made : compile q = some f) (x : Nat → Bool) :
    f.eval x = true ↔ ∃ a, q.1.eval (blend q.2 x a) = true := by
  let p := plan q
  by_cases all : (reports p.2).all Option.isSome = true
  · have eq : p.1 ++ (reports p.2).flatMap readReport = f := by
      simpa only [compile,assemble,show plan q=p from rfl,all,ite_true,Option.some.injEq] using made
    rw [← eq,CNF.eval_append,Bool.and_eq_true,report_eval all x]
    have apart := GuardComponents.components_separate (outsideRows (splitRows q))
    rw [← GuardComponents.glue_exteriors p.2 x apart,← exists_and_left]
    exact exists_congr (fun a => (block_model (splitRows q) x a).symm.trans (split_model q x a))
  · simp only [compile,assemble,show plan q=p from rfl,all] at made
    contradiction

theorem compile_sat {q : Query} {f : CNF Nat} (made : compile q = some f) :
    f.Satisfiable ↔ q.1.Satisfiable := by
  constructor
  · rintro ⟨x,good⟩
    obtain ⟨a,yes⟩ := (compile_exact made x).mp good
    exact ⟨_,yes⟩
  · rintro ⟨x,good⟩
    have same : blend q.2 x x = x := by funext v; simp [blend]
    exact ⟨x,(compile_exact made x).mpr ⟨x,by rwa [same]⟩⟩

theorem compile_rows {q : Query} {f : CNF Nat} (made : compile q = some f) :
    f.length ≤ (plan q).1.length + 2*(plan q).2.length := by
  let p := plan q
  have row (bs : List Block) : ((reports bs).flatMap readReport).length ≤ 2*bs.length := by
    induction bs with
    | nil => simp [reports]
    | cons b bs ih =>
      have head : (readReport (classify b)).length ≤ 2 := by
        cases result : classify b with
        | none => simp [readReport,emit]
        | some cs => simpa [readReport,result,emit] using (classify_shape result).2.1
      have joined : ((reports (b::bs)).flatMap readReport).length =
          (readReport (classify b)).length + ((reports bs).flatMap readReport).length := by
        simp [reports]
      rw [joined,List.length_cons]
      omega
  by_cases all : (reports p.2).all Option.isSome = true
  · have eq : p.1 ++ (reports p.2).flatMap readReport = f := by
      simpa only [compile,assemble,show plan q=p from rfl,all,ite_true,Option.some.injEq] using made
    rw [← eq,List.length_append]
    exact Nat.add_le_add_left (row p.2) _
  · simp only [compile,assemble,show plan q=p from rfl,all] at made
    contradiction

theorem local_record_budget (q : Query) :
    (((plan q).2).map fun b => (GuardComponents.keys b).length ^ 2).sum ≤ q.1.length ^ 2 := by
  have keys (b : Block) : (GuardComponents.keys b).length ≤ b.length := by
    unfold GuardComponents.keys
    exact (List.dedup_sublist _).length_le.trans (by
      exact (List.length_filter_le ..).trans (by simp))
  have sum (bs : List Block) :
      (bs.map fun b => (GuardComponents.keys b).length ^ 2).sum ≤ bs.flatten.length ^ 2 := by
    induction bs with
    | nil => simp
    | cons b bs ih =>
      simp only [List.map_cons,List.sum_cons,List.flatten_cons,List.length_append]
      have bound := Nat.add_le_add (Nat.pow_le_pow_left (keys b) 2) ih
      exact bound.trans (by nlinarith only [Nat.zero_le b.length,Nat.zero_le bs.flatten.length])
  refine (sum (plan q).2).trans (Nat.pow_le_pow_left ?_ 2)
  change (splitComponents (outsideRows (splitRows q))).flatten.length ≤ q.1.length
  rw [(GuardComponents.components_cover (outsideRows (splitRows q))).length_eq]
  exact (List.length_filter_le ..).trans (by simp [splitRows])

end CanonicalResidual.PinSummary.ExteriorScope.GuardFactor
