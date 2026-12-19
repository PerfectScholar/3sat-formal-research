import ResidualScopeGuardFactorNative
import ResidualPhaseChoiceLeafExact

/-! Replace witnesses by candidates that preserve all of their cross-clause supports. -/
namespace CanonicalResidual.PinSummary.ExteriorScope.GuardWitnessCover

open Cslib.Logic.PL
open GuardComponents (Query)
open GuardFactor (compile finishSeparable finishSeparable_exact finishSeparable_covered)
open BoundaryStates (Fits PairTests extendFromPairTests)
open ProjectionWidth.BinaryAffine (Lit binaryCore boundary setup)
open ProjectionWidth.ChoicePath (compatible remaining)
open ProjectionWidth.ChoiceLeaf (Models feasible)

def transfers (table rows : CNF Nat) (r : Clause Nat) (old fresh : Lit) : Bool :=
  feasible table fresh && rows.all (fun s => s == r ||
    s.all (fun t => !compatible table old t || compatible table fresh t))

def covers (table rows : CNF Nat) (r kept : Clause Nat) : Bool :=
  r.all fun old => !feasible table old || kept.any (transfers table rows r old)

def candidates (r : Clause Nat) : CNF Nat :=
  r.flatMap fun a => r.map fun b => if a == b then [a] else [a,b]

def shorten (table rows : CNF Nat) (r : Clause Nat) : Clause Nat :=
  ((candidates r).find? (covers table rows r)).getD r

def contract (table rows : CNF Nat) : CNF Nat := rows.map (shorten table rows)

def reduce (f : CNF Nat) : CNF Nat :=
  binaryCore f ++ contract (setup f).2 (remaining f)

def attempt (q : Query) : Option Bool := (compile q).bind (fun f => finishSeparable (reduce f))

def run (q : Query) : Option Bool := (attempt q).orElse (fun _ => GuardFactor.run q)

theorem transfers_iff (table rows : CNF Nat) (r : Clause Nat) (old fresh : Lit) :
    transfers table rows r old fresh = true ↔ feasible table fresh = true ∧
      ∀ s ∈ rows, s ≠ r → ∀ t ∈ s, compatible table old t = true → compatible table fresh t = true := by
  simp [transfers, List.all_eq_true, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
    or_iff_not_imp_left]

theorem candidates_iff {r kept : Clause Nat} :
    kept ∈ candidates r ↔
      (∃ a ∈ r, kept = [a]) ∨ ∃ a ∈ r, ∃ b ∈ r, a ≠ b ∧ kept = [a,b] := by
  simp only [candidates, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨a, ha, b, hb, eq⟩
    by_cases same : a = b
    · exact Or.inl ⟨a,ha,by simpa [same] using eq.symm⟩
    · exact Or.inr ⟨a,ha,b,hb,same,by simpa [same] using eq.symm⟩
  · rintro (⟨a,ha,rfl⟩ | ⟨a,ha,b,hb,ne,rfl⟩)
    · exact ⟨a,ha,a,ha,by simp⟩
    · exact ⟨a,ha,b,hb,by simp [ne]⟩

theorem candidates_length (r : Clause Nat) : (candidates r).length = r.length ^ 2 := by
  simp [candidates, List.length_flatMap, pow_two]

private theorem candidate_properties {r kept : Clause Nat} (listed : kept ∈ candidates r) :
    kept ⊆ r ∧ kept.length ≤ 2 := by
  rcases candidates_iff.mp listed with ⟨a,ha,rfl⟩ | ⟨a,ha,b,hb,_,rfl⟩ <;>
    simp_all [List.subset_def]

theorem shorten_subset (table rows : CNF Nat) (r : Clause Nat) : shorten table rows r ⊆ r := by
  unfold shorten
  cases h : (candidates r).find? (covers table rows r) with
  | none => simp
  | some kept => exact (candidate_properties (List.mem_of_find?_eq_some h)).1

theorem shorten_ready {table rows : CNF Nat} {r kept : Clause Nat}
    (listed : kept ∈ candidates r) (yes : covers table rows r kept = true) :
    (shorten table rows r).length ≤ 2 := by
  unfold shorten
  cases h : (candidates r).find? (covers table rows r) with
  | none => exact False.elim (List.find?_eq_none.mp h kept listed yes)
  | some picked => exact (candidate_properties (List.mem_of_find?_eq_some h)).2

private theorem shorten_pick {table rows : CNF Nat} {r : Clause Nat} {old : Lit}
    (used : old ∈ r) (live : feasible table old = true) :
    ∃ fresh ∈ shorten table rows r, transfers table rows r old fresh = true := by
  unfold shorten
  cases h : (candidates r).find? (covers table rows r) with
  | none => exact ⟨old,used,(transfers_iff ..).mpr ⟨live,fun _ _ _ _ _ good => good⟩⟩
  | some kept =>
    have yes : covers table rows r kept = true := List.find?_some h
    have valid := List.all_eq_true.mp yes old used
    simpa [live] using List.any_eq_true.mp (show kept.any (transfers table rows r old) = true by simpa [live] using valid)

private theorem in_boundary {f : CNF Nat} {r : Clause Nat} {l : Lit}
    (used : r ∈ remaining f) (hl : l ∈ r) : ProjectionWidth.Unate.flip l ∈ boundary f :=
  ConsequenceClosure.signedNames_mem.mpr (CNF.mem_distinctVars.mpr
    (CNF.mem_vars.mpr ⟨r,(List.mem_filter.mp used).1,l.2,hl⟩))

/-- Choices can be replaced simultaneously: a pair of old choices first transfers
    on one side and then on the other, before the binary model is reconstructed. -/
theorem contract_exact {base rows : CNF Nat} {names : List Lit}
    (width : ∀ r ∈ base, r.length ≤ 2)
    (inScope : ∀ r ∈ rows, ∀ l ∈ r, ProjectionWidth.Unate.flip l ∈ names) :
    Models base (contract (ProjectionWidth.BinaryAffine.summary base names) rows) ↔ Models base rows := by
  let table := ProjectionWidth.BinaryAffine.summary base names
  constructor
  · rintro ⟨a,core,all⟩
    refine ⟨a,core,(CNF.eval_eq_true_iff ..).mpr fun r hr => ?_⟩
    obtain ⟨l,hl,yes⟩ := (Clause.eval_eq_true_iff ..).mp
      ((CNF.eval_eq_true_iff ..).mp all _ (List.mem_map_of_mem hr))
    exact (Clause.eval_eq_true_iff ..).mpr ⟨l,shorten_subset table rows r hl,yes⟩
  · rintro ⟨model,core,all⟩
    classical
    have take (r : Clause Nat) : ∃ p : Lit × Lit, r ∈ rows →
        p.1 ∈ r ∧ model p.1.1 = p.1.2 ∧ p.2 ∈ shorten table rows r ∧
          transfers table rows r p.1 p.2 = true := by
      by_cases hr : r ∈ rows
      · obtain ⟨old,used,holds⟩ := (Clause.eval_eq_true_iff ..).mp
          ((CNF.eval_eq_true_iff ..).mp all r hr)
        have live := (ProjectionWidth.ChoiceLeaf.feasible_iff width (inScope r hr old used)).mpr
          ⟨model,core,by simpa [Fits] using holds⟩
        obtain ⟨fresh,kept,pass⟩ := shorten_pick used live
        exact ⟨(old,fresh),fun _ => ⟨used,holds,kept,pass⟩⟩
      · exact ⟨((0,false),(0,false)),fun seen => (hr seen).elim⟩
    choose choice chosen using take
    let picked (r : Clause Nat) := (choice r).2
    have pickedScope (r : Clause Nat) (hr : r ∈ rows) :=
      inScope r hr (picked r) (shorten_subset table rows r (chosen r hr).2.2.1)
    have single (r : Clause Nat) (hr : r ∈ rows) :
        ∃ a : Nat → Bool, base.eval a = true ∧ Fits a [picked r] :=
      (ProjectionWidth.ChoiceLeaf.feasible_iff width (pickedScope r hr)).mp
        ((transfers_iff ..).mp (chosen r hr).2.2.2).1
    have pair (r s : Clause Nat) (hr : r ∈ rows) (hs : s ∈ rows) :
        ∃ a : Nat → Bool, base.eval a = true ∧ Fits a [picked r,picked s] := by
      by_cases same : r = s
      · subst s
        simpa [Fits] using single r hr
      have oldR := inScope r hr _ (chosen r hr).1
      have oldS := inScope s hs _ (chosen s hs).1
      have jointly := (ProjectionWidth.ChoiceLeaf.compatible_iff width oldR oldS).mpr
        ⟨model,core,by simpa [Fits] using And.intro (chosen r hr).2.1 (chosen s hs).2.1⟩
      have first := (transfers_iff ..).mp (chosen r hr).2.2.2
      have second := (transfers_iff ..).mp (chosen s hs).2.2.2
      have mixed := first.2 s hs (fun eq => same eq.symm) _ (chosen s hs).1 jointly
      rw [ProjectionWidth.ChoiceLeaf.compatible_symm] at mixed
      have both := second.2 r hr same _ (shorten_subset table rows r (chosen r hr).2.2.1) mixed
      rw [ProjectionWidth.ChoiceLeaf.compatible_symm] at both
      exact (ProjectionWidth.ChoiceLeaf.compatible_iff width (pickedScope r hr) (pickedScope s hs)).mp both
    have tests : PairTests (fun a : Nat → Bool => base.eval a = true) (rows.map picked) := by
      intro check size inside
      rcases check with _ | ⟨l,_ | ⟨k,_ | ⟨m,tail⟩⟩⟩
      · exact ⟨model,core,by simp [Fits]⟩
      · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp (inside l (by simp))
        exact single r hr
      · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp (inside l (by simp))
        obtain ⟨s,hs,rfl⟩ := List.mem_map.mp (inside k (by simp))
        exact pair r s hr hs
      · simp at size
    obtain ⟨a,yes,fit⟩ := extendFromPairTests _ (BinaryCoreSummary.widthTwo_majority base width) _ tests
    refine ⟨a,yes,(CNF.eval_eq_true_iff ..).mpr fun kept used => ?_⟩
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp used
    exact (Clause.eval_eq_true_iff ..).mpr
      ⟨picked r,(chosen r hr).2.2.1,fit (picked r) (List.mem_map_of_mem hr)⟩

theorem reduce_exact (f : CNF Nat) : (reduce f).Satisfiable ↔ f.Satisfiable := by
  have parts (a : Nat → Bool) : f.eval a = true ↔ (binaryCore f).eval a = true ∧ (remaining f).eval a = true := by
    have complement (r : Clause Nat) : (!decide (r.length ≤ 2)) = decide (2 < r.length) := by
      by_cases h : r.length ≤ 2
      · simp [h, Nat.not_lt_of_ge h]
      · simp [h, Nat.lt_of_not_ge h]
    simpa only [binaryCore, remaining, complement] using
      PairProjection.eval_filter_split f (fun r => decide (r.length ≤ 2)) a
  have rebuild : (reduce f).Satisfiable ↔ Models (binaryCore f) (contract (setup f).2 (remaining f)) := by
    simp only [CNF.Satisfiable, reduce, CNF.eval_append, Bool.and_eq_true, Models]
  exact rebuild.trans ((contract_exact (ProjectionWidth.BinaryAffine.binaryCore_width f)
    (fun _ hr _ hl => in_boundary hr hl)).trans (exists_congr fun a => (parts a).symm))

theorem reduce_binary {f : CNF Nat}
    (fit : ∀ r ∈ remaining f, ∃ k ∈ candidates r, covers (setup f).2 (remaining f) r k = true) :
    ∀ r ∈ reduce f, r.length ≤ 2 := by
  intro r hr
  rcases List.mem_append.mp hr with kept | changed
  · exact ProjectionWidth.BinaryAffine.binaryCore_width f r kept
  · obtain ⟨s,hs,rfl⟩ := List.mem_map.mp changed
    obtain ⟨k,hk,ok⟩ := fit s hs
    exact shorten_ready hk ok

theorem attempt_exact {q : Query} {b : Bool} (got : attempt q = some b) :
    b = true ↔ q.1.Satisfiable := by
  obtain ⟨f,compiled,solved⟩ := Option.bind_eq_some_iff.mp got
  exact (finishSeparable_exact solved).trans ((reduce_exact f).trans (GuardFactor.compile_sat compiled))

theorem attempt_covered {q : Query} {f : CNF Nat} (made : compile q = some f)
    (fit : ∀ r ∈ remaining f, ∃ k ∈ candidates r, covers (setup f).2 (remaining f) r k = true) :
    (attempt q).isSome = true := by
  rw [attempt, made, Option.bind_some]
  apply finishSeparable_covered
  intro b hb
  have noRows : GuardFactor.rest (GuardFactor.slice b) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro r hr
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp (List.mem_filter.mp hr).1
    have found := (GuardComponents.components_cover _).mem_iff.mp (List.mem_flatten.mpr ⟨b,hb,hp⟩)
    obtain ⟨c,hc,eq⟩ := List.mem_map.mp found
    have narrow := reduce_binary fit c hc
    rw [← eq] at hr
    simpa [GuardFactor.rest, GuardFactor.short, narrow] using (List.mem_filter.mp hr).2
  simp [noRows]

theorem run_exact {q : Query} {b : Bool} (got : run q = some b) :
    b = true ↔ q.1.Satisfiable := by
  cases h : attempt q with
  | none => exact GuardFactor.run_exact (by simpa [run,h] using got)
  | some first =>
    have eq : first = b := by simpa [run,h] using got
    exact attempt_exact (eq ▸ h)

end CanonicalResidual.PinSummary.ExteriorScope.GuardWitnessCover
