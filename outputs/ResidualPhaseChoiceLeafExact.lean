import ResidualPhaseChoiceLeaf

namespace CanonicalResidual.ProjectionWidth.ChoiceLeaf

open Cslib.Logic.PL
open ChoicePath (compatible across remaining unblocked_iff)
open BinaryAffine (Lit blocked summary boundary binaryCore setup)
open BoundaryStates (Fits PairTests extendFromPairTests)

abbrev Models (base rows : CNF Nat) : Prop := ∃ a : Nat → Bool, base.eval a = true ∧ rows.eval a = true

def Scoped (names : List Lit) (rows : CNF Nat) : Prop :=
  ∀ r ∈ rows, ∀ l ∈ r, Unate.flip l ∈ names

def Good (table : CNF Nat) (names : List Lit) (rows : CNF Nat) : Prop :=
  ∀ r ∈ rows, ∀ l ∈ r, Unate.flip l ∈ names ∧ feasible table l = true

private theorem singletonFit (a : Nat → Bool) (l : Lit) : Fits a [l] ↔ a l.1 = l.2 := by simp [Fits]
private theorem pairFit (a : Nat → Bool) (l k : Lit) : Fits a [l,k] ↔ a l.1 = l.2 ∧ a k.1 = k.2 := by simp [Fits]

theorem feasible_iff {base : CNF Nat} (wide : ∀ r ∈ base, r.length ≤ 2)
    {names : List Lit} {l : Lit} (scope : Unate.flip l ∈ names) :
    feasible (summary base names) l = true ↔ ∃ a : Nat → Bool, base.eval a = true ∧ Fits a [l] :=
  (Iff.of_eq (Bool.not_eq_true' _)).trans (unblocked_iff wide (by simpa using scope))

theorem compatible_iff {base : CNF Nat} (wide : ∀ r ∈ base, r.length ≤ 2)
    {names : List Lit} {l k : Lit} (scopeL : Unate.flip l ∈ names) (scopeK : Unate.flip k ∈ names) :
    compatible (summary base names) l k = true ↔ ∃ a : Nat → Bool, base.eval a = true ∧ Fits a [l,k] :=
  (Iff.of_eq (Bool.not_eq_true' _)).trans (unblocked_iff wide (by simp [scopeL,scopeK]))

/-- Old pins already share one model. Every two-pin check involving the new literal
    suffices to add that literal without changing any of those pins. -/
theorem extend_one {base : CNF Nat} (wide : ∀ r ∈ base, r.length ≤ 2) {l : Lit} {pins : List Lit}
    (kept : ∃ a : Nat → Bool, base.eval a = true ∧ Fits a pins)
    (one : ∃ a : Nat → Bool, base.eval a = true ∧ Fits a [l])
    (each : ∀ k ∈ pins, ∃ a : Nat → Bool, base.eval a = true ∧ Fits a [l,k]) :
    ∃ a : Nat → Bool, base.eval a = true ∧ Fits a (l::pins) := by
  let witness (ls : List Lit) := ∃ a : Nat → Bool, base.eval a = true ∧ Fits a ls
  have shrink {xs ys : List Lit} (h : witness ys) (sub : xs ⊆ ys) : witness xs := by
    obtain ⟨a,h,fit⟩ := h
    exact ⟨a,h,fun v hv => fit v (sub hv)⟩
  have single (k : Lit) (hk : k ∈ l::pins) : witness [k] := by
    rcases List.mem_cons.mp hk with rfl | earlier
    · exact one
    · exact shrink kept (by simpa [List.subset_def] using earlier)
  have pairs (u v : Lit) (hu : u ∈ l::pins) (hv : v ∈ l::pins) : witness [u,v] := by
    rcases List.mem_cons.mp hu with eq | hu
    · subst u
      rcases List.mem_cons.mp hv with eq | hv
      · subst v
        exact shrink one (by simp [List.subset_def])
      · exact each v hv
    · rcases List.mem_cons.mp hv with eq | hv
      · subst v
        exact shrink (each u hu) (by simp [List.subset_def])
      · exact shrink kept (by simp [List.subset_def,hu,hv])
  apply extendFromPairTests _ (BinaryCoreSummary.widthTwo_majority base wide)
  intro check size inside
  rcases check with _ | ⟨u,_ | ⟨v,_ | ⟨w,rest⟩⟩⟩
  · exact shrink kept (List.nil_subset _)
  · exact single u (inside u List.mem_cons_self)
  · exact pairs u v (inside u (by simp)) (inside v (by simp))
  · simp at size

theorem trim_good {table : CNF Nat} {names : List Lit} {rows : CNF Nat} (scope : Scoped names rows) :
    Good table names (trim table rows) := by
  intro r hr l hl
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hr
  obtain ⟨orig,ready⟩ := List.mem_filter.mp hl
  exact ⟨scope p hp l orig,ready⟩

theorem trim_exact {base : CNF Nat} (wide : ∀ r ∈ base, r.length ≤ 2)
    {names : List Lit} {rows : CNF Nat} (scope : Scoped names rows) :
    Models base (trim (summary base names) rows) ↔ Models base rows := by
  constructor
  · rintro ⟨a,core,yes⟩
    refine ⟨a,core,(CNF.eval_eq_true_iff ..).mpr (fun r hr => ?_)⟩
    have selected := (CNF.eval_eq_true_iff ..).mp yes _ (List.mem_map_of_mem hr)
    obtain ⟨l,hl,good⟩ := (Clause.eval_eq_true_iff ..).mp selected
    exact (Clause.eval_eq_true_iff ..).mpr ⟨l,(List.mem_filter.mp hl).1,good⟩
  · rintro ⟨a,core,yes⟩
    refine ⟨a,core,(CNF.eval_eq_true_iff ..).mpr (fun r hr => ?_)⟩
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hr
    obtain ⟨l,hl,good⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp yes _ hp)
    have feasible := (feasible_iff wide (scope p hp l hl)).mpr ⟨a,core,(singletonFit ..).mpr good⟩
    exact (Clause.eval_eq_true_iff ..).mpr ⟨l,List.mem_filter.mpr ⟨hl,feasible⟩,good⟩

theorem contract_good {table : CNF Nat} {names : List Lit} {rows : CNF Nat} {r : Clause Nat}
    (good : Good table names rows) : Good table names (contract table rows r) := by
  intro s hs l hl
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hs
  exact good p (List.mem_filter.mp hp).1 l ((restrict_sublist table r p).subset hl)

private theorem same_of_short {rs : List A} (small : rs.length ≤ 1) {a b : A} (ha : a ∈ rs) (hb : b ∈ rs) : a = b := by
  rcases rs with _ | ⟨r,_ | ⟨p,tail⟩⟩
  · simp at ha
  · exact (List.mem_singleton.mp ha).trans (List.mem_singleton.mp hb).symm
  · simp at small

theorem contract_exact {base : CNF Nat} (wide : ∀ r ∈ base, r.length ≤ 2)
    {names : List Lit} {rows : CNF Nat} {r : Clause Nat}
    (well : Good (summary base names) names rows) (used : r ∈ rows) (filled : r ≠ [])
    (small : eligible (summary base names) rows r = true) :
    Models base (contract (summary base names) rows r) ↔ Models base rows := by
  classical
  let table := summary base names
  let rest := others r rows
  have oneNeighbor : (neighbors table r rest).length ≤ 1 := of_decide_eq_true small
  have conflict (s : Clause Nat) (hs : s ∈ rest) (bad : across table r s = false) : s ∈ neighbors table r rest :=
    List.mem_filter.mpr ⟨hs,by simp [bad]⟩
  have original {s : Clause Nat} (hs : s ∈ rest) : s ∈ rows := (List.mem_filter.mp hs).1
  constructor
  · rintro ⟨a,core,output⟩
    have model (s : Clause Nat) (hs : s ∈ rest) : (restrictRow table r s).eval a = true :=
      (CNF.eval_eq_true_iff ..).mp output _ (List.mem_map_of_mem hs)
    have choose : ∃ l ∈ r, ∀ s ∈ rest, ∃ k ∈ s, a k.1 = k.2 ∧ compatible table l k = true := by
      by_cases linked : ∃ s ∈ rest, across table r s = false
      · obtain ⟨p,hp,bad⟩ := linked
        have live := model p hp
        rw [restrictRow,ite_eq_right (by simp [bad])] at live
        obtain ⟨k,hk,yes⟩ := (Clause.eval_eq_true_iff ..).mp live
        obtain ⟨member,eligible⟩ := List.mem_filter.mp hk
        obtain ⟨l,hl,edge⟩ := List.any_eq_true.mp eligible
        refine ⟨l,hl,fun s hs => ?_⟩
        cases check : across table r s
        · have same := same_of_short oneNeighbor (conflict s hs check) (conflict p hp bad)
          subst s
          exact ⟨k,member,yes,edge⟩
        · have sTrue : s.eval a = true := by simpa [restrictRow,check] using model s hs
          obtain ⟨b,hb,has⟩ := (Clause.eval_eq_true_iff ..).mp sTrue
          exact ⟨b,hb,has,List.all_eq_true.mp (List.all_eq_true.mp check l hl) b hb⟩
      · obtain ⟨l,hl⟩ := List.exists_mem_of_ne_nil r filled
        refine ⟨l,hl,fun s hs => ?_⟩
        have check : across table r s = true := Bool.eq_true_of_not_eq_false (fun bad => linked ⟨s,hs,bad⟩)
        have sTrue : s.eval a = true := by simpa [restrictRow,check] using model s hs
        obtain ⟨b,hb,has⟩ := (Clause.eval_eq_true_iff ..).mp sTrue
        exact ⟨b,hb,has,List.all_eq_true.mp (List.all_eq_true.mp check l hl) b hb⟩
    obtain ⟨l,hl,ready⟩ := choose
    let keep (s : Clause Nat) := s.filter (fun k => (a k.1 == k.2) && compatible table l k)
    let pins := rest.flatMap keep
    have old : Fits a pins := by
      intro k hk
      obtain ⟨s,_,here⟩ := List.mem_flatMap.mp hk
      exact beq_iff_eq.mp (Bool.and_eq_true_iff.mp (List.mem_filter.mp here).2).1
    have one := (feasible_iff wide (well r used l hl).1).mp (well r used l hl).2
    have each (k : Lit) (hk : k ∈ pins) : ∃ a' : Nat → Bool, base.eval a' = true ∧ Fits a' [l,k] := by
      obtain ⟨s,hs,here⟩ := List.mem_flatMap.mp hk
      obtain ⟨mem,yes⟩ := List.mem_filter.mp here
      exact (compatible_iff wide (well r used l hl).1 (well s (original hs) k mem).1).mp
        (Bool.and_eq_true_iff.mp yes).2
    obtain ⟨a',good,fit⟩ := extend_one wide ⟨a,core,old⟩ one each
    refine ⟨a',good,(CNF.eval_eq_true_iff ..).mpr (fun s hs => ?_)⟩
    by_cases eq : s = r
    · subst s
      exact (Clause.eval_eq_true_iff ..).mpr ⟨l,hl,fit l List.mem_cons_self⟩
    · have hs' : s ∈ rest := List.mem_filter.mpr ⟨hs,by simp [eq]⟩
      obtain ⟨k,hk,sat,ok⟩ := ready s hs'
      have pin : k ∈ pins := List.mem_flatMap.mpr ⟨s,hs',List.mem_filter.mpr ⟨hk,by simp [sat,ok]⟩⟩
      exact (Clause.eval_eq_true_iff ..).mpr ⟨k,hk,fit k (List.mem_cons_of_mem _ pin)⟩
  · rintro ⟨a,good,model⟩
    have holds := (CNF.eval_eq_true_iff ..).mp model
    obtain ⟨l,hl,yes⟩ := (Clause.eval_eq_true_iff ..).mp (holds r used)
    refine ⟨a,good,(CNF.eval_eq_true_iff ..).mpr (fun s hs => ?_)⟩
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hs
    have pTrue := holds p (original hp)
    change (restrictRow table r p).eval a = true
    cases check : across table r p
    · obtain ⟨k,hk,found⟩ := (Clause.eval_eq_true_iff ..).mp pTrue
      have edge := (compatible_iff wide (well r used l hl).1 (well p (original hp) k hk).1).mpr
        ⟨a,good,(pairFit ..).mpr ⟨yes,found⟩⟩
      rw [restrictRow,ite_eq_right (by simp [check])]
      exact (Clause.eval_eq_true_iff ..).mpr ⟨k,List.mem_filter.mpr ⟨hk,List.any_eq_true.mpr ⟨l,hl,edge⟩⟩,found⟩
    · simpa [restrictRow,check] using pTrue

theorem advance_exact {base : CNF Nat} (wide : ∀ r ∈ base, r.length ≤ 2)
    {names : List Lit} {rows : CNF Nat} (active : Good (summary base names) names rows) :
    Good (summary base names) names (advance (summary base names) rows) ∧
      (Models base (advance (summary base names) rows) ↔ Models base rows) := by
  by_cases empty : rows.contains [] = true
  · rw [advance_fixed (Or.inl empty)]
    exact ⟨active,Iff.rfl⟩
  cases pick_ : pick (summary base names) rows with
  | none =>
    rw [advance_fixed (Or.inr pick_)]
    exact ⟨active,Iff.rfl⟩
  | some r =>
    have used : r ∈ rows := List.mem_of_find?_eq_some pick_
    have ready : eligible (summary base names) rows r = true := List.find?_some pick_
    have filled : r ≠ [] := fun eq => empty (List.contains_iff_mem.mpr (eq ▸ used))
    rw [advance,ite_eq_right empty,pick_]
    exact ⟨contract_good (r := r) active,contract_exact wide active used filled ready⟩

theorem sweep_exact {base : CNF Nat} (wide : ∀ r ∈ base, r.length ≤ 2)
    {names : List Lit} {rows : CNF Nat} (active : Good (summary base names) names rows) :
    Models base (sweep (summary base names) rows) ↔ Models base rows := by
  have loop (n : Nat) : Good (summary base names) names ((advance (summary base names))^[n] rows) ∧
      (Models base ((advance (summary base names))^[n] rows) ↔ Models base rows) := by
    induction n with
    | zero => exact ⟨active,Iff.rfl⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      have step := advance_exact wide ih.1
      exact ⟨step.1,step.2.trans ih.2⟩
  exact (loop _).2

theorem run_exact {base : CNF Nat} (wide : ∀ r ∈ base, r.length ≤ 2)
    {names : List Lit} {rows : CNF Nat} (scope : Scoped names rows) {b : Bool}
    (done : run (summary base names) rows = some b) : b = true ↔ ¬ Models base rows := by
  let table := summary base names
  have equivalent := (sweep_exact wide (trim_good (table := table) scope)).trans (trim_exact wide scope)
  have coreSat := unblocked_iff wide (names := names) (pins := []) (by simp)
  by_cases stopped : blocked table [] = true
  · have no : ¬ Models base rows := fun ⟨a,ha,_⟩ =>
      (BinaryAffine.summary_blocks_iff wide (names := names) (pins := []) (by simp)).mp stopped ⟨a,ha,by simp [Fits]⟩
    have eq : b = true := by simpa [run,table,stopped] using done.symm
    exact ⟨fun _ => no,fun _ => eq⟩
  let out := sweep table (trim table rows)
  have exactOut : decideResidual out = some b := by simpa [run,table,stopped] using done
  unfold decideResidual at exactOut
  split at exactOut
  · rename_i empty
    have eq := (Option.some.inj exactOut).symm
    have no : ¬ Models base rows := by
      intro sat
      obtain ⟨a,_ ,ha⟩ := equivalent.mpr sat
      exact Bool.false_ne_true ((CNF.eval_eq_true_iff ..).mp ha [] (List.contains_iff_mem.mp empty))
    exact ⟨fun _ => no,fun _ => eq⟩
  · split at exactOut
    · rename_i nil
      have eq := (Option.some.inj exactOut).symm
      have ready : out = [] := List.isEmpty_iff.mp nil
      obtain ⟨a,ha,_⟩ := coreSat.mp (Bool.eq_false_iff.mpr stopped)
      have sat : Models base rows := equivalent.mp ⟨a,ha,by change out.eval a = true; rw [ready]; rfl⟩
      simp [eq,sat]
    · contradiction

theorem attempt_exact {f : CNF Nat} {b : Bool} (done : attempt f = some b) : b = true ↔ ¬ f.Satisfiable := by
  have scope : Scoped (boundary f) (remaining f) := fun r hr l hl =>
    ConsequenceClosure.signedNames_mem.mpr (CNF.mem_distinctVars.mpr
      (CNF.mem_vars.mpr ⟨r,(List.mem_filter.mp hr).1,l.2,hl⟩))
  have pair : Models (binaryCore f) (remaining f) ↔ f.Satisfiable := by
    constructor
    · rintro ⟨a,base,later⟩
      refine ⟨a,(CNF.eval_eq_true_iff ..).mpr (fun r hr => ?_)⟩
      by_cases bin : r.length ≤ 2
      · exact (CNF.eval_eq_true_iff ..).mp base r (List.mem_filter.mpr ⟨hr,by simp [bin]⟩)
      · exact (CNF.eval_eq_true_iff ..).mp later r (List.mem_filter.mpr ⟨hr,by simp [Nat.lt_of_not_ge bin]⟩)
    · rintro ⟨a,yes⟩
      have part := (CNF.eval_eq_true_iff ..).mp yes
      exact ⟨a,(CNF.eval_eq_true_iff ..).mpr (fun r h => part r (List.mem_filter.mp h).1),
        (CNF.eval_eq_true_iff ..).mpr (fun r h => part r (List.mem_filter.mp h).1)⟩
  exact (run_exact (BinaryAffine.binaryCore_width f) scope done).trans (not_congr pair)

theorem refute_exact {f : CNF Nat} {b : Bool} (done : refute f = some b) : b = true ↔ ¬ f.Satisfiable := by
  cases prior : attempt f with
  | none => exact ChoicePath.refute_exact (by simpa [refute,prior] using done)
  | some bit =>
    have eq : bit = b := by simpa [refute,prior] using done
    subst b
    exact attempt_exact prior

end CanonicalResidual.ProjectionWidth.ChoiceLeaf

#print axioms CanonicalResidual.ProjectionWidth.ChoiceLeaf.extend_one
#print axioms CanonicalResidual.ProjectionWidth.ChoiceLeaf.contract_exact
#print axioms CanonicalResidual.ProjectionWidth.ChoiceLeaf.refute_exact
