import ResidualUnitBankAdaptiveSharedGateMajorityPocketSparseClosureNative
import ResidualBinaryClauseMinimumNative
import ResidualBinarySubclause

/-! Recover ternary width by using an existing exterior variable as a selector.
Each conditioned binary context is prepared once for all wide rows. -/
namespace CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.RelaxationClosure.MajorityPocket.Repair.Conflict.WidthGuard.PairCofactor.BoundarySelector

open Cslib.Logic.PL Cslib.Complexity
open BoundaryStates (MajorityClosed PairTests Fits extendFromPairTests)
open BinarySubclause (Entails CanFalsify canFalsify_iff_not_entails)
open BinaryClauseMinimum (emit Relative Falsifiable falsifiable_iff negated_value double_negate
  discard_exact trim_relative trim_minimum)
open CanonicalResidual.PinSummary.ExteriorScope.GuardImplicationTable (Oracle build)
open AffineSignalProjection.Dependence.ExteriorPeel.Relative.MixedSummary.SupportColour.CliquePeel.Entry (short)
open Shortening (Lit Binary)

set_option maxHeartbeats 970000

private theorem clause_misses {r : Clause Nat} {a : Nat → Bool} (no : r.eval a = false) {l : Lit} (used : l ∈ r) :
    a l.1 ≠ l.2 := by
  intro yes
  exact Bool.false_ne_true (no.symm.trans ((Clause.eval_eq_true_iff ..).mpr ⟨l,used,yes⟩))

theorem closed_has_small_clause (f : CNF Nat) (r : Clause Nat)
    (closed : MajorityClosed (fun a => (f ++ [r]).eval a = true)) :
    ∃ s : Clause Nat,s.length ≤ 2 ∧ s ⊆ r ∧ Relative f r s := by
  have existsSmall : ∃ s : Clause Nat,s.length ≤ 2 ∧ s ⊆ r ∧ Entails (f ++ [r]) s := by
    classical
    by_contra impossible
    let pins := r.map Std.Sat.Literal.negate
    have tests : PairTests (fun a => (f ++ [r]).eval a = true) pins := by
      intro check small inside
      let s := check.map Std.Sat.Literal.negate
      have sub : s ⊆ r := by
        intro l hl
        obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hl
        obtain ⟨q,hq,rfl⟩ := List.mem_map.mp (inside p hp)
        simpa only [double_negate] using hq
      have notEntailed : ¬ Entails (f ++ [r]) s := fun hit => impossible ⟨s,by simpa [s] using small,sub,hit⟩
      obtain ⟨a,yes,miss⟩ := (canFalsify_iff_not_entails _ _).mpr notEntailed
      refine ⟨a,yes,fun l hl => ?_⟩
      by_contra off
      exact clause_misses miss (List.mem_map_of_mem hl) ((negated_value a l).mpr off)
    obtain ⟨a,yes,pinsHold⟩ := extendFromPairTests _ closed pins tests
    obtain ⟨l,hl,on⟩ := (Clause.eval_eq_true_iff ..).mp
      ((CNF.eval_eq_true_iff ..).mp yes r (List.mem_append_right _ (by simp)))
    exact ((negated_value a l).mp (pinsHold _ (List.mem_map_of_mem hl))) on
  obtain ⟨s,cap,sub,entails⟩ := existsSmall
  refine ⟨s,cap,sub,fun a base => ⟨?_,?_⟩⟩
  · intro truth
    exact entails a (by simp [CNF.eval_append,CNF.eval_cons,base,truth])
  · intro yes
    obtain ⟨l,hl,on⟩ := (Clause.eval_eq_true_iff ..).mp yes
    exact (Clause.eval_eq_true_iff ..).mpr ⟨l,sub hl,on⟩

private theorem emit_exact {f : CNF Nat} (thin : Binary f) (r : Clause Nat) (a : Nat → Bool)
    (base : f.eval a = true) : (emit (build f) r).eval a = true ↔ r.eval a = true := by
  by_cases small : short r = true
  · simp [emit,small,CNF.eval_cons]
  · by_cases drop : BinaryClauseMinimum.discard (build f,r) = true
    · have yes : r.eval a = true := by
        by_contra no
        exact (discard_exact thin r).mp drop ((falsifiable_iff ..).mpr ⟨a,base,Bool.eq_false_iff.mpr no⟩)
      simp [emit,small,drop,yes]
    · simpa [emit,small,drop,CNF.eval_cons] using (trim_relative thin r a base)

theorem binary_emit_iff {f : CNF Nat} (thin : Binary f) (r : Clause Nat) :
    Binary (emit (build f) r) ↔ MajorityClosed (fun a => (f ++ [r]).eval a = true) := by
  constructor
  · intro bounded a b c ha hb hc
    have same (x : Nat → Bool) : (f ++ emit (build f) r).eval x = true ↔ (f ++ [r]).eval x = true := by
      simp only [CNF.eval_append,CNF.eval_cons,CNF.eval_nil,Bool.and_true,Bool.and_eq_true]
      exact and_congr_right (emit_exact thin r x)
    have width : Binary (f ++ emit (build f) r) := fun _ used => (List.mem_append.mp used).elim (thin _) (bounded _)
    exact (same _).mp (BinaryCoreSummary.widthTwo_majority _ width a b c
      ((same _).mpr ha) ((same _).mpr hb) ((same _).mpr hc))
  · intro closed q used
    by_cases shortRow : short r = true
    · have eq : q = r := by simpa [emit,shortRow] using used
      subst q
      simpa [short] using shortRow
    · by_cases dropped : BinaryClauseMinimum.discard (build f,r) = true
      · simp [emit,shortRow,dropped] at used
      · have yes : Falsifiable f r := Classical.byContradiction fun no => dropped ((discard_exact thin r).mpr no)
        obtain ⟨s,cap,_,same⟩ := closed_has_small_clause f r closed
        have eq : q = BinaryClauseMinimum.trim (build f) r := by simpa [emit,shortRow,dropped] using used
        subst q
        exact (trim_minimum thin yes same).trans cap

theorem binary_emit_of_projected {f : CNF Nat} (thin : Binary f) (r : Clause Nat) (g : CNF Nat)
    (names : List Nat) (small : Binary g)
    (represented : ∀ a : Nat → Bool,GuardedCoreProjection.Projects g names a ↔ (f ++ [r]).eval a = true) :
    Binary (emit (build f) r) := by
  apply (binary_emit_iff thin r).mpr
  intro x y z hx hy hz
  exact (represented _).mp (BinaryCoreSummary.projected_majority g names small x y z
    ((represented _).mpr hx) ((represented _).mpr hy) ((represented _).mpr hz))

abbrev View := Nat × Oracle × Oracle

def prepare (f : CNF Nat) (v : Nat) : View := (v,build (f.restrict v false),build (f.restrict v true))

def branch (p : View × Clause Nat) (b : Bool) : CNF Nat :=
  (CNF.restrict [p.2] p.1.1 b).flatMap (emit (if b then p.1.2.2 else p.1.2.1))

private theorem restrict_binary {f : CNF Nat} (thin : Binary f) (v : Nat) (b : Bool) : Binary (f.restrict v b) := by
  intro r hr
  obtain ⟨old,used,_,rfl⟩ := CNF.mem_restrict.mp hr
  exact (List.length_filter_le ..).trans (thin old used)

private theorem branch_raw (f : CNF Nat) (r : Clause Nat) (v : Nat) (b : Bool) :
    branch (prepare f v,r) b = (CNF.restrict [r] v b).flatMap (emit (build (f.restrict v b))) := by
  cases b <;> rfl

private theorem one_clause (r : Clause Nat) (v : Nat) (b : Bool) :
    CNF.restrict [r] v b = [] ∨ ∃ s,CNF.restrict [r] v b = [s] := by
  have size := CNF.length_restrict_le ([r] : CNF Nat) v b
  have one : (CNF.restrict [r] v b).length = 0 ∨ (CNF.restrict [r] v b).length = 1 := by
    simp only [List.length_singleton] at size
    omega
  exact one.imp List.length_eq_zero_iff.mp List.length_eq_one_iff.mp

theorem branch_exact {f : CNF Nat} (thin : Binary f) (r : Clause Nat) (v : Nat) (b : Bool) (a : Nat → Bool)
    (base : (f.restrict v b).eval a = true) :
    (branch (prepare f v,r) b).eval a = true ↔ (CNF.restrict [r] v b).eval a = true := by
  rw [branch_raw]
  rcases one_clause r v b with empty | ⟨s,one⟩
  · simp [empty]
  · rw [one]
    simpa [CNF.eval_cons] using (emit_exact (restrict_binary thin v b) s a base)

theorem branch_binary_iff {f : CNF Nat} (thin : Binary f) (r : Clause Nat) (v : Nat) (b : Bool) :
    Binary (branch (prepare f v,r) b) ↔
      MajorityClosed (fun a => (f.restrict v b ++ CNF.restrict [r] v b).eval a = true) := by
  rw [branch_raw]
  rcases one_clause r v b with empty | ⟨s,one⟩
  · rw [empty,List.append_nil,List.flatMap_nil]
    exact iff_of_true (fun _ h => (List.not_mem_nil h).elim)
      (BinaryCoreSummary.widthTwo_majority _ (restrict_binary thin v b))
  · rw [one]
    simpa only [List.flatMap_cons,List.flatMap_nil,List.append_nil] using (binary_emit_iff (restrict_binary thin v b) s)

def allowed (p : View × Clause Nat) : Bool := BinaryCells.binary (branch p false) && BinaryCells.binary (branch p true)

theorem allowed_exact {f : CNF Nat} (thin : Binary f) (r : Clause Nat) (v : Nat) :
    allowed (prepare f v,r) = true ↔ ∀ b : Bool,
      MajorityClosed (fun a => (f.restrict v b ++ CNF.restrict [r] v b).eval a = true) := by
  rw [allowed,Bool.and_eq_true,BinaryCells.binary_iff,BinaryCells.binary_iff]
  change (Binary (branch (prepare f v,r) false) ∧ Binary (branch (prepare f v,r) true)) ↔ _
  rw [branch_binary_iff thin,branch_binary_iff thin]
  exact ⟨fun h b => by cases b; exact h.1; exact h.2,fun h => ⟨h false,h true⟩⟩

def wrap (p : View × Clause Nat) (b : Bool) : CNF Nat := (branch p b).map ((p.1.1,!b)::·)
def splice (p : View × Clause Nat) : CNF Nat := wrap p false ++ wrap p true

private theorem wrap_exact (p : View × Clause Nat) (b : Bool) (a : Nat → Bool) :
    (wrap p b).eval a = true ↔ a p.1.1 = b → (branch p b).eval a = true := by
  by_cases matchBit : a p.1.1 = b
  · simp [wrap,CNF.eval_eq_true_iff,Clause.eval_cons,Literal.eval,matchBit]
  · have yes : a p.1.1 = !b := by cases b <;> cases e : a p.1.1 <;> simp_all
    simp [wrap,CNF.eval_eq_true_iff,Clause.eval_cons,Literal.eval,yes]

theorem splice_exact {f : CNF Nat} (thin : Binary f) (r : Clause Nat) (v : Nat) (a : Nat → Bool)
    (base : f.eval a = true) : (splice (prepare f v,r)).eval a = true ↔ r.eval a = true := by
  cases bit : a v <;> simp only [splice,CNF.eval_append,Bool.and_eq_true,wrap_exact,prepare,bit,Bool.false_eq_true,
    Bool.true_eq_false,false_implies,true_implies,and_true,true_and]
  all_goals
    have fixed : Function.update a v (a v) = a := Function.update_eq_self _ _
    have base' : (f.restrict v (a v)).eval a = true := by rwa [CNF.eval_restrict,fixed]
    have equivalence := branch_exact thin r v (a v) a base'
    rw [CNF.eval_restrict,fixed,CNF.eval_cons,CNF.eval_nil,Bool.and_true,bit] at equivalence
    exact equivalence

theorem splice_width {p : View × Clause Nat} (yes : allowed p = true) :
    ∀ r ∈ splice p,r.length ≤ 3 := by
  obtain ⟨lo,hi⟩ := Bool.and_eq_true_iff.mp yes
  intro r used
  have fits {b : Bool} (small : BinaryCells.binary (branch p b) = true) (listed : r ∈ wrap p b) : r.length ≤ 3 := by
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp listed
    have n := (BinaryCells.binary_iff _).mp small s hs
    simp only [List.length_cons]
    omega
  exact (List.mem_append.mp used).elim (fits lo) (fits hi)

def views (f : CNF Nat) : List View := f.distinctVars.map (prepare (BinaryClauseMinimum.background f))
def pick (p : List View × Clause Nat) : Option View := p.1.find? fun t => allowed (t,p.2)

theorem pick_exact (f : CNF Nat) (r : Clause Nat) : (pick (views f,r)).isSome = true ↔ ∃ v ∈ f.vars,
    ∀ b : Bool, MajorityClosed (fun a => ((BinaryClauseMinimum.background f).restrict v b ++ CNF.restrict [r] v b).eval a = true) := by
  have small := BinaryClauseMinimum.background_thin f
  constructor
  · intro found
    cases result : pick (views f,r) with
    | none => simp [result] at found
    | some t =>
      obtain ⟨v,used,rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some result)
      have good := List.find?_some (p := fun t => allowed (t,r)) result
      exact ⟨v,CNF.mem_distinctVars.mp used,(allowed_exact small r v).mp good⟩
  · rintro ⟨v,used,closed⟩
    have here : prepare (BinaryClauseMinimum.background f) v ∈ views f :=
      List.mem_map_of_mem (CNF.mem_distinctVars.mpr used)
    have good := (allowed_exact small r v).mpr closed
    cases result : pick (views f,r) with
    | some t => rfl
    | none => exact (List.find?_eq_none.mp result _ here good).elim

def replace (p : List View × Clause Nat) : CNF Nat :=
  if p.2.length ≤ 3 then [p.2] else (pick p).elim [p.2] (fun t => splice (t,p.2))

def rewrite (f : CNF Nat) : CNF Nat := f.flatMap fun r => replace (views f,r)

private theorem branch_count (p : View × Clause Nat) (b : Bool) : (branch p b).length ≤ 1 := by
  unfold branch
  rcases one_clause p.2 p.1.1 b with empty | ⟨s,one⟩
  · simp [empty]
  · rw [one,List.flatMap_cons,List.flatMap_nil,List.append_nil]
    rcases BinaryClauseMinimum.emit_shape (if b then p.1.2.2 else p.1.2.1) s with gone | ⟨t,one,_⟩
    · simp [gone]
    · simp [one]

theorem rewrite_count (f : CNF Nat) : (rewrite f).length ≤ 2 * f.length := by
  have single (r : Clause Nat) : (replace (views f,r)).length ≤ 2 := by
    unfold replace
    split
    · simp
    · cases seen : pick (views f,r) with
      | none => simp
      | some t =>
        have lo := branch_count (t,r) false
        have hi := branch_count (t,r) true
        simp only [Option.elim_some,splice,wrap,List.length_append,List.length_map]
        omega
  have all (rs : CNF Nat) : (rs.flatMap (fun r => replace (views f,r))).length ≤ 2 * rs.length := by
    induction rs with
    | nil => simp
    | cons r rs ih =>
      have len := single r
      simp only [List.flatMap_cons,List.length_append,List.length_cons]
      omega
  exact all f

private theorem known_subset (f : CNF Nat) : BinaryClauseMinimum.background f ⊆ rewrite f := by
  intro r used
  obtain ⟨listed,_⟩ := List.mem_filter.mp used
  have small := BinaryClauseMinimum.background_thin f r used
  exact List.mem_flatMap.mpr ⟨r,listed,by simp [replace,show r.length ≤ 3 by omega]⟩

private theorem replace_exact (f : CNF Nat) (r : Clause Nat) (a : Nat → Bool)
    (base : (BinaryClauseMinimum.background f).eval a = true) :
    (replace (views f,r)).eval a = true ↔ r.eval a = true := by
  unfold replace
  split
  · simp [CNF.eval_cons]
  · cases seen : pick (views f,r) with
    | none => simp [CNF.eval_cons]
    | some t =>
      obtain ⟨v,_,rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some seen)
      exact splice_exact (BinaryClauseMinimum.background_thin f) r v a base

theorem rewrite_exact (f : CNF Nat) (a : Nat → Bool) : (rewrite f).eval a = true ↔ f.eval a = true := by
  have restrict (g : CNF Nat) (sub : BinaryClauseMinimum.background f ⊆ g) (yes : g.eval a = true) :
      (BinaryClauseMinimum.background f).eval a = true :=
    (CNF.eval_eq_true_iff ..).mpr fun r hr => (CNF.eval_eq_true_iff ..).mp yes r (sub hr)
  constructor
  · intro yes
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r used
    apply (replace_exact f r a (restrict _ (known_subset f) yes)).mp
    exact (CNF.eval_eq_true_iff ..).mpr fun s hs => (CNF.eval_eq_true_iff ..).mp yes s (List.mem_flatMap.mpr ⟨r,used,hs⟩)
  · intro yes
    apply (CNF.eval_eq_true_iff ..).mpr
    intro s used
    obtain ⟨r,hr,hs⟩ := List.mem_flatMap.mp used
    have b := restrict f (fun _ q => (List.mem_filter.mp q).1) yes
    exact (CNF.eval_eq_true_iff ..).mp ((replace_exact f r a b).mpr ((CNF.eval_eq_true_iff ..).mp yes r hr)) s hs

theorem rewrite_sat (f : CNF Nat) : (rewrite f).Satisfiable ↔ f.Satisfiable := exists_congr (rewrite_exact f)

def run (p : List Nat × CNF Nat) : Option Bool := PairCofactor.run (rewrite (SparseClosure.close p))

theorem run_exact {p : List Nat × CNF Nat} {b : Bool} (result : run p = some b) : b = true ↔ p.2.Satisfiable :=
  (PairCofactor.run_exact result).trans ((rewrite_sat _).trans (SparseClosure.close_sat p))

def answer (p : CNF Nat × Pair) : Option Bool :=
  (run ([],cofactor p.1 p.2)).orElse (fun _ => SparseClosure.answer p)

theorem answer_exact {p : CNF Nat × Pair} {b : Bool} (hit : answer p = some b) :
    b = true ↔ (cofactor p.1 p.2).Satisfiable :=
  BinaryTorsoPath.Mixed.orElse_sound (fun _ returned => run_exact returned)
    (fun _ returned => SparseClosure.answer_exact returned) hit

end CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.RelaxationClosure.MajorityPocket.Repair.Conflict.WidthGuard.PairCofactor.BoundarySelector
