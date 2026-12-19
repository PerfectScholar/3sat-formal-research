import ResidualUnitBankAdaptiveSharedGateMajorityPocketBoundarySelectorNative
import ResidualPhaseRelativeBorderClauseRefutationNative

/-! Compile a wide disjunction through short consequences in a binary
context. A binary refutation under the falsifying pins checks the reverse
implication, so the short rows can act together without a single selector. -/
namespace CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.RelaxationClosure.MajorityPocket.Repair.Conflict.WidthGuard.PairCofactor.BoundaryCover

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.PinSummary.ExteriorScope.GuardImplicationTable (Oracle build precedes)
open ProjectionWidth ProjectionWidth.RelativeBorder
open BinarySubclause (Entails)
open Shortening (Lit Binary)

set_option maxHeartbeats 950000

def covers (p : Oracle × Clause Nat × Clause Nat) : Bool :=
  p.2.1.all fun l => precedes p.1 l l.negate || p.2.2.any (precedes p.1 l)

theorem covers_sound {f : CNF Nat} (thin : Binary f) {r d : Clause Nat}
    (yes : covers (build f,r,d) = true) : Entails (f ++ [r]) d := by
  intro a model
  obtain ⟨base,on⟩ : f.eval a = true ∧ r.eval a = true := by
    simpa [CNF.eval_append,CNF.eval_cons] using model
  obtain ⟨l,used,truth⟩ := (Clause.eval_eq_true_iff ..).mp on
  have entry := List.all_eq_true.mp yes l used
  rcases Bool.or_eq_true_iff.mp entry with impossible | witnessed
  · have no := (BinaryClauseMinimum.table_exact thin _ _).mp impossible a base truth
    exact (((BinaryClauseMinimum.negated_value a l).mp no) truth).elim
  · obtain ⟨t,ht,force⟩ := List.any_eq_true.mp witnessed
    exact (Clause.eval_eq_true_iff ..).mpr ⟨t,ht,(BinaryClauseMinimum.table_exact thin _ _).mp force a base truth⟩

theorem covers_iff {f : CNF Nat} (thin : Binary f) (r d : Clause Nat)
    (fails : BinaryClauseMinimum.Falsifiable f d) :
    covers (build f,r,d) = true ↔ Entails (f ++ [r]) d := by
  refine ⟨covers_sound thin,?_⟩
  intro necessary
  apply List.all_eq_true.mpr
  intro l used
  by_cases live : BinaryClauseMinimum.Model f [l]
  · have chosen := (BinaryClauseMinimum.force_one_of_row thin fails live).mp (fun a base on =>
      necessary a (by simp [CNF.eval_append,CNF.eval_cons,base,(Clause.eval_eq_true_iff ..).mpr ⟨l,used,on⟩]))
    obtain ⟨t,seen,edge⟩ := chosen
    exact Bool.or_eq_true_iff.mpr (.inr (List.any_eq_true.mpr ⟨t,seen,(BinaryClauseMinimum.table_exact thin _ _).mpr edge⟩))
  · have dead : BinaryClauseMinimum.Entails f l l.negate := Classical.byContradiction fun no =>
      live (BinaryClauseMinimum.literal_live.mpr no)
    exact Bool.or_eq_true_iff.mpr (.inl ((BinaryClauseMinimum.table_exact thin _ _).mpr dead))

def catalogue (names : List Nat) : CNF Nat := PairProjectionSupport.lists 3 (PairProjectionSupport.alphabet names)

theorem catalogue_exact (names : List Nat) (r : Clause Nat) : r ∈ catalogue names ↔
    r.length ≤ 3 ∧ ∀ l ∈ r,l.1 ∈ names := by
  simp [catalogue,PairProjectionSupport.mem_lists,PairProjectionSupport.mem_alphabet,List.subset_def]

def collect (o : Oracle) (pool : CNF Nat) (r : Clause Nat) : CNF Nat :=
  pool.filter fun d => covers (o,r,d)

private theorem relative_cover {f : CNF Nat} (thin : Binary f) (pool : CNF Nat) (r : Clause Nat) (a : Nat → Bool)
    (base : f.eval a = true) (source : r.eval a = true) : (collect (build f) pool r).eval a = true :=
  (CNF.eval_eq_true_iff ..).mpr fun d used => covers_sound thin (List.mem_filter.mp used).2 a
    (by simp [CNF.eval_append,CNF.eval_cons,base,source])

theorem catalogue_representation {f : CNF Nat} (thin : Binary f) (r : Clause Nat) (names : List Nat) :
    (∃ g : CNF Nat,(∀ d ∈ g,d.length ≤ 3 ∧ ∀ l ∈ d,l.1 ∈ names) ∧
      (∀ a : Nat → Bool,f.eval a = true → (g.eval a = true ↔ r.eval a = true))) ↔
    ∀ a : Nat → Bool,f.eval a = true → ((collect (build f) (catalogue names) r).eval a = true ↔ r.eval a = true) := by
  constructor
  · rintro ⟨g,scope,exact_⟩ a base
    refine ⟨?_,relative_cover thin _ r a base⟩
    intro accepted
    apply (exact_ a base).mp
    apply (CNF.eval_eq_true_iff ..).mpr
    intro d used
    by_cases fails : BinaryClauseMinimum.Falsifiable f d
    · have valid : Entails (f ++ [r]) d := by
        intro x good
        obtain ⟨left,right⟩ : f.eval x = true ∧ r.eval x = true := by
          simpa [CNF.eval_append,CNF.eval_cons] using good
        exact (CNF.eval_eq_true_iff ..).mp ((exact_ x left).mpr right) d used
      exact (CNF.eval_eq_true_iff ..).mp accepted d (List.mem_filter.mpr
        ⟨(catalogue_exact ..).mpr (scope d used),(covers_iff thin r d fails).mpr valid⟩)
    · by_contra rejected
      exact fails ((BinaryClauseMinimum.falsifiable_iff ..).mpr ⟨a,base,Bool.eq_false_iff.mpr rejected⟩)
  · intro exact_
    exact ⟨collect (build f) (catalogue names) r,fun d used => (catalogue_exact ..).mp (List.mem_filter.mp used).1,exact_⟩

def pins (r : Clause Nat) : Clause Nat := r.map Std.Sat.Literal.negate

def usable (p : Clause Nat × Clause Nat) : Bool :=
  let residual := CNF.restrictList [p.2] (pins p.1)
  !residual.isEmpty && BinaryCells.binary residual

def useful (o : Oracle) (pool : CNF Nat) (r : Clause Nat) : CNF Nat :=
  pool.filter fun d => covers (o,r,d) && usable (r,d)

private theorem restrict_subset {f g : CNF Nat} (included : f ⊆ g) (v : Nat) (b : Bool) :
    f.restrict v b ⊆ g.restrict v b := by
  intro c hc
  obtain ⟨r,hr,off,rfl⟩ := CNF.mem_restrict.mp hc
  exact CNF.mem_restrict.mpr ⟨r,included hr,off,rfl⟩

private theorem restrict_all_subset {f g : CNF Nat} (included : f ⊆ g) (ps : Clause Nat) :
    f.restrictList ps ⊆ g.restrictList ps := by
  induction ps generalizing f g with
  | nil => exact included
  | cons l ls ih =>
    rw [CNF.restrictList_cons,CNF.restrictList_cons]
    exact ih (restrict_subset included l.1 l.2)

theorem refutes_mono {f g : CNF Nat} (included : f ⊆ g) (ps : Clause Nat)
    (no : ClauseRefutation.refutes f ps = true) : ClauseRefutation.refutes g ps = true := by
  let left := ProjectionWidth.HornHull.binaryPart (f.restrictList ps)
  let right := ProjectionWidth.HornHull.binaryPart (g.restrictList ps)
  have sub : left ⊆ right := fun r hr => by
    obtain ⟨listed,small⟩ := List.mem_filter.mp hr
    exact List.mem_filter.mpr ⟨restrict_all_subset included ps listed,small⟩
  have lit : Binary left := fun r hr => of_decide_eq_true (List.mem_filter.mp hr).2
  have rit : Binary right := fun r hr => of_decide_eq_true (List.mem_filter.mp hr).2
  have off : ¬ left.Satisfiable := by
    rintro ⟨a,good⟩
    have trueSolve := (TwoSAT.solve_eq_true_iff _).mpr ⟨lit,a,good⟩
    change (!TwoSAT.solve left) = true at no
    simp [trueSolve] at no
  have noRight : ¬ right.Satisfiable := by
    rintro ⟨a,good⟩
    exact off ⟨a,(CNF.eval_eq_true_iff ..).mpr fun r hr => (CNF.eval_eq_true_iff ..).mp good r (sub hr)⟩
  change (!TwoSAT.solve right) = true
  cases h : TwoSAT.solve right
  · rfl
  · exact (noRight ((TwoSAT.solve_eq_true_iff _).mp h).2).elim

abbrev Frame := CNF Nat × Oracle × CNF Nat

def Frame.binary (p : Frame) := p.1
def Frame.oracle (p : Frame) := p.2.1
def Frame.pool (p : Frame) := p.2.2

def prepare (f : CNF Nat) : Frame :=
  let b := BinaryClauseMinimum.background f
  ⟨b,build b,catalogue f.distinctVars⟩

def certify (p : Frame × Clause Nat) : Bool :=
  ClauseRefutation.refutes (p.1.binary ++ useful p.1.oracle p.1.pool p.2) (pins p.2)

theorem certificate_from_subset {p : Frame × Clause Nat} {s : CNF Nat}
    (sub : s ⊆ useful p.1.oracle p.1.pool p.2)
    (yes : ClauseRefutation.refutes (p.1.binary ++ s) (pins p.2) = true) : certify p = true :=
  refutes_mono (fun _ h => (List.mem_append.mp h).elim (List.mem_append_left _) (fun used => List.mem_append_right _ (sub used)))
    _ yes

def replace (p : Frame × Clause Nat) : CNF Nat :=
  if p.2.length ≤ 3 then [p.2] else
    let h := useful p.1.oracle p.1.pool p.2
    if ClauseRefutation.refutes (p.1.binary ++ h) (pins p.2) then h else [p.2]

theorem replace_certified (p : Frame × Clause Nat) (long : 3 < p.2.length) (good : certify p = true) :
    replace p = useful p.1.oracle p.1.pool p.2 := by
  unfold certify at good
  simp [replace,Nat.not_le_of_lt long,good]

theorem replace_width (f : CNF Nat) (r : Clause Nat) (good : certify (prepare f,r) = true) :
    ∀ d ∈ replace (prepare f,r),d.length ≤ 3 := by
  intro d seen
  by_cases small : r.length ≤ 3
  · have same : d = r := by simpa [replace,small] using seen
    exact same ▸ small
  · have large : 3 < r.length := Nat.lt_of_not_ge small
    rw [replace_certified (prepare f,r) large good] at seen
    exact (catalogue_exact ..).mp (List.mem_filter.mp seen).1 |>.1

def rewrite (f : CNF Nat) : CNF Nat :=
  let frame := prepare f
  f.flatMap fun r => replace (frame,r)

private theorem replace_exact (f : CNF Nat) (r : Clause Nat) (a : Nat → Bool)
    (base : (BinaryClauseMinimum.background f).eval a = true) : (replace (prepare f,r)).eval a = true ↔ r.eval a = true := by
  unfold replace
  split
  · simp [CNF.eval_cons]
  · simp only
    split
    · rename_i yes
      constructor
      · intro held
        by_contra miss
        have model : ((prepare f).binary ++ useful (prepare f).oracle (prepare f).pool r).eval a = true := by
          rw [CNF.eval_append,Bool.and_eq_true]
          exact ⟨base,held⟩
        exact ClauseRefutation.refutes_sound yes model
          ((BinaryClauseMinimum.false_iff_fits a r).mp (Bool.eq_false_iff.mpr miss))
      · intro held
        have original : (BinaryClauseMinimum.background f ++ [r]).eval a = true := by simp [CNF.eval_append,CNF.eval_cons,base,held]
        exact (CNF.eval_eq_true_iff ..).mpr fun d used => covers_sound (BinaryClauseMinimum.background_thin f)
          (Bool.and_eq_true_iff.mp (List.mem_filter.mp used).2).1 a original
    · simp [CNF.eval_cons]

theorem rewrite_exact (f : CNF Nat) (a : Nat → Bool) : (rewrite f).eval a = true ↔ f.eval a = true := by
  let b := BinaryClauseMinimum.background f
  have old : b ⊆ f := fun _ hr => (List.mem_filter.mp hr).1
  have new : b ⊆ rewrite f := by
    intro r used
    have small := BinaryClauseMinimum.background_thin f r used
    exact List.mem_flatMap.mpr ⟨r,old used,by simp [replace,show r.length ≤ 3 by omega]⟩
  have restrict (g : CNF Nat) (sub : b ⊆ g) (yes : g.eval a = true) : b.eval a = true :=
    (CNF.eval_eq_true_iff ..).mpr fun r hr => (CNF.eval_eq_true_iff ..).mp yes r (sub hr)
  constructor
  · intro yes
    exact (CNF.eval_eq_true_iff ..).mpr fun r used => (replace_exact f r a (restrict _ new yes)).mp
      ((CNF.eval_eq_true_iff ..).mpr fun s hs => (CNF.eval_eq_true_iff ..).mp yes s (List.mem_flatMap.mpr ⟨r,used,hs⟩))
  · intro yes
    apply (CNF.eval_eq_true_iff ..).mpr
    intro s used
    obtain ⟨r,hr,hs⟩ := List.mem_flatMap.mp used
    exact (CNF.eval_eq_true_iff ..).mp ((replace_exact f r a (restrict _ old yes)).mpr
      ((CNF.eval_eq_true_iff ..).mp yes r hr)) s hs

theorem rewrite_sat (f : CNF Nat) : (rewrite f).Satisfiable ↔ f.Satisfiable := exists_congr (rewrite_exact f)

def run (p : List Nat × CNF Nat) : Option Bool :=
  (PairCofactor.run (rewrite (SparseClosure.close p))).orElse (fun _ => BoundarySelector.run p)

theorem run_exact {p : List Nat × CNF Nat} {b : Bool} (hit : run p = some b) : b = true ↔ p.2.Satisfiable :=
  BinaryTorsoPath.Mixed.orElse_sound
    (fun _ seen => (PairCofactor.run_exact seen).trans ((rewrite_sat _).trans (SparseClosure.close_sat p)))
    (fun _ seen => BoundarySelector.run_exact seen) hit

end CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.RelaxationClosure.MajorityPocket.Repair.Conflict.WidthGuard.PairCofactor.BoundaryCover
