import ResidualBinaryFramePrivateCover
import ResidualScopeGuardPrivateNative

/-! Eliminate private binary-frame variables before testing what the affine board already entails. -/
namespace CanonicalResidual.BinaryFrameMonomials.SharedProjection

open Cslib.Logic.PL Cslib.Complexity
open AffineAbsorption (State affineImplies_exact)
open AffineBinaryAbsorption (binary)
open PhaseJoin.AffineClauseVolume (Satisfiable)
open GuardedCoreProjection (Projects Agree)
open PinSummary.ExteriorScope

def interface (s : State) : List Nat := s.2.distinctVars.filter (XORSAT.labels s.1).contains

theorem mem_interface (s : State) (v : Nat) : v ∈ interface s ↔ v ∈ s.2.vars ∧ v ∈ XORSAT.labels s.1 := by
  simp only [interface,List.mem_filter,List.contains_iff_mem,CNF.mem_distinctVars]

def clauseCheck (o : GuardImplicationTable.Oracle) (r : Clause Nat) : Bool :=
  if r.isEmpty then o.1 else
    let l := r.headD (0,false)
    GuardImplicationTable.precedes o l.negate (r.tail.headD l)

private theorem eval_negate_true (a : Nat → Bool) (l : Literal Nat) :
    Literal.eval a l.negate = true ↔ l.eval a = false := by
  rcases l with ⟨v,b⟩
  cases b <;> cases h : a v <;> simp [Literal.eval,Std.Sat.Literal.negate,h]

private theorem check_pair_exact {f : CNF Nat} (narrow : ∀ c ∈ f, c.length ≤ 2) (l r : Literal Nat) :
    GuardImplicationTable.precedes (GuardImplicationTable.build f) l.negate r = true ↔
      ∀ a, f.eval a = true → Clause.eval a [l,r] = true := by
  rw [GuardImplicationTable.precedes_exact narrow]
  simp only [GuardAnchorOrder.Precedes, eval_negate_true, Clause.eval_cons, Clause.eval_nil, Bool.or_false]
  constructor
  · intro forced a model
    cases bit : l.eval a
    · exact forced a model bit
    · rfl
  · intro implied a model off
    have h := implied a model
    rw [off,Bool.false_or] at h
    exact h

theorem clauseCheck_exact {f : CNF Nat} (narrow : ∀ c ∈ f, c.length ≤ 2) (r : Clause Nat)
    (short : r.length ≤ 2) : clauseCheck (GuardImplicationTable.build f) r = true ↔
      ∀ a, f.eval a = true → r.eval a = true := by
  rcases r with _ | ⟨l,_ | ⟨k,tail⟩⟩
  · change GuardImplicationTable.conflict f (GuardImplicationTable.collect (GuardImplicationTable.graph f)) = true ↔ _
    rw [GuardImplicationTable.conflict_exact narrow]
    simp [CNF.Satisfiable,Clause.eval_nil]
  · have eq : ∀ a : Nat → Bool, Clause.eval a [l,l] = Clause.eval a [l] := by
      intro a
      simp [Clause.eval_cons]
    simpa only [clauseCheck,List.isEmpty_cons,Bool.false_eq_true,ite_false,List.headD_cons,
      List.tail_cons,List.headD_nil,eq] using check_pair_exact narrow l l
  · have nil : tail = [] := by simpa using short
    subst tail
    exact check_pair_exact narrow l k

def project (s : State) : CNF Nat :=
  let table := GuardImplicationTable.build s.2
  (BinaryCoreSummary.catalog (interface s)).filter (clauseCheck table)

theorem project_eq_summary {s : State} (narrow : ∀ r ∈ s.2, r.length ≤ 2) :
    project s = GuardPrivate.summary s.2 (interface s) := by
  apply List.filter_congr
  intro r inCatalog
  have short := ((BinaryCoreSummary.catalog_spec _ _).mp inCatalog).1
  exact Bool.eq_iff_iff.mpr ((clauseCheck_exact narrow r short).trans (GuardPrivate.rejects_exact narrow r).symm)

theorem project_length (s : State) : (project s).length ≤ 1 + 2 * (interface s).length + 4 * (interface s).length ^ 2 := by
  unfold project
  rw [← BinaryCoreSummary.catalog_length]
  exact List.length_filter_le _ _

theorem project_row {s : State} {r : Clause Nat} (listed : r ∈ project s) :
    r.length ≤ 2 ∧ ∀ l ∈ r, l.1 ∈ interface s :=
  (BinaryCoreSummary.catalog_spec _ _).mp (List.mem_filter.mp listed).1

theorem project_exact {s : State} (narrow : ∀ r ∈ s.2, r.length ≤ 2) (a : Nat → Bool) :
    (project s).eval a = true ↔ ∃ b, s.2.eval b = true ∧ Agree (XORSAT.labels s.1) b a := by
  rw [project_eq_summary narrow, GuardPrivate.summary_exact narrow (fun _ h => ((mem_interface s _).mp h).1)]
  unfold Projects
  constructor
  · rintro ⟨w,model,agrees⟩
    let b (v : Nat) := if v ∈ s.2.vars then w v else a v
    refine ⟨b,?_,?_⟩
    · rwa [CNF.eval_congr (fun v hv => show b v = w v from ite_eq_left hv)]
    · intro v hv
      by_cases reads : v ∈ s.2.vars
      · exact (ite_eq_left reads).trans (agrees v ((mem_interface s v).mpr ⟨reads,hv⟩))
      · exact ite_eq_right reads
  · rintro ⟨b,model,agrees⟩
    exact ⟨b,model,fun v hv => agrees v ((mem_interface s v).mp hv).2⟩

def trim (s : State) : State := (s.1,AffineAbsorption.retain (s.1,project s))

theorem trim_exact {s : State} (narrow : ∀ r ∈ s.2, r.length ≤ 2) {a : Nat → Bool} (model : s.1.Holds a) :
    (trim s).2.eval a = true ↔ ∃ b, s.2.eval b = true ∧ Agree (XORSAT.labels s.1) b a :=
  (AffineAbsorption.retain_exact (s.1,project s) a model).trans (project_exact narrow a)

theorem trim_width (s : State) : ∀ r ∈ (trim s).2, r.length ≤ 2 := by
  intro r used
  exact (project_row (List.mem_filter.mp used).1).1

private theorem affine_preserved {es : XORSAT.System} {a b : Nat → Bool}
    (agrees : Agree (XORSAT.labels es) b a) (model : es.Holds a) : es.Holds b := by
  intro r hr
  have same : r.vars.map b = r.vars.map a := List.map_inj_left.mpr fun v hv =>
    agrees v (XORSAT.mem_labels.mpr ⟨r,hr,hv⟩)
  simpa only [AffineEquation.Holds,same] using model r hr

theorem trim_sat {s : State} (narrow : ∀ r ∈ s.2, r.length ≤ 2) : Satisfiable (trim s) ↔ Satisfiable s := by
  constructor
  · rintro ⟨a,affine,ordinary⟩
    obtain ⟨b,live,agrees⟩ := (trim_exact narrow affine).mp ordinary
    exact ⟨b,affine_preserved agrees affine,live⟩
  · rintro ⟨a,affine,ordinary⟩
    exact ⟨a,affine,(trim_exact narrow affine).mpr ⟨a,ordinary,fun _ _ => rfl⟩⟩

theorem trim_empty_iff {s : State} (narrow : ∀ r ∈ s.2, r.length ≤ 2) : (trim s).2 = [] ↔
    ∀ a, s.1.Holds a → ∃ b, s.2.eval b = true ∧ Agree (XORSAT.labels s.1) b a := by
  constructor
  · intro empty a model
    apply (trim_exact narrow model).mp
    simp [empty]
  · intro extension
    apply List.filter_eq_nil_iff.mpr
    intro r used
    have follows : ConsequenceClosure.affineImplies s.1 r = true := (affineImplies_exact _ _).mpr fun a model =>
      (CNF.eval_eq_true_iff ..).mp ((project_exact narrow a).mpr (extension a model)) r used
    simp [follows]

theorem uniform_cover_extends {s : State} (privateModel : (PrivateCover.privateFrame s).Satisfiable) :
    ∀ a, s.1.Holds a → ∃ b, s.2.eval b = true ∧ Agree (XORSAT.labels s.1) b a := by
  rintro a _
  obtain ⟨w,model⟩ := privateModel
  let b (v : Nat) := if v ∈ XORSAT.labels s.1 then a v else w v
  refine ⟨b,(CNF.eval_eq_true_iff ..).mpr ?_,fun v hv => ite_eq_left hv⟩
  intro r hr
  have listed : PrivateCover.privateRow (XORSAT.labels s.1) r ∈ PrivateCover.privateFrame s := List.mem_map_of_mem hr
  obtain ⟨l,hl,hit⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp model _ listed)
  obtain ⟨inRow,privateLit⟩ := List.mem_filter.mp hl
  have off : l.1 ∉ XORSAT.labels s.1 := by simpa using privateLit
  exact (Clause.eval_eq_true_iff ..).mpr ⟨l,inRow,(ite_eq_right off).trans hit⟩

def solveTrimmed (limit : Nat) (s : State) : Option Bool :=
  if s.2.isEmpty then some (XORSAT.solve s.1) else Rolling.solve limit s

def solve (limit : Nat) (s : State) : Option Bool :=
  if s.2.all binary then solveTrimmed limit (trim s) else none

theorem solve_exact {limit : Nat} {s : State} {b : Bool} (found : solve limit s = some b) :
    b = true ↔ Satisfiable s := by
  by_cases width : s.2.all binary = true
  · have narrow : ∀ r ∈ s.2, r.length ≤ 2 := fun r hr =>
      decide_eq_true_eq.mp (List.all_eq_true.mp width r hr)
    rw [← trim_sat narrow]
    have test : solveTrimmed limit (trim s) = some b := by simpa [solve,width] using found
    by_cases empty : (trim s).2 = []
    · have noRows : (trim s).2.isEmpty = true := by rw [empty]; rfl
      have eq : XORSAT.solve s.1 = b := by
        rw [solveTrimmed,ite_eq_left noRows] at test
        exact Option.some.inj test
      have ordinary : ∀ a : Nat → Bool, (trim s).2.eval a = true := by simp [empty]
      rw [← eq,XORSAT.solve_eq_true_iff]
      exact exists_congr fun a => (and_iff_left (ordinary a)).symm
    · have nonempty : (trim s).2.isEmpty = false := by cases h : (trim s).2 <;> simp_all
      exact Rolling.solve_exact (by simpa only [solveTrimmed,nonempty,Bool.false_eq_true,ite_false] using test)
  · simp [solve,width] at found

theorem solves_of_all_extend {s : State} (narrow : ∀ r ∈ s.2, r.length ≤ 2) (limit : Nat)
    (extension : ∀ a, s.1.Holds a → ∃ b, s.2.eval b = true ∧ Agree (XORSAT.labels s.1) b a) :
    solve limit s = some (XORSAT.solve s.1) := by
  have check : s.2.all binary = true := List.all_eq_true.mpr fun _ hr => decide_eq_true (narrow _ hr)
  have empty := (trim_empty_iff narrow).mpr extension
  have noRows : (trim s).2.isEmpty = true := by rw [empty]; rfl
  rw [solve,ite_eq_left check,solveTrimmed,ite_eq_left noRows]
  rfl

def decideCNF (fallbackCap : Nat) (f : CNF Nat) : Option Bool :=
  match solve f.length (AffineAbsorption.reduce (f,[])) with
  | some b => some b
  | none => PrivateCover.decideCNF fallbackCap f

theorem decideCNF_exact {fallbackCap : Nat} {f : CNF Nat} {b : Bool}
    (found : decideCNF fallbackCap f = some b) : b = true ↔ f.Satisfiable := by
  cases next : solve f.length (AffineAbsorption.reduce (f,[])) with
  | none => exact PrivateCover.decideCNF_exact (by simpa [decideCNF,next] using found)
  | some c =>
    have eq : c = b := by simpa [decideCNF,next] using found
    subst b
    exact (solve_exact next).trans (by
      simpa [Satisfiable] using (AffineAbsorption.reduce_context (f,[]) [] (by
        intro v hv
        simp [CNF.mem_vars] at hv)))

theorem decideCNF_retains {fallbackCap : Nat} {f : CNF Nat} {b : Bool}
    (old : PrivateCover.decideCNF fallbackCap f = some b) : decideCNF fallbackCap f = some b := by
  cases next : solve f.length (AffineAbsorption.reduce (f,[])) with
  | none => simp [decideCNF,next,old]
  | some c =>
    have found : decideCNF fallbackCap f = some c := by simp [decideCNF,next]
    have same := (decideCNF_exact found).trans (PrivateCover.decideCNF_exact old).symm
    rw [found,Bool.eq_iff_iff.mpr same]

end CanonicalResidual.BinaryFrameMonomials.SharedProjection
