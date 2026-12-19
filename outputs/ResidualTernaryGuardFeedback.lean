import ResidualTernarySharedGuardNative

/-! Share binary consequences of two pinned closures without taking a product over guards. -/
namespace CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair.Shared.Elimination.Boundary.SharedGuard.Learning

open Cslib.Logic.PL Cslib.Complexity
open SemanticJointPivot (Binary)
open Feedback.Pairwise (train train_holds train_binary)
open BinaryFrameMonomials.SharedProjection.SelectorConflicts (legalize_exact)

def pin (s : State) (v : Nat) (p : Bool) : State := ([(v,p)] :: s.1,s.2)

theorem pin_exact (s : State) (v : Nat) (p : Bool) (a : Assignment) :
    Holds (pin s v p) a ↔ Holds s a ∧ a v = p := by
  simp only [pin,Holds,CNF.eval_cons,Clause.eval_cons,Clause.eval_nil,Bool.or_false,Bool.and_eq_true,
    Literal.eval,beq_iff_eq]
  tauto

theorem pin_checked {s : State} (valid : CheckedInput s) (v : Nat) (p : Bool) : CheckedInput (pin s v p) := by
  refine ⟨?_,valid.2⟩
  intro r hr
  rcases List.mem_cons.mp hr with rfl | old
  · simp
  · exact valid.1 r old

def closed (s : State) (v : Nat) (p : Bool) : Form := train (pin s v p)

theorem closed_sound {s : State} (valid : CheckedInput s) {a : Assignment} (model : Holds s a)
    {v : Nat} {p : Bool} (value : a v = p) : (closed s v p).eval a = true :=
  ((train_holds _ (pin_checked valid v p) a).mpr ((pin_exact s v p a).mpr ⟨model,value⟩)).1

abbrev Arm := Form × Bool
abbrev Report := Arm × Arm
abbrev Reports := List Report
abbrev Plan := (Form × Names) × List Block

def armResult (s : State) (v : Nat) (p : Bool) : Arm :=
  let g := closed s v p
  (g,!TwoSAT.solve g)

def report (s : State) (v : Nat) : Report := (armResult s v false,armResult s v true)

def support (d : Arm) (r : Clause Nat) : Bool := d.2 || d.1.contains r

def agrees (d : Report) (r : Clause Nat) : Bool := support d.1 r && support d.2 r

theorem arm_sound {s : State} (valid : CheckedInput s) {a : Assignment} (model : Holds s a)
    {v : Nat} {p : Bool} (value : a v = p) {r : Clause Nat} (yes : support (armResult s v p) r = true) :
    r.eval a = true := by
  have live := closed_sound valid model value
  have sat : TwoSAT.solve (closed s v p) = true := (TwoSAT.solve_eq_true_iff_mem _).mpr
    (mem_TwoSAT.mpr ⟨train_binary _,a,live⟩)
  have used : r ∈ closed s v p := by simpa [support,armResult,sat] using yes
  exact (CNF.eval_eq_true_iff ..).mp live r used

theorem report_sound {s : State} (valid : CheckedInput s) {a : Assignment} (model : Holds s a)
    {v : Nat} {r : Clause Nat} (yes : agrees (report s v) r = true) : r.eval a = true := by
  have hit : support (armResult s v false) r = true ∧ support (armResult s v true) r = true :=
    Bool.and_eq_true_iff.mp yes
  cases p : a v
  · exact arm_sound valid model p hit.1
  · exact arm_sound valid model p hit.2

def scan (vs : Names) (s : State) : Reports := vs.map (report s)

theorem scan_budget (vs : Names) (s : State) : (scan vs s).length = vs.length := List.length_map _

def collect (d : Form × (Form × Reports)) : Form :=
  d.1.filter fun r => d.2.1.contains r || d.2.2.any (agrees · r)

def cycle (t : Plan) (g : Form) : Form := collect (t.1.1,g,scan t.1.2 (g,t.2))

def plan (s : State) : Plan := ((BinaryCoreSummary.catalog (guards s),guards s),s.2)

def initial (s : State) : Form := (plan s).1.1.filter s.1.contains

def rounds (s : State) (n : Nat) : Form := (cycle (plan s))^[n] (initial s)

def close (s : State) : Form := rounds s (plan s).1.1.length

theorem catalog_budget (s : State) :
    (plan s).1.1.length = 1 + 2*(guards s).length + 4*(guards s).length^2 :=
  BinaryCoreSummary.catalog_length _

private theorem initial_mem {s : State} (base : Binary s.1) {r : Clause Nat} :
    r ∈ initial s ↔ r ∈ s.1 := by
  constructor
  · intro h
    exact List.contains_iff_mem.mp (List.mem_filter.mp h).2
  · intro h
    refine List.mem_filter.mpr ⟨(BinaryCoreSummary.catalog_spec (guards s) _).mpr
      ⟨base _ h,?_⟩,List.contains_iff_mem.mpr h⟩
    intro l hl
    exact List.mem_dedup.mpr (List.mem_append_left _ (CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨r,h,l.2,hl⟩)))

private theorem cycle_grows (t : Plan) {g : Form} (sub : g.Sublist t.1.1) :
    g.Sublist (cycle t g) := by
  apply List.sublist_filter_iff.mpr
  refine ⟨g,sub,(List.filter_eq_self.mpr ?_).symm⟩
  intro r hr
  exact Bool.or_eq_true_iff.mpr (.inl (List.contains_iff_mem.mpr hr))

private theorem cycle_sublist (t : Plan) (g : Form) : (cycle t g).Sublist t.1.1 := List.filter_sublist

theorem rounds_sublist (s : State) (n : Nat) : (rounds s n).Sublist (plan s).1.1 := by
  cases n with
  | zero => exact List.filter_sublist
  | succ n =>
    change ((cycle (plan s))^[n+1] (initial s)).Sublist _
    rw [Function.iterate_succ_apply']
    exact cycle_sublist _ _

theorem rounds_binary (s : State) (n : Nat) : Binary (rounds s n) :=
  fun r hr => ((BinaryCoreSummary.catalog_spec _ r).mp ((rounds_sublist s n).subset hr)).1

theorem rounds_mono (s : State) {n m : Nat} (le : n ≤ m) : (rounds s n).Sublist (rounds s m) := by
  induction le with
  | refl => exact List.Sublist.refl _
  | @step j _ ih =>
    apply ih.trans
    change (rounds s j).Sublist ((cycle (plan s))^[j+1] (initial s))
    rw [Function.iterate_succ_apply']
    exact cycle_grows _ (rounds_sublist s j)

private theorem cycle_fixed_after (t : Plan) (n : Nat) (g : Form) (sub : g.Sublist t.1.1)
    (fuel : t.1.1.length ≤ g.length + n) : cycle t ((cycle t)^[n] g) = (cycle t)^[n] g := by
  induction n generalizing g with
  | zero =>
    change cycle t g = g
    have grows := cycle_grows t sub
    have bound := (cycle_sublist t g).length_le
    exact (grows.eq_of_length (by have := grows.length_le; omega)).symm
  | succ n ih =>
    by_cases fixed : cycle t g = g
    · rwa [Function.iterate_fixed fixed]
    · have grows := cycle_grows t sub
      have more : g.length < (cycle t g).length := by
        by_contra! same
        exact fixed (grows.eq_of_length (Nat.le_antisymm grows.length_le same)).symm
      rw [Function.iterate_succ_apply]
      exact ih _ (cycle_sublist _ _) (by omega)

theorem close_fixed (s : State) : cycle (plan s) (close s) = close s :=
  cycle_fixed_after (plan s) _ (initial s) List.filter_sublist (Nat.le_add_left ..)

theorem cycle_exact {s : State} {g : Form} (valid : CheckedInput (g,s.2)) (sub : g.Sublist (plan s).1.1)
    (a : Assignment) : Holds (cycle (plan s) g,s.2) a ↔ Holds (g,s.2) a := by
  constructor
  · rintro ⟨now,bank⟩
    refine ⟨(CNF.eval_eq_true_iff ..).mpr ?_,bank⟩
    intro r hr
    exact (CNF.eval_eq_true_iff ..).mp now r ((cycle_grows _ sub).subset hr)
  · rintro all
    refine ⟨(CNF.eval_eq_true_iff ..).mpr ?_,all.2⟩
    intro r hr
    have why : g.contains r = true ∨ (scan (guards s) (g,s.2)).any (agrees · r) = true :=
      Bool.or_eq_true_iff.mp (List.mem_filter.mp hr).2
    rcases why with old | learn
    · exact (CNF.eval_eq_true_iff ..).mp all.1 r (List.contains_iff_mem.mp old)
    · obtain ⟨d,hd,ok⟩ := List.any_eq_true.mp learn
      obtain ⟨v,_,rfl⟩ := List.mem_map.mp hd
      exact report_sound valid all ok

theorem rounds_exact {s : State} (valid : CheckedInput s) (n : Nat) (a : Assignment) :
    Holds (rounds s n,s.2) a ↔ Holds s a := by
  induction n with
  | zero =>
    change Holds (initial s,s.2) a ↔ Holds s a
    simp only [Holds,CNF.eval_eq_true_iff,initial_mem valid.1]
  | succ n ih =>
    change Holds ((cycle (plan s))^[n+1] (initial s),s.2) a ↔ _
    rw [Function.iterate_succ_apply']
    exact (cycle_exact ⟨rounds_binary s n,valid.2⟩ (rounds_sublist s n) a).trans ih

theorem close_learns {s : State} {r : Clause Nat} (inside : r ∈ (plan s).1.1) {v : Nat}
    (seen : v ∈ guards s) (both : agrees (report (close s,s.2) v) r = true) : r ∈ close s := by
  rw [← close_fixed s]
  apply List.mem_filter.mpr
  exact ⟨inside,Bool.or_eq_true_iff.mpr (.inr (List.any_eq_true.mpr ⟨_,List.mem_map_of_mem seen,both⟩))⟩

theorem first_learns {s : State} {r : Clause Nat} (inside : r ∈ (plan s).1.1) {v : Nat}
    (seen : v ∈ guards s) (both : agrees (report (initial s,s.2) v) r = true) : r ∈ rounds s 1 := by
  change r ∈ cycle (plan s) (initial s)
  exact List.mem_filter.mpr ⟨inside,Bool.or_eq_true_iff.mpr (.inr
    (List.any_eq_true.mpr ⟨_,List.mem_map_of_mem seen,both⟩))⟩

theorem forced_literal {s : State} (valid : CheckedInput s) {v : Nat} (seen : v ∈ guards s) (p : Bool)
    (dead : TwoSAT.solve (closed (close s,s.2) v (!p)) = false) : [(v,p)] ∈ close s := by
  have checked : CheckedInput ((close s,s.2) : State) := ⟨rounds_binary s _,valid.2⟩
  have unit : [(v,p)] ∈ (pin (close s,s.2) v p).1 := List.mem_cons_self
  have retains : [(v,p)] ∈ closed (close s,s.2) v p :=
    Feedback.Pairwise.train_includes _ (pin_checked checked v p).1 unit
  have inside : [(v,p)] ∈ (plan s).1.1 := (BinaryCoreSummary.catalog_spec _ _).mpr
    ⟨by simp,by simpa using seen⟩
  apply close_learns inside seen
  cases p
  · have off : TwoSAT.solve (closed (close s,s.2) v true) = false := dead
    simp [report,agrees,support,armResult,off,retains]
  · have off : TwoSAT.solve (closed (close s,s.2) v false) = false := dead
    simp [report,agrees,support,armResult,off,retains]

def learned (s : State) : State := (close s,s.2)

theorem learned_exact {s : State} (valid : CheckedInput s) (a : Assignment) :
    Holds (learned s) a ↔ Holds s a := rounds_exact valid _ a

theorem learned_checked {s : State} (valid : CheckedInput s) : CheckedInput (learned s) :=
  ⟨rounds_binary _ _,valid.2⟩

def finish (s : State) : Option Bool :=
  if TwoSAT.solve s.1 then (pick s).map solveBlock else some false

theorem finish_exact {s : State} (valid : CheckedInput s) {b : Bool} (ok : finish s = some b) :
    b = true ↔ ∃ a, Holds s a := by
  cases sat : TwoSAT.solve s.1
  · have value : b = false := by simpa [finish,sat,eq_comm] using ok
    simp only [value,Bool.false_eq_true,false_iff]
    rintro ⟨a,yes⟩
    have live := (TwoSAT.solve_eq_true_iff_mem _).mpr (mem_TwoSAT.mpr ⟨valid.1,a,yes.1⟩)
    simp [sat] at live
  · cases h : pick s with
    | none => simp [finish,sat,h] at ok
    | some g =>
      have eq : solveBlock g = b := by simpa [finish,sat,h] using ok
      exact (eq ▸ pick_exact valid h)

def attempt (f : Form) : Option Bool := finish (learned (prepare f))

theorem attempt_exact (f : Form) {b : Bool} (ok : attempt f = some b) :
    b = true ↔ f ∈ ThreeSAT := by
  have valid : CheckedInput (prepare f) := load_checked _
  exact (finish_exact (learned_checked valid) ok).trans
    ((exists_congr (learned_exact valid)).trans
      ((exists_congr (prepare_exact f)).trans (legalize_exact f)))

def decideCNF (k cap : Nat) (f : Form) : Option Bool :=
  (attempt f).orElse fun _ => SharedGuard.decideCNF k cap f

theorem decideCNF_exact (k cap : Nat) (f : Form) {b : Bool} (ok : decideCNF k cap f = some b) :
    b = true ↔ f ∈ ThreeSAT := by
  cases h : attempt f with
  | none => exact SharedGuard.decideCNF_exact k cap f (by simpa [decideCNF,h] using ok)
  | some c =>
    have eq : c = b := by simpa [decideCNF,h] using ok
    exact (eq ▸ attempt_exact f h)

theorem decides_fallback (k cap : Nat) (f : Form) {b : Bool}
    (ok : SharedGuard.decideCNF k cap f = some b) : decideCNF k cap f = some b := by
  cases h : attempt f with
  | none => simpa [decideCNF,h] using ok
  | some c =>
    have eq : c = b := Bool.eq_iff_iff.mpr ((attempt_exact f h).trans (SharedGuard.decideCNF_exact k cap f ok).symm)
    simp [decideCNF,h,eq]

end CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair.Shared.Elimination.Boundary.SharedGuard.Learning
