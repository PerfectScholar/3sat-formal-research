import ResidualGuardedParityDelayedSyndromeCNFBoundaryJoin
import ResidualTernaryTable

/-! Enumerate only fresh clause names before projecting a partial model to the next interface. -/
namespace CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.Frontier

open Cslib.Logic.PL
open Cofactor (Assignment)
open GuardedCoreProjection (interface mem_interface)
open TernaryTable (Sample Table assignment samples)

def project (names : List Nat) (a : Assignment) : Sample := names.filter a

def Exact (left right : CNF Nat) (states : Table) : Prop :=
  ∀ s, s ∈ states ↔ ∃ a : Assignment, left.eval a = true ∧ project (interface left right) a = s

def fresh (left : CNF Nat) (row : Clause Nat) : List Nat :=
  ((row.map Prod.fst).filter fun v => !left.vars.contains v).dedup

def read (left : CNF Nat) (old extra : Sample) : Assignment :=
  fun v => if v ∈ left.vars then assignment old v else assignment extra v

def advanceWith (k : Nat) (left : CNF Nat) (row : Clause Nat) (right : CNF Nat) (states : Table) : Table :=
  let newNames := fresh left row
  let live := interface (left ++ [row]) right
  (states.flatMap fun old => (samples k newNames).flatMap fun extra =>
    let a := read left old extra
    if row.eval a then [project live a] else []).dedup

def advance (left : CNF Nat) (row : Clause Nat) (right : CNF Nat) (states : Table) : Table :=
  advanceWith (fresh left row).length left row right states

private theorem samples_full {names : List Nat} {k : Nat} (enough : names.length ≤ k) :
    samples k names = samples names.length names := by
  induction names generalizing k with
  | nil => cases k <;> rfl
  | cons v rest ih =>
    cases k with
    | zero => simp at enough
    | succ k =>
      simp only [List.length_cons,samples]
      rw [ih (Nat.le_of_succ_le_succ enough)]

theorem advanceWith_eq (k : Nat) (left : CNF Nat) (row : Clause Nat) (right : CNF Nat) (states : Table)
    (enough : (fresh left row).length ≤ k) : advanceWith k left row right states = advance left row right states := by
  simp only [advance,advanceWith,samples_full enough]

theorem project_agrees {names : List Nat} {v : Nat} (live : v ∈ names) (a : Assignment) :
    assignment (project names a) v = a v := by
  apply Bool.eq_iff_iff.mpr
  simp [assignment,project,live]

private theorem mem_fresh {left : CNF Nat} {row : Clause Nat} {v : Nat} :
    v ∈ fresh left row ↔ v ∈ row.map Prod.fst ∧ v ∉ left.vars := by
  simp [fresh,List.mem_filter]

private theorem row_var_in {f : CNF Nat} {row : Clause Nat} (hr : row ∈ f)
    {v : Nat} (hv : v ∈ row.map Prod.fst) : v ∈ f.vars := by
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hv
  exact CNF.mem_vars.mpr ⟨row,hr,l.2,hl⟩

private theorem row_congr {row : Clause Nat} {a b : Assignment}
    (same : ∀ v ∈ row.map Prod.fst, a v = b v) : row.eval a = row.eval b := by
  apply Bool.eq_iff_iff.mpr
  simp only [Clause.eval_eq_true_iff]
  exact exists_congr fun l => and_congr_right fun hl => by
    rw [same l.1 (List.mem_map_of_mem hl)]

private theorem read_agrees {left : CNF Nat} {row : Clause Nat} {right : CNF Nat}
    {old extra : Sample} {a : Assignment} (prior : old = project (interface left (row :: right)) a)
    (new : ∀ v ∈ fresh left row, assignment extra v = a v)
    {v : Nat} (needed : v ∈ CNF.vars (row :: right))
    (fromRow : v ∉ left.vars → v ∈ row.map Prod.fst) : read left old extra v = a v := by
  by_cases was : v ∈ left.vars
  · have live := (mem_interface left (row :: right) v).mpr ⟨was,needed⟩
    simpa only [read,ite_eq_left was,prior] using project_agrees live a
  · simpa only [read,ite_eq_right was] using new v (mem_fresh.mpr ⟨fromRow was,was⟩)

private theorem read_row {left : CNF Nat} {row : Clause Nat} {right : CNF Nat}
    {old extra : Sample} {a : Assignment} (prior : old = project (interface left (row :: right)) a)
    (new : ∀ v ∈ fresh left row, assignment extra v = a v) :
    row.eval (read left old extra) = row.eval a :=
  row_congr fun _ hv => read_agrees prior new (row_var_in List.mem_cons_self hv) (fun _ => hv)

private theorem read_project {left : CNF Nat} {row : Clause Nat} {right : CNF Nat}
    {old extra : Sample} {a : Assignment} (prior : old = project (interface left (row :: right)) a)
    (new : ∀ v ∈ fresh left row, assignment extra v = a v) :
    project (interface (left ++ [row]) right) (read left old extra) =
      project (interface (left ++ [row]) right) a := by
  apply List.filter_congr
  intro v hv
  obtain ⟨used,still⟩ := (mem_interface _ _ v).mp hv
  obtain ⟨tail,ht,b,hl⟩ := CNF.mem_vars.mp still
  apply read_agrees prior new (CNF.mem_vars.mpr ⟨tail,List.mem_cons_of_mem _ ht,b,hl⟩)
  intro freshName
  obtain ⟨c,hc,k,hit⟩ := CNF.mem_vars.mp used
  rcases List.mem_append.mp hc with onLeft | onRow
  · exact False.elim (freshName (CNF.mem_vars.mpr ⟨c,onLeft,k,hit⟩))
  · obtain rfl := List.mem_singleton.mp onRow
    exact List.mem_map_of_mem (f := Prod.fst) hit

private theorem advance_entry {left : CNF Nat} {row : Clause Nat} {right : CNF Nat}
    {states : Table} {s : Sample} :
    s ∈ advance left row right states ↔
      ∃ old ∈ states, ∃ extra ∈ samples (fresh left row).length (fresh left row),
        row.eval (read left old extra) = true ∧
          project (interface (left ++ [row]) right) (read left old extra) = s := by
  simp only [advance,advanceWith,List.mem_dedup,List.mem_flatMap]
  apply exists_congr
  intro old
  apply and_congr_right
  intro _
  apply exists_congr
  intro extra
  apply and_congr_right
  intro _
  cases row.eval (read left old extra) <;> simp [eq_comm]

theorem advance_exact {left : CNF Nat} {row : Clause Nat} {right : CNF Nat} {states : Table}
    (prior : Exact left (row :: right) states) :
    Exact (left ++ [row]) right (advance left row right states) := by
  intro s
  rw [advance_entry]
  constructor
  · rintro ⟨old,inTable,extra,_,rowOk,result⟩
    obtain ⟨env,prefixOk,oldBits⟩ := (prior old).mp inTable
    let a := GuardedCoreProjection.merge left (assignment extra) env
    have state : old = project (interface left (row :: right)) a := by
      rw [← oldBits]
      apply List.filter_congr
      intro v hv
      have used := ((mem_interface _ _ v).mp hv).1
      simp [a,GuardedCoreProjection.merge,used]
    have extraAgrees : ∀ v ∈ fresh left row, assignment extra v = a v := by
      intro v hv
      simp [a,GuardedCoreProjection.merge,(mem_fresh.mp hv).2]
    refine ⟨a,?_,(read_project state extraAgrees).symm.trans result⟩
    have nextOk : row.eval a = true := (read_row state extraAgrees).symm.trans rowOk
    simp [CNF.eval_append,a,GuardedCoreProjection.merge_core,prefixOk,nextOk]
  · rintro ⟨a,model,result⟩
    have sat : left.eval a = true ∧ row.eval a = true := by
      simpa [CNF.eval_append] using model
    let old := project (interface left (row :: right)) a
    obtain ⟨extra,inSamples,extraAgrees⟩ := TernaryTable.samples_complete (vs := fresh left row)
      le_rfl (List.nodup_dedup _) a
    exact ⟨old,(prior old).mpr ⟨a,sat.1,rfl⟩,extra,inSamples,
      (read_row rfl extraAgrees).trans sat.2,(read_project rfl extraAgrees).trans result⟩

def run (left : CNF Nat) (states : Table) : CNF Nat → Table
  | [] => states
  | row :: rest => run (left ++ [row]) (advance left row rest states) rest

theorem run_exact (left right : CNF Nat) (states : Table) (prior : Exact left right states) :
    Exact (left ++ right) [] (run left states right) := by
  induction right generalizing left states with
  | nil => simpa only [List.append_nil,run] using prior
  | cons row rest ih =>
    simpa only [run,List.append_assoc,List.singleton_append] using
      ih (left ++ [row]) (advance left row rest states) (advance_exact prior)

def decideCNF (f : CNF Nat) : Bool := !(run [] [[]] f).isEmpty

theorem decideCNF_exact (f : CNF Nat) : decideCNF f = true ↔ f.Satisfiable := by
  have init : Exact [] f [[]] := by
    intro s
    simp [interface,project,CNF.vars]
  have done : Exact f [] (run [] [[]] f) := by simpa using run_exact [] f [[]] init
  constructor
  · intro h
    have nonempty : run [] [[]] f ≠ [] := by simpa [decideCNF] using h
    obtain ⟨s,hs⟩ := List.exists_mem_of_ne_nil _ nonempty
    obtain ⟨a,sat,_⟩ := (done s).mp hs
    exact ⟨a,sat⟩
  · rintro ⟨a,sat⟩
    have used := (done _).mpr ⟨a,sat,rfl⟩
    have nonempty : run [] [[]] f ≠ [] := by
      intro h
      simp [h] at used
    simpa [decideCNF] using nonempty

theorem decideCNF_eq_components (f : CNF Nat) :
    decideCNF f = acceptsComponentRows (encode f).1 (encode f).2 :=
  Bool.eq_iff_iff.mpr ((decideCNF_exact f).trans (encoded_checker_exact f).symm)

private theorem project_mem_samples (names : List Nat) (a : Assignment) :
    project names a ∈ samples names.length names := by
  induction names with
  | nil => simp [project,samples]
  | cons v tail ih =>
    simp only [List.length_cons,samples,List.mem_flatMap]
    refine ⟨project tail a,ih,?_⟩
    cases b : a v <;> simp [project,b]

theorem advance_length (left : CNF Nat) (row : Clause Nat) (right : CNF Nat) (states : Table) :
    (advance left row right states).length ≤ 2^(interface (left ++ [row]) right).length := by
  let names := interface (left ++ [row]) right
  have nodup : (advance left row right states).Nodup := List.nodup_dedup _
  refine (nodup.length_le_of_subset (l₂ := samples names.length names) ?_).trans
    (TernaryTable.samples_length names.length names)
  intro s hs
  obtain ⟨old,_,extra,_,_,result⟩ := advance_entry.mp hs
  rw [← result]
  exact project_mem_samples names (read left old extra)

theorem advance_projected {left : CNF Nat} {row : Clause Nat} {right : CNF Nat} {states : Table}
    {s : Sample} (used : s ∈ advance left row right states) :
    s.Sublist (interface (left ++ [row]) right) := by
  obtain ⟨_,_,_,_,_,rfl⟩ := advance_entry.mp used
  exact List.filter_sublist

theorem fresh_length_le (left : CNF Nat) (row : Clause Nat) : (fresh left row).length ≤ row.length := by
  unfold fresh
  exact (List.dedup_sublist _).length_le.trans ((List.length_filter_le _ _).trans_eq (List.length_map _))

def checks (left : CNF Nat) (states : Table) : CNF Nat → Nat
  | [] => 0
  | row :: rest =>
    states.length * (samples (fresh left row).length (fresh left row)).length +
      checks (left ++ [row]) (advance left row rest states) rest

def width (left : CNF Nat) : CNF Nat → Nat
  | [] => 0
  | row :: rest => max (interface left (row :: rest)).length (width (left ++ [row]) rest)

theorem interface_le_width (left right : CNF Nat) : (interface left right).length ≤ width left right := by
  cases right with
  | nil => simp [interface,CNF.vars,width]
  | cons row rest => exact le_max_left ..

theorem checks_le {left right : CNF Nat} {states : Table} {w : Nat}
    (ternary : ∀ c ∈ right, c.length ≤ 3) (bound : width left right ≤ w)
    (sizes : states.length ≤ 2^(interface left right).length) :
    checks left states right ≤ right.length * (8 * 2^w) := by
  induction right generalizing left states with
  | nil => simp [checks]
  | cons row rest ih =>
    have live : (interface left (row :: rest)).length ≤ w := (le_max_left ..).trans bound
    have tailWidth : width (left ++ [row]) rest ≤ w := (le_max_right ..).trans bound
    have small := (fresh_length_le left row).trans (ternary row List.mem_cons_self)
    have localCount := (TernaryTable.samples_length (fresh left row).length (fresh left row)).trans
      (Nat.pow_le_pow_right (by decide : 0 < 2) small)
    have startCount := sizes.trans (Nat.pow_le_pow_right (by decide : 0 < 2) live)
    have tailCount := ih (left := left ++ [row]) (states := advance left row rest states)
      (fun c hc => ternary c (List.mem_cons_of_mem _ hc)) tailWidth (advance_length ..)
    rw [checks,List.length_cons,Nat.succ_mul,Nat.add_comm (rest.length * _)]
    exact Nat.add_le_add (by simpa only [Nat.mul_comm (2^w) 8] using Nat.mul_le_mul startCount localCount) tailCount

theorem initial_checks_le (f : CNF Nat) (w : Nat) (ternary : ∀ c ∈ f, c.length ≤ 3)
    (bound : width [] f ≤ w) : checks [] [[]] f ≤ f.length * (8 * 2^w) := by
  exact checks_le ternary bound (by simp [interface,CNF.vars])

end CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.Frontier

#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.Frontier.decideCNF_exact
#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.Frontier.initial_checks_le
