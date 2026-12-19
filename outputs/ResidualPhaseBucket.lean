import ResidualPhaseJoin

/-! Exact projection of a shared visible name, followed by a finite interface table when it fits. -/
namespace CanonicalResidual.PhaseJoin.Bucket

open Cslib.Logic.PL
open TernaryTable (Sample samples assignment)

abbrev Query := Network × Nat

def factorNames (f : Factor) : List Nat := f.1.vars ++ f.2.flatMap CNF.vars

def names (net : Network) : List Nat := (net.flatMap factorNames).dedup

theorem mem_names {net : Network} {v : Nat} :
    v ∈ names net ↔ ∃ f ∈ net, v ∈ factorNames f := by
  simp [names,List.mem_flatMap]

theorem names_append (l r : Network) {v : Nat} :
    v ∈ names (l ++ r) ↔ v ∈ names l ∨ v ∈ names r := by
  simp only [mem_names,List.mem_append]
  constructor
  · rintro ⟨f,left | right,occurs⟩
    · exact .inl ⟨f,left,occurs⟩
    · exact .inr ⟨f,right,occurs⟩
  · rintro (⟨f,left,occurs⟩ | ⟨f,right,occurs⟩)
    · exact ⟨f,.inl left,occurs⟩
    · exact ⟨f,.inr right,occurs⟩

theorem evalFactor_congr {f : Factor} {a b : Nat → Bool}
    (same : ∀ v ∈ factorNames f, a v = b v) : evalFactor f a = evalFactor f b := by
  have frame : f.1.eval a = f.1.eval b := CNF.eval_congr fun v hv =>
    same v (List.mem_append_left _ hv)
  have branch (g : CNF Nat) (hg : g ∈ f.2) : g.eval a = g.eval b :=
    CNF.eval_congr fun v hv => same v (List.mem_append_right _ (List.mem_flatMap.mpr ⟨g,hg,hv⟩))
  have phases : f.2.any (fun g => g.eval a) = f.2.any (fun g => g.eval b) := by
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true]
    exact exists_congr fun g => and_congr_right fun hg => by rw [branch g hg]
  rw [evalFactor,evalFactor,frame,phases]

theorem eval_congr {net : Network} {a b : Nat → Bool}
    (same : ∀ v ∈ names net, a v = b v) : eval net a = eval net b := by
  apply Bool.eq_iff_iff.mpr
  simp only [eval,List.all_eq_true]
  exact forall_congr' fun f => forall_congr' fun hf => by
    rw [evalFactor_congr fun v hv => same v (mem_names.mpr ⟨f,hf,hv⟩)]

def touches (v : Nat) (f : Factor) : Bool := (factorNames f).contains v
def incident (q : Query) : Network := q.1.filter (touches q.2)
def untouched (q : Query) : Network := q.1.filter (fun f => !touches q.2 f)

def boundary (q : Query) : List Nat := (names (incident q)).filter fun v => v != q.2

theorem mem_boundary {q : Query} {v : Nat} :
    v ∈ boundary q ↔ v ∈ names (incident q) ∧ v ≠ q.2 := by
  simp [boundary]

private theorem names_filter {net : Network} {test : Factor → Bool} :
    names (net.filter test) ⊆ names net := by
  intro v hv
  obtain ⟨f,hf,occurs⟩ := mem_names.mp hv
  exact mem_names.mpr ⟨f,(List.mem_filter.mp hf).1,occurs⟩

theorem boundary_live {q : Query} {v : Nat} (active : v ∈ boundary q) : v ∈ names q.1 :=
  names_filter (mem_boundary.mp active).1

private theorem untouched_no_pivot (q : Query) : q.2 ∉ names (untouched q) := by
  intro hit
  obtain ⟨f,hf,occurs⟩ := mem_names.mp hit
  have off := (List.mem_filter.mp hf).2
  have on : touches q.2 f = true := List.contains_iff_mem.mpr occurs
  simp [on] at off

private theorem eval_split (q : Query) (a : Nat → Bool) :
    eval q.1 a = true ↔ eval (untouched q) a = true ∧ eval (incident q) a = true := by
  simp only [eval,List.all_eq_true]
  constructor
  · exact fun valid => ⟨fun f hf => valid f (List.mem_filter.mp hf).1,
      fun f hf => valid f (List.mem_filter.mp hf).1⟩
  · rintro ⟨old,hit⟩ f hf
    cases h : touches q.2 f
    · exact old _ (List.mem_filter.mpr ⟨hf,by simp [h]⟩)
    · exact hit _ (List.mem_filter.mpr ⟨hf,h⟩)

def projectBucket (q : Query) (a : Nat → Bool) : Bool :=
  eval (incident q) (Function.update a q.2 false) ||
  eval (incident q) (Function.update a q.2 true)

def project (q : Query) (a : Nat → Bool) : Bool :=
  eval (untouched q) a && projectBucket q a

theorem project_exact (q : Query) (a : Nat → Bool) :
    project q a = true ↔ ∃ bit : Bool, eval q.1 (Function.update a q.2 bit) = true := by
  have keep (bit : Bool) : eval (untouched q) (Function.update a q.2 bit) = eval (untouched q) a := by
    apply eval_congr
    intro v hv
    have off : v ≠ q.2 := fun same => untouched_no_pivot q (same ▸ hv)
    exact Function.update_of_ne off bit a
  have each (bit : Bool) :
      eval q.1 (Function.update a q.2 bit) = true ↔
        eval (untouched q) a = true ∧ eval (incident q) (Function.update a q.2 bit) = true := by
    rw [eval_split,keep]
  simp only [project,projectBucket,Bool.and_eq_true,Bool.or_eq_true,Bool.exists_bool,each]
  exact and_or_left

theorem projectBucket_congr {q : Query} {a b : Nat → Bool}
    (same : ∀ v ∈ boundary q, a v = b v) : projectBucket q a = projectBucket q b := by
  have agree (bit : Bool) : eval (incident q) (Function.update a q.2 bit) =
      eval (incident q) (Function.update b q.2 bit) := by
    apply eval_congr
    intro v hv
    by_cases atPivot : v = q.2
    · simp [atPivot]
    · simp only [Function.update_of_ne atPivot, same v (mem_boundary.mpr ⟨hv,atPivot⟩)]
  simp only [projectBucket,agree]

def rejected (k : Nat) (q : Query) : List Sample :=
  (samples k (boundary q)).filter fun s => !projectBucket q (assignment s)

def deny (vs : List Nat) (s : Sample) : Clause Nat :=
  vs.map fun v => (v,!(assignment s v))

def table (k : Nat) (q : Query) : CNF Nat := (rejected k q).map (deny (boundary q))

private theorem reject_mem {k : Nat} {q : Query} {s : Sample} :
    s ∈ rejected k q ↔ s ∈ samples k (boundary q) ∧ projectBucket q (assignment s) = false := by
  simp [rejected]

theorem deny_false (vs : List Nat) (s : Sample) (a : Nat → Bool) :
    (deny vs s).eval a = false ↔ ∀ v ∈ vs, a v = assignment s v := by
  constructor
  · intro missed v hv
    by_contra wrong
    have flip : a v = !(assignment s v) := by cases ax : a v <;> cases ys : assignment s v <;> simp_all
    have found : (deny vs s).eval a = true := (Clause.eval_eq_true_iff ..).mpr
      ⟨(v,!(assignment s v)),List.mem_map_of_mem hv,flip⟩
    exact Bool.false_ne_true (missed.symm.trans found)
  · intro agrees
    apply Bool.eq_false_iff.mpr
    rintro yes
    obtain ⟨l,hl,value⟩ := (Clause.eval_eq_true_iff ..).mp yes
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hl
    have hit := (agrees v hv).symm.trans value
    cases h : assignment s v <;> simp [h] at hit

theorem table_eval {k : Nat} {q : Query} (fits : (boundary q).length ≤ k) (a : Nat → Bool) :
    (table k q).eval a = true ↔ projectBucket q a = true := by
  constructor
  · intro ok
    apply Bool.eq_true_of_not_eq_false
    intro failure
    have unique : (boundary q).Nodup := (List.nodup_dedup _).filter _
    obtain ⟨s,seen,agrees⟩ := TernaryTable.samples_complete fits unique a
    have same := projectBucket_congr agrees
    have inTable : deny (boundary q) s ∈ table k q :=
      List.mem_map_of_mem (reject_mem.mpr ⟨seen,same.trans failure⟩)
    have passed := (CNF.eval_eq_true_iff ..).mp ok _ inTable
    have no := (deny_false ..).mpr (fun v hv => (agrees v hv).symm)
    exact Bool.false_ne_true (no.symm.trans passed)
  · intro ok
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r hr
    obtain ⟨s,inTable,rfl⟩ := List.mem_map.mp hr
    apply Bool.eq_true_of_not_eq_false
    intro failure
    have same := projectBucket_congr ((deny_false ..).mp failure)
    exact Bool.false_ne_true (((reject_mem.mp inTable).2).symm.trans (same.symm.trans ok))

theorem table_rows (k : Nat) (q : Query) : (table k q).length ≤ 2^k := by
  rw [table,List.length_map]
  exact (List.length_filter_le ..).trans (TernaryTable.samples_length k (boundary q))

theorem table_width {k : Nat} {q : Query} (fits : (boundary q).length ≤ k)
    {r : Clause Nat} (hr : r ∈ table k q) : r.length ≤ k := by
  obtain ⟨s,_,rfl⟩ := List.mem_map.mp hr
  simpa only [deny,List.length_map] using fits

theorem table_vars {k : Nat} {q : Query} : (table k q).vars ⊆ boundary q := by
  intro v hv
  obtain ⟨r,hr,b,hl⟩ := CNF.mem_vars.mp hv
  obtain ⟨s,_,rfl⟩ := List.mem_map.mp hr
  obtain ⟨x,hx,shape⟩ := List.mem_map.mp hl
  have eq : x = v := congrArg Prod.fst shape
  simpa only [eq] using hx

def summary (k : Nat) (q : Query) : Factor := (table k q,[[]])

def step (k : Nat) (q : Query) : Option Network :=
  if (boundary q).length ≤ k then some (untouched q ++ [summary k q]) else none

theorem step_spec {k : Nat} {q : Query} {out : Network} (found : step k q = some out) :
    (boundary q).length ≤ k ∧ out = untouched q ++ [summary k q] := by
  unfold step at found
  split at found
  · rename_i fits
    exact ⟨fits,(Option.some.inj found).symm⟩
  · contradiction

theorem step_exact {k : Nat} {q : Query} {out : Network} (found : step k q = some out) (a : Nat → Bool) :
    eval out a = true ↔ ∃ bit : Bool, eval q.1 (Function.update a q.2 bit) = true := by
  obtain ⟨fits,rfl⟩ := step_spec found
  rw [← project_exact,PhaseJoin.eval_append]
  simp only [eval,evalFactor,summary,List.all_cons,List.all_nil,List.any_cons,
    List.any_nil,CNF.eval_nil,Bool.true_or,Bool.and_true,Bool.and_eq_true,project,table_eval fits]

theorem summary_names {k : Nat} {q : Query} : factorNames (summary k q) ⊆ boundary q := by
  simpa [summary,factorNames,CNF.vars] using (table_vars (k := k) (q := q))

theorem step_names {k : Nat} {q : Query} {out : Network} (found : step k q = some out)
    {v : Nat} (hv : v ∈ names out) : v ∈ names q.1 ∧ v ≠ q.2 := by
  obtain ⟨_,rfl⟩ := step_spec found
  rcases (names_append _ _).mp hv with old | new
  · exact ⟨names_filter old,fun same => untouched_no_pivot q (same ▸ old)⟩
  · obtain ⟨f,entry,active⟩ := mem_names.mp new
    obtain rfl := List.mem_singleton.mp entry
    obtain ⟨hit,off⟩ := mem_boundary.mp (summary_names active)
    exact ⟨names_filter hit,off⟩

end CanonicalResidual.PhaseJoin.Bucket

#print axioms CanonicalResidual.PhaseJoin.Bucket.project_exact
#print axioms CanonicalResidual.PhaseJoin.Bucket.step_exact
#print axioms CanonicalResidual.PhaseJoin.Bucket.step_names
