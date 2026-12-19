import ResidualChoicePairTerminal
import ResidualHornOrientationNative

/-! Use the truth table of all clauses on the same at-most-three names
to shorten each clause to an entailed inclusion-minimal subclause. -/
namespace CanonicalResidual.SameScopeTrim

open Cslib.Logic.PL Cslib.Complexity
open scoped List

abbrev Lit := Literal Nat
abbrev Names := List Nat
abbrev Words := List (List Bool)
abbrev Table := Names × Words

def scope (r : Clause Nat) : Names := r.map Prod.fst

def equalScope (a b : Clause Nat) : Bool :=
  (scope a).all (scope b).contains && (scope b).all (scope a).contains

theorem equalScope_exact {a b : Clause Nat} : equalScope a b = true ↔
    ∀ v, v ∈ scope a ↔ v ∈ scope b := by
  simp only [equalScope,Bool.and_eq_true,List.all_eq_true,List.contains_iff_mem]
  exact ⟨fun h v => ⟨h.1 v,h.2 v⟩,fun h => ⟨fun v => (h v).mp,fun v => (h v).mpr⟩⟩

def group (f : CNF Nat) (r : Clause Nat) : CNF Nat := f.filter (equalScope r)

theorem group_self {f : CNF Nat} {r : Clause Nat} (hr : r ∈ f) : r ∈ group f r :=
  List.mem_filter.mpr ⟨hr,equalScope_exact.mpr (fun _ => Iff.rfl)⟩

theorem groups_same {f : CNF Nat} {r s : Clause Nat} (eq : equalScope r s = true) :
    group f r = group f s := by
  apply List.filter_congr
  intro c _
  apply Bool.eq_iff_iff.mpr
  rw [equalScope_exact,equalScope_exact]
  exact ⟨fun h v => ((equalScope_exact.mp eq) v).symm.trans (h v),
    fun h v => ((equalScope_exact.mp eq) v).trans (h v)⟩

def words : Words :=
  [[false,false,false],[false,false,true],[false,true,false],[false,true,true],
    [true,false,false],[true,false,true],[true,true,false],[true,true,true]]

def value (ns : Names) (w : List Bool) (v : Nat) : Bool := (w[ns.idxOf v]?).getD false

theorem words_complete (ns : Names) (small : ns.length ≤ 3) (a : Nat → Bool) :
    ∃ w ∈ words, ∀ v ∈ ns, value ns w v = a v := by
  let w := [a (ns.getD 0 0),a (ns.getD 1 0),a (ns.getD 2 0)]
  refine ⟨w,?_,?_⟩
  · dsimp only [w]
    cases a (ns.getD 0 0) <;> cases a (ns.getD 1 0) <;>
      cases a (ns.getD 2 0) <;> simp [words]
  · intro v hv
    have slot := List.getElem?_idxOf hv
    have fetch : ns.getD (ns.idxOf v) 0 = v := by simp [List.getD_eq_getElem?_getD,slot]
    have index := List.idxOf_lt_length_iff.mpr hv
    have one : ns.idxOf v = 0 ∨ ns.idxOf v = 1 ∨ ns.idxOf v = 2 := by omega
    rcases one with h | h | h <;> simp [value,w,h] <;> simpa [h] using congrArg a fetch

def table (f : CNF Nat) (r : Clause Nat) : Table :=
  let ns := scope r
  (ns,words.filter fun w => (group f r).eval (value ns w))

def consequence (t : Table) (c : Clause Nat) : Bool :=
  t.2.all fun w => c.eval (value t.1 w)

private theorem evalRow_congr {a b : Nat → Bool} {r : Clause Nat}
    (same : ∀ v ∈ scope r, a v = b v) : r.eval a = r.eval b := by
  apply Bool.eq_iff_iff.mpr
  rw [Clause.eval_eq_true_iff,Clause.eval_eq_true_iff]
  refine exists_congr fun l => and_congr_right fun hl => ?_
  rw [same _ (List.mem_map_of_mem hl)]

theorem consequence_exact (f : CNF Nat) {r c : Clause Nat} (small : r.length ≤ 3)
    (visible : scope c ⊆ scope r) :
    consequence (table f r) c = true ↔
      ∀ a : Nat → Bool, (group f r).eval a = true → c.eval a = true := by
  constructor
  · intro checked a model
    obtain ⟨w,found,agree⟩ := words_complete (scope r) (by simpa [scope] using small) a
    have matchScope : ∀ v ∈ (group f r).vars, value (scope r) w v = a v := by
      intro v hv
      obtain ⟨row,used,b,lit⟩ := CNF.mem_vars.mp hv
      have matchRow := equalScope_exact.mp (List.mem_filter.mp used).2
      exact agree v ((matchRow v).mpr (List.mem_map_of_mem lit))
    have kept : w ∈ (table f r).2 :=
      List.mem_filter.mpr ⟨found,(CNF.eval_congr matchScope).trans model⟩
    have yes := List.all_eq_true.mp checked w kept
    exact (evalRow_congr (fun v hv => agree v (visible hv))).symm.trans yes
  · intro correct
    apply List.all_eq_true.mpr
    intro w used
    exact correct _ (List.mem_filter.mp used).2

def drop (r : Clause Nat) (l : Lit) : Clause Nat := r.filter (· != l)

def tryDrop (t : Table) (r : Clause Nat) (l : Lit) : Clause Nat :=
  if consequence t (drop r l) then drop r l else r

def sweep (t : Table) : Nat → Clause Nat → Clause Nat → Clause Nat
  | 0, _, curr => curr
  | _+1, [], curr => curr
  | k+1, l :: todo, curr => sweep t k todo (tryDrop t curr l)

private theorem drop_sublist (r : Clause Nat) (l : Lit) : drop r l <+ r := List.filter_sublist

private theorem tryDrop_sublist (t : Table) (r : Clause Nat) (l : Lit) : tryDrop t r l <+ r := by
  unfold tryDrop; split
  · exact drop_sublist ..
  · exact List.Sublist.refl _

theorem sweep_sublist (t : Table) (k : Nat) (todo curr : Clause Nat) :
    sweep t k todo curr <+ curr := by
  induction k generalizing todo curr with
  | zero => exact List.Sublist.refl _
  | succ k ih =>
    cases todo with
    | nil => exact List.Sublist.refl _
    | cons _ _ => exact (ih _ _).trans (tryDrop_sublist ..)

private theorem clause_mono {r s : Clause Nat} (subset : r ⊆ s) {a : Nat → Bool}
    (hit : r.eval a = true) : s.eval a = true := by
  obtain ⟨l,hr,ok⟩ := (Clause.eval_eq_true_iff ..).mp hit
  exact (Clause.eval_eq_true_iff ..).mpr ⟨l,subset hr,ok⟩

private theorem consequence_mono (t : Table) {r s : Clause Nat} (subset : r ⊆ s)
    (valid : consequence t r = true) : consequence t s = true :=
  List.all_eq_true.mpr (fun w hw => clause_mono subset (List.all_eq_true.mp valid w hw))

theorem sweep_valid (t : Table) (k : Nat) (todo curr : Clause Nat)
    (valid : consequence t curr = true) : consequence t (sweep t k todo curr) = true := by
  induction k generalizing todo curr with
  | zero => exact valid
  | succ k ih =>
    cases todo with
    | nil => exact valid
    | cons l rest =>
      apply ih
      unfold tryDrop
      split
      · assumption
      · exact valid

theorem sweep_minimal (t : Table) {k : Nat} {todo curr : Clause Nat} (small : todo.length ≤ k)
    {l : Lit} (tested : l ∈ todo) (survives : l ∈ sweep t k todo curr) :
    consequence t (drop (sweep t k todo curr) l) = false := by
  induction k generalizing todo curr with
  | zero => have empty : todo = [] := by simpa using small
            simp [empty] at tested
  | succ k ih =>
    cases todo with
    | nil => simp at tested
    | cons v rest =>
      have tail : rest.length ≤ k := by simpa using small
      rcases List.mem_cons.mp tested with rfl | later
      · change l ∈ sweep t k rest (tryDrop t curr l) at survives
        have before := (sweep_sublist t k rest (tryDrop t curr l)).subset survives
        cases h : consequence t (drop curr l)
        · apply Bool.eq_false_iff.mpr
          intro shortened
          have sub : drop (sweep t (k+1) (l :: rest) curr) l ⊆ drop curr l := by
            intro x used
            obtain ⟨seen,notL⟩ := List.mem_filter.mp used
            exact List.mem_filter.mpr ⟨(sweep_sublist t (k+1) (l::rest) curr).subset seen,notL⟩
          have original := consequence_mono t sub shortened
          simp [h] at original
        · have removed : l ∈ drop curr l := by
            simpa only [tryDrop,h,ite_true] using before
          have wrong := (List.mem_filter.mp removed).2
          simp at wrong
      · exact ih tail later survives

def lower (f : CNF Nat) (r : Clause Nat) : Clause Nat :=
  sweep (table f r) 3 r.dedup r.dedup

theorem lower_sublist (f : CNF Nat) (r : Clause Nat) : lower f r <+ r :=
  (sweep_sublist ..).trans (List.dedup_sublist _)

theorem lower_nodup (f : CNF Nat) (r : Clause Nat) : (lower f r).Nodup :=
  (sweep_sublist ..).nodup (List.nodup_dedup _)

theorem scope_subset {r s : Clause Nat} (includes : r ⊆ s) : scope r ⊆ scope s := by
  intro v used
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp used
  exact List.mem_map_of_mem (includes hl)

theorem lower_consequence {f : CNF Nat} {r : Clause Nat} (used : r ∈ f) (small : r.length ≤ 3)
    {a : Nat → Bool}
    (model : (group f r).eval a = true) : (lower f r).eval a = true := by
  have check : consequence (table f r) r.dedup = true := by
    apply List.all_eq_true.mpr
    intro w hw
    have sat := (CNF.eval_eq_true_iff ..).mp (List.mem_filter.mp hw).2 r (group_self used)
    obtain ⟨l,hl,yes⟩ := (Clause.eval_eq_true_iff ..).mp sat
    exact (Clause.eval_eq_true_iff ..).mpr ⟨l,List.mem_dedup.mpr hl,yes⟩
  exact (consequence_exact f small (scope_subset (lower_sublist f r).subset)).mp
    (sweep_valid _ _ _ _ check) a model

theorem lower_essential {f : CNF Nat} {r : Clause Nat} (small : r.length ≤ 3)
    {l : Lit} (used : l ∈ lower f r) :
    ∃ a : Nat → Bool, (group f r).eval a = true ∧ (drop (lower f r) l).eval a = false := by
  have tested := (sweep_sublist (table f r) 3 r.dedup r.dedup).subset used
  have budget := (List.dedup_sublist r).length_le.trans small
  have failure := sweep_minimal (table f r) budget tested used
  obtain ⟨w,allowed,falseRow⟩ := List.all_eq_false.mp failure
  exact ⟨_,(List.mem_filter.mp allowed).2,Bool.eq_false_iff.mpr falseRow⟩

def lowered (f : CNF Nat) : CNF Nat := f.map (lower f)

theorem lowered_eval (f : CNF Nat) (small : ∀ r ∈ f, r.length ≤ 3) (a : Nat → Bool) :
    (lowered f).eval a = f.eval a := by
  apply Bool.eq_iff_iff.mpr
  simp only [lowered,CNF.eval_eq_true_iff,List.forall_mem_map]
  constructor
  · intro h r hr
    exact clause_mono (lower_sublist f r).subset (h r hr)
  · intro h r hr
    have yes := (CNF.eval_eq_true_iff a (group f r)).mpr (fun c hc => h c (List.mem_filter.mp hc).1)
    exact lower_consequence hr (small r hr) yes

theorem lowered_width (f : CNF Nat) (k : Nat) (width : ∀ r ∈ f, r.length ≤ k) :
    ∀ c ∈ lowered f, c.length ≤ k := by
  intro c hc
  obtain ⟨r,used,rfl⟩ := List.mem_map.mp hc
  exact (lower_sublist f r).length_le.trans (width r used)

end CanonicalResidual.SameScopeTrim
