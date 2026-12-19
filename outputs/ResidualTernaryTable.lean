import ResidualConsequenceClosure
import ResidualJointPhaseHull
import ResidualBinaryBasis

/-! A fixed support cap permits exact tests of the complete width-three clause language. -/
namespace CanonicalResidual.TernaryTable

open Cslib.Logic.PL
open JointPhaseCover (Phases)
open JointPhaseHull (vocabulary vocabulary_spec)

abbrev Sample := List Nat
abbrev Table := List Sample

def assignment (s : Sample) (v : Nat) : Bool := s.contains v

def support (fs : Phases) : List Nat := ((vocabulary fs).map Prod.fst).dedup

def samples : Nat → List Nat → Table
  | 0, _ => [[]]
  | _ + 1, [] => [[]]
  | k + 1, v :: rest => (samples k rest).flatMap fun s => [s, v :: s]

theorem samples_length (k : Nat) (vs : List Nat) :
    (samples k vs).length ≤ 2 ^ k := by
  induction k generalizing vs with
  | zero => simp [samples]
  | succ k ih =>
    cases vs with
    | nil =>
      simpa only [samples,List.length_singleton] using
        (Nat.one_le_two_pow (n := k + 1))
    | cons v rest =>
      have count (ss : Table) : (ss.flatMap fun s => [s, v :: s]).length = ss.length * 2 := by
        induction ss with
        | nil => rfl
        | cons s ss h =>
          simp [List.flatMap_cons,h,Nat.succ_mul,Nat.add_assoc]
      rw [samples,count,pow_succ]
      exact Nat.mul_le_mul_right 2 (ih rest)

theorem samples_subset {k : Nat} {vs : List Nat} {s : Sample}
    (entry : s ∈ samples k vs) : s ⊆ vs := by
  induction k generalizing vs s with
  | zero => simp [samples] at entry; simp [entry]
  | succ k ih =>
    cases vs with
    | nil => simp [samples] at entry; simp [entry]
    | cons v rest =>
      obtain ⟨a,ha,h⟩ := List.mem_flatMap.mp (by simpa only [samples] using entry)
      rcases List.mem_cons.mp h with rfl | tail
      · exact fun _ hx => List.mem_cons_of_mem _ (ih ha hx)
      · cases List.mem_singleton.mp tail
        exact fun _ hx => (List.mem_cons.mp hx).elim
          (fun eq => eq ▸ List.mem_cons_self) (fun seen => List.mem_cons_of_mem _ (ih ha seen))

theorem samples_complete {k : Nat} {vs : List Nat} (cap : vs.length ≤ k)
    (unique : vs.Nodup) (a : Nat → Bool) :
    ∃ s ∈ samples k vs, ∀ v ∈ vs, assignment s v = a v := by
  induction k generalizing vs with
  | zero =>
    have empty : vs = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero cap)
    simp [empty,samples]
  | succ k ih =>
    cases vs with
    | nil => simp [samples]
    | cons v rest =>
      have small : rest.length ≤ k := Nat.le_of_succ_le_succ cap
      obtain ⟨fresh,uniq⟩ := List.nodup_cons.mp unique
      obtain ⟨s,hs,agree⟩ := ih small uniq
      have notFound : v ∉ s := fun h => fresh (samples_subset hs h)
      cases bit : a v with
      | false =>
        refine ⟨s,List.mem_flatMap.mpr ⟨s,hs,by simp⟩,?_⟩
        intro w hw
        rcases List.mem_cons.mp hw with rfl | other
        · rw [bit]
          exact Bool.eq_false_iff.mpr fun yes => notFound (List.contains_iff_mem.mp yes)
        · exact agree w other
      | true =>
        refine ⟨v :: s,List.mem_flatMap.mpr ⟨s,hs,by simp⟩,?_⟩
        intro w hw
        rcases List.mem_cons.mp hw with rfl | other
        · simp [assignment,bit]
        · have diff : w ≠ v := fun eq => fresh (eq ▸ other)
          have same : assignment (v :: s) w = assignment s w := by
            simp [assignment,diff]
          exact same.trans (agree w other)

def phaseSat (fs : Phases) (s : Sample) : Bool := fs.any fun f => f.eval (assignment s)

def accepts (yes : Table) (r : Clause Nat) : Bool :=
  yes.all fun s => r.eval (assignment s)

def rejects (no : Table) (g : CNF Nat) : Bool :=
  no.all fun s => !(g.eval (assignment s))

def positives (fs : Phases) (table : Table) : Table := table.filter (phaseSat fs)
def negatives (fs : Phases) (table : Table) : Table := table.filter fun s => !phaseSat fs s

def candidates (fs : Phases) : CNF Nat := ConsequenceClosure.shortWords (vocabulary fs) 3

def hull (fs : Phases) (table : Table) : CNF Nat :=
  let yes := positives fs table
  (candidates fs).filter (accepts yes)

def reduceStep (no : Table) (g : CNF Nat) (r : Clause Nat) : CNF Nat :=
  let smaller := BinaryBasis.without g r
  if rejects no smaller then smaller else g

def reduce (no : Table) (g : CNF Nat) : CNF Nat := g.foldl (reduceStep no) g

def checked (k : Nat) (fs : Phases) : Option (CNF Nat) :=
  let vs := support fs
  if vs.length ≤ k then
    let table := samples k vs
    let g := hull fs table
    let no := negatives fs table
    if rejects no g then some ((reduce no g).map List.dedup) else none
  else none

theorem support_spec {fs : Phases} {v : Nat} :
    v ∈ support fs ↔ ∃ l ∈ vocabulary fs, l.1 = v := by
  simp only [support,List.mem_dedup,List.mem_map]

theorem phase_names {fs : Phases} {f : CNF Nat} (hf : f ∈ fs) {v : Nat}
    (hv : v ∈ f.vars) : v ∈ support fs := by
  change v ∈ f.flatten.map Prod.fst at hv
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hv
  exact support_spec.mpr ⟨l,vocabulary_spec.mpr ⟨f,hf,hl⟩,rfl⟩

private theorem phaseSat_agree {fs : Phases} {s : Sample} {a : Nat → Bool}
    (agree : ∀ v ∈ support fs, assignment s v = a v) :
    phaseSat fs s = true ↔ ∃ f ∈ fs, f.eval a = true := by
  simp only [phaseSat,List.any_eq_true]
  exact exists_congr fun f => and_congr_right fun hf => by
    rw [CNF.eval_congr fun v hv => agree v (phase_names hf hv)]

private theorem candidate_spec {fs : Phases} {r : Clause Nat} :
    r ∈ candidates fs ↔ r.length ≤ 3 ∧ ∀ l ∈ r, l ∈ vocabulary fs :=
  ConsequenceClosure.mem_shortWords

private theorem clause_agree {fs : Phases} {s : Sample} {a : Nat → Bool}
    (agree : ∀ v ∈ support fs, assignment s v = a v) {r : Clause Nat}
    (ancestry : ∀ l ∈ r, l ∈ vocabulary fs) :
    r.eval (assignment s) = r.eval a := by
  apply Bool.eq_iff_iff.mpr
  simp only [Clause.eval_eq_true_iff]
  exact exists_congr fun l => and_congr_right fun hl => by
    rw [agree l.1 (support_spec.mpr ⟨l,ancestry l hl,rfl⟩)]

theorem hull_spec {fs : Phases} {k : Nat} (cap : (support fs).length ≤ k)
    {r : Clause Nat} (candidate : r ∈ candidates fs) :
    r ∈ hull fs (samples k (support fs)) ↔
      ∀ a : Nat → Bool, (∃ f ∈ fs, f.eval a = true) → r.eval a = true := by
  simp only [hull,List.mem_filter,accepts,List.all_eq_true,positives,candidate,true_and]
  constructor
  · intro test a model
    obtain ⟨s,hs,agree⟩ := samples_complete cap (List.nodup_dedup _) a
    rw [← clause_agree agree (candidate_spec.mp candidate).2]
    exact test s ⟨hs,(phaseSat_agree agree).mpr model⟩
  · intro entails s hs
    exact entails _ ((phaseSat_agree (fun _ _ => rfl)).mp hs.2)

theorem reduceStep_sublist (no : Table) (g : CNF Nat) (r : Clause Nat) :
    (reduceStep no g r).Sublist g := by
  dsimp only [reduceStep]
  split
  · exact List.filter_sublist
  · exact List.Sublist.refl _

theorem fold_sublist (no : Table) (todo g : CNF Nat) :
    (todo.foldl (reduceStep no) g).Sublist g := by
  induction todo generalizing g with
  | nil => exact List.Sublist.refl _
  | cons r rest ih => exact (ih _).trans (reduceStep_sublist no g r)

theorem reduce_sublist (no : Table) (g : CNF Nat) : (reduce no g).Sublist g := fold_sublist no g g

private theorem fold_rejects {no : Table} (todo g : CNF Nat)
    (rejected : rejects no g = true) : rejects no (todo.foldl (reduceStep no) g) = true := by
  induction todo generalizing g with
  | nil => exact rejected
  | cons r rest ih =>
    apply ih
    dsimp only [reduceStep]
    split <;> assumption

theorem checked_spec {k : Nat} {fs : Phases} {g : CNF Nat} (found : checked k fs = some g) :
    (support fs).length ≤ k ∧
    let table := samples k (support fs)
    rejects (negatives fs table) (hull fs table) = true ∧
    g = (reduce (negatives fs table) (hull fs table)).map List.dedup := by
  dsimp only [checked] at found
  split at found
  · rename_i cap
    split at found
    · exact ⟨cap,by assumption,(Option.some.inj found).symm⟩
    · contradiction
  · contradiction

theorem checked_rows {k : Nat} {fs : Phases} {g : CNF Nat} (found : checked k fs = some g)
    {r : Clause Nat} (hr : r ∈ g) :
    r.Nodup ∧ r.length ≤ 3 ∧ ∀ l ∈ r, l ∈ vocabulary fs := by
  obtain ⟨_,_,shape⟩ := checked_spec found
  rw [shape] at hr
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hr
  have inside := List.mem_filter.mp ((reduce_sublist _ _).subset hq)
  obtain ⟨wide,lits⟩ := candidate_spec.mp inside.1
  exact ⟨List.nodup_dedup _,(List.dedup_sublist _).length_le.trans wide,
    fun l hl => lits l (List.mem_dedup.mp hl)⟩

theorem checked_exact {k : Nat} {fs : Phases} {g : CNF Nat} (found : checked k fs = some g)
    (a : Nat → Bool) : g.eval a = true ↔ ∃ f ∈ fs, f.eval a = true := by
  obtain ⟨cap,rejected,shape⟩ := checked_spec found
  let table := samples k (support fs)
  let reduced := reduce (negatives fs table) (hull fs table)
  have clean (b : Nat → Bool) : g.eval b = true ↔ reduced.eval b = true := by
    rw [shape,CNF.eval_map_eq_true_iff,CNF.eval_eq_true_iff]
    simp only [Clause.eval_eq_true_iff,List.mem_dedup,reduced,table]
  constructor
  · intro model
    obtain ⟨s,hs,agree⟩ := samples_complete cap (List.nodup_dedup _) a
    apply (phaseSat_agree agree).mp
    by_contra missed
    have no : s ∈ negatives fs table := List.mem_filter.mpr ⟨hs,by simpa using missed⟩
    have allNo : rejects (negatives fs table) reduced = true := fold_rejects _ _ rejected
    have wrong : !(reduced.eval (assignment s)) = true := List.all_eq_true.mp allNo s no
    have yes : reduced.eval (assignment s) = true := by
      apply (CNF.eval_eq_true_iff ..).mpr
      intro r hr
      have source := (List.mem_filter.mp ((reduce_sublist _ _).subset hr)).1
      rw [clause_agree agree (candidate_spec.mp source).2]
      exact (CNF.eval_eq_true_iff ..).mp ((clean a).mp model) r hr
    rw [yes] at wrong
    contradiction
  · intro model
    apply (clean a).mpr
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r hr
    have hullRow := (reduce_sublist _ _).subset hr
    exact (hull_spec cap (List.mem_filter.mp hullRow).1).mp hullRow _ model

/-- If a ternary CNF represents the relation, the full clause hull rejects every negative sample. -/
theorem hull_entails {fs : Phases} {k : Nat} (cap : (support fs).length ≤ k) {g : CNF Nat}
    (wide : ∀ r ∈ g, r.length ≤ 3)
    (entails : ∀ a : Nat → Bool, (∃ f ∈ fs, f.eval a = true) → g.eval a = true)
    {a : Nat → Bool} (model : (hull fs (samples k (support fs))).eval a = true) :
    g.eval a = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r hr
  by_cases taut : ∃ v s, (v,s) ∈ r ∧ (v,!s) ∈ r
  · obtain ⟨v,s,h₁,h₂⟩ := taut
    apply (Clause.eval_eq_true_iff ..).mpr
    cases hs : a v <;> cases s
    · exact ⟨(v,false),h₁,hs⟩
    · exact ⟨(v,false),h₂,hs⟩
    · exact ⟨(v,true),h₂,hs⟩
    · exact ⟨(v,true),h₁,hs⟩
  · let kept := r.filter fun l => decide (l ∈ vocabulary fs)
    have trimmed := JointPhaseHull.trim_entailed
      (fun f hf b yes => (CNF.eval_eq_true_iff ..).mp (entails b ⟨f,hf,yes⟩) r hr)
      (fun v s h₁ h₂ => taut ⟨v,s,h₁,h₂⟩)
    have candidate : kept ∈ candidates fs := candidate_spec.mpr
      ⟨(List.length_filter_le ..).trans (wide r hr),fun _ hl =>
        of_decide_eq_true (List.mem_filter.mp hl).2⟩
    have member := (hull_spec cap candidate).mpr (fun b ⟨f,hf,yes⟩ => trimmed f hf b yes)
    obtain ⟨l,hl,yes⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp model kept member)
    exact (Clause.eval_eq_true_iff ..).mpr ⟨l,(List.mem_filter.mp hl).1,yes⟩

theorem checked_complete {k : Nat} {fs : Phases} (cap : (support fs).length ≤ k) {g : CNF Nat}
    (wide : ∀ r ∈ g, r.length ≤ 3)
    (exactForm : ∀ a : Nat → Bool, g.eval a = true ↔ ∃ f ∈ fs, f.eval a = true) :
    ∃ h, checked k fs = some h := by
  let table := samples k (support fs)
  have rejected : rejects (negatives fs table) (hull fs table) = true := by
    apply List.all_eq_true.mpr
    intro s hs
    have no := (List.mem_filter.mp hs).2
    simp only [Bool.not_eq_true']
    apply Bool.eq_false_iff.mpr
    intro hullModel
    have oldModel := hull_entails cap wide (fun a => (exactForm a).mpr) hullModel
    have one := (phaseSat_agree (fun _ _ => rfl)).mpr ((exactForm _).mp oldModel)
    rw [one] at no
    contradiction
  exact ⟨(reduce (negatives fs table) (hull fs table)).map List.dedup,by
    simp only [checked,cap,ite_true,table,
    show rejects (negatives fs (samples k (support fs))) (hull fs (samples k (support fs))) = true
      from rejected]⟩

end CanonicalResidual.TernaryTable

#print axioms CanonicalResidual.TernaryTable.checked_exact
#print axioms CanonicalResidual.TernaryTable.checked_complete
