import ResidualSemanticSupportPrivateWitnessConnectorNative

namespace CanonicalResidual.SemanticSupport.PrivateWitness.Phases.Connector.Join

open Cslib.Logic.PL
open TwoTerminal (Names)

set_option maxHeartbeats 2000000
set_option maxRecDepth 18500

abbrev Factor := Names × List Names
abbrev Board := List Factor

def Holds (a : Nat → Bool) (t : Factor) : Prop :=
  ∃ w ∈ t.2,∀ v ∈ t.1,a v = w.contains v

def Models (ts : Board) (a : Nat → Bool) : Prop := ∀ t ∈ ts,Holds a t

def Satisfiable (ts : Board) : Prop := ∃ a, Models ts a

def common (scope : Names) (ts : Board) : Names :=
  scope.filter (fun v => ts.any (fun p => p.1.contains v))

theorem mem_common {scope : Names} {ts : Board} {v : Nat} :
    v ∈ common scope ts ↔ v ∈ scope ∧ ∃ t ∈ ts,v ∈ t.1 := by
  simp only [common,List.mem_filter,List.any_eq_true,List.contains_iff_mem]

def overlapAgrees (scope x y : Names) : Bool :=
  scope.all (fun v => x.contains v == y.contains v)

theorem overlap_agrees_exact {scope x y : Names} :
    overlapAgrees scope x y = true ↔ ∀ v ∈ scope,x.contains v = y.contains v := by
  simp only [overlapAgrees,List.all_eq_true,beq_iff_eq]

def semijoin (shared : Names) (leaf parent : Factor) : Factor :=
  (parent.1,parent.2.filter (fun y => leaf.2.any (overlapAgrees shared y)))

def remainder (ts : Board) (leaf : Factor) : Board := ts.filter (fun t => !(t == leaf))

def relocate (ts : Board) (leaf parent edited : Factor) : Board :=
  (remainder ts leaf).map (fun t => if t == parent then edited else t)

def trial (ts : Board) (pair : Factor × Factor) : Option Board :=
  let shared := common pair.1.1 (remainder ts pair.1)
  if pair.1 == pair.2 then none
  else if shared.all pair.2.1.contains then
    some (relocate ts pair.1 pair.2 (semijoin shared pair.1 pair.2))
  else none

theorem mem_remainder {ts : Board} {leaf t : Factor} :
    t ∈ remainder ts leaf ↔ t ∈ ts ∧ t ≠ leaf := by
  simp [remainder]

theorem relocate_iff {ts : Board} {leaf parent edited : Factor} {a : Nat → Bool}
    (parentLive : parent ∈ ts) (different : leaf ≠ parent) :
    Models (relocate ts leaf parent edited) a ↔
      Holds a edited ∧ ∀ t ∈ ts,t ≠ leaf → t ≠ parent → Holds a t := by
  constructor
  · intro known
    refine ⟨known _ (List.mem_map.mpr ⟨parent,mem_remainder.mpr ⟨parentLive,Ne.symm different⟩,by simp⟩),?_⟩
    intro t ht notLeaf notParent
    exact known _ (List.mem_map.mpr ⟨t,mem_remainder.mpr ⟨ht,notLeaf⟩,by simp [notParent]⟩)
  · rintro ⟨edit,unchanged⟩ t ht
    obtain ⟨p,listed,rfl⟩ := List.mem_map.mp ht
    obtain ⟨hp,off⟩ := mem_remainder.mp listed
    by_cases same : p = parent
    · simpa [same] using edit
    · simpa [same] using unchanged p hp off same

def merge (scope : Names) (old : Nat → Bool) (leafWord : Names) (v : Nat) : Bool :=
  if v ∈ scope then leafWord.contains v else old v

theorem restore_assignment {ts : Board} {leaf parent : Factor} {a : Nat → Bool}
    (_leafLive : leaf ∈ ts) (parentLive : parent ∈ ts) (different : leaf ≠ parent)
    (sharedInParent : ∀ v ∈ common leaf.1 (remainder ts leaf),v ∈ parent.1)
    (new : Models (relocate ts leaf parent
      (semijoin (common leaf.1 (remainder ts leaf)) leaf parent)) a) :
    ∃ word ∈ leaf.2, Models ts (merge leaf.1 a word) ∧
      ∀ t ∈ remainder ts leaf,∀ v ∈ t.1,merge leaf.1 a word v = a v := by
  let shared := common leaf.1 (remainder ts leaf)
  obtain ⟨⟨y,entry,writes⟩,old⟩ := (relocate_iff parentLive different).mp new
  obtain ⟨hy,lifted⟩ := List.mem_filter.mp entry
  obtain ⟨x,hx,agrees⟩ := List.any_eq_true.mp lifted
  have keeps (t : Factor) (ht : t ∈ remainder ts leaf) (v : Nat) (hv : v ∈ t.1) :
      merge leaf.1 a x v = a v := by
    by_cases on : v ∈ leaf.1
    · have both : v ∈ shared := mem_common.mpr ⟨on,t,ht,hv⟩
      have pval := writes v (sharedInParent v both)
      exact (ite_eq_left on).trans (((overlap_agrees_exact.mp agrees v both).symm).trans pval.symm)
    · exact ite_eq_right on
  refine ⟨x,hx,?_,keeps⟩
  intro t ht
  by_cases isLeaf : t = leaf
  · subst t
    exact ⟨x,hx,fun v hv => ite_eq_left hv⟩
  · have away := mem_remainder.mpr ⟨ht,isLeaf⟩
    by_cases isParent : t = parent
    · subst t
      exact ⟨y,hy,fun v hv => (keeps parent away v hv).trans (writes v hv)⟩
    · obtain ⟨w,hw,read⟩ := old t ht isLeaf isParent
      exact ⟨w,hw,fun v hv => (keeps t away v hv).trans (read v hv)⟩

theorem semijoin_exact {ts : Board} {leaf parent : Factor}
    (leafLive : leaf ∈ ts) (parentLive : parent ∈ ts) (different : leaf ≠ parent)
    (sharedInParent : ∀ v ∈ common leaf.1 (remainder ts leaf),v ∈ parent.1) :
    Satisfiable (relocate ts leaf parent
      (semijoin (common leaf.1 (remainder ts leaf)) leaf parent)) ↔ Satisfiable ts := by
  constructor
  · rintro ⟨a,ready⟩
    obtain ⟨x,_,valid,_⟩ := restore_assignment leafLive parentLive different sharedInParent ready
    exact ⟨_,valid⟩
  · rintro ⟨a,valid⟩
    refine ⟨a,(relocate_iff parentLive different).mpr ⟨?_,fun t ht _ _ => valid t ht⟩⟩
    obtain ⟨x,hx,agreeLeaf⟩ := valid leaf leafLive
    obtain ⟨y,hy,agreeParent⟩ := valid parent parentLive
    refine ⟨y,List.mem_filter.mpr ⟨hy,List.any_eq_true.mpr ⟨x,hx,overlap_agrees_exact.mpr ?_⟩⟩,agreeParent⟩
    intro v hv
    exact (agreeParent v (sharedInParent v hv)).symm.trans (agreeLeaf v (mem_common.mp hv).1)

theorem trial_exact {ts us : Board} {leaf parent : Factor} (leafLive : leaf ∈ ts)
    (parentLive : parent ∈ ts) (hit : trial ts (leaf,parent) = some us) :
    Satisfiable us ↔ Satisfiable ts := by
  by_cases same : leaf = parent
  · simp [trial,same] at hit
  · by_cases covered : (common leaf.1 (remainder ts leaf)).all parent.1.contains = true
    · have eq : relocate ts leaf parent (semijoin (common leaf.1 (remainder ts leaf)) leaf parent) = us :=
        by simpa [trial,same,covered] using hit
      rw [← eq]
      exact semijoin_exact leafLive parentLive same
        (fun v hv => List.contains_iff_mem.mp (List.all_eq_true.mp covered v hv))
    · simp [trial,same,covered] at hit

theorem trial_shorter {ts us : Board} {leaf parent : Factor} (live : leaf ∈ ts)
    (hit : trial ts (leaf,parent) = some us) : us.length < ts.length := by
  unfold trial at hit
  dsimp only at hit
  split at hit
  · contradiction
  · split at hit
    · cases Option.some.inj hit
      rw [relocate,List.length_map]
      exact List.length_filter_lt_length_iff_exists.mpr ⟨leaf,live,by simp⟩
    · contradiction

def pairs (ts : Board) : List (Factor × Factor) :=
  ts.flatMap (fun l => ts.map (l,·))

theorem mem_pairs {ts : Board} {l p : Factor} :
    (l,p) ∈ pairs ts ↔ l ∈ ts ∧ p ∈ ts := by
  simp [pairs,List.mem_flatMap]

def step (ts : Board) : Option Board := (pairs ts).findSome? (trial ts)

theorem step_found {ts us : Board} (hit : step ts = some us) :
    ∃ l ∈ ts, ∃ p ∈ ts,trial ts (l,p) = some us := by
  obtain ⟨before,pair,after,eq,done,_⟩ := List.findSome?_eq_some_iff.mp hit
  obtain ⟨l,p⟩ := pair
  have listed : (l,p) ∈ pairs ts := by rw [eq]; simp
  exact ⟨l,(mem_pairs.mp listed).1,p,(mem_pairs.mp listed).2,done⟩

theorem step_exact {ts us : Board} (hit : step ts = some us) :
    Satisfiable us ↔ Satisfiable ts := by
  obtain ⟨l,hl,p,hp,done⟩ := step_found hit
  exact trial_exact hl hp done

theorem step_shorter {ts us : Board} (hit : step ts = some us) : us.length < ts.length := by
  obtain ⟨_,hl,_,_,done⟩ := step_found hit
  exact trial_shorter hl done

def advance (ts : Board) : Board := (step ts).getD ts

theorem advance_exact (ts : Board) : Satisfiable (advance ts) ↔ Satisfiable ts := by
  cases h : step ts with
  | none => simp [advance,h]
  | some us => simpa [advance,h] using step_exact h

def run (ts : Board) : Board := (advance^[ts.length]) ts

theorem run_exact (ts : Board) : Satisfiable (run ts) ↔ Satisfiable ts := by
  have exact (n : Nat) : Satisfiable ((advance^[n]) ts) ↔ Satisfiable ts := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply',advance_exact,ih]
  exact exact ts.length

theorem advance_fixed_of_budget {n : Nat} {ts : Board} (fits : ts.length ≤ n) :
    advance ((advance^[n]) ts) = (advance^[n]) ts := by
  induction n generalizing ts with
  | zero =>
    cases ts with
    | nil => rfl
    | cons t rest => simp at fits
  | succ n ih =>
    cases h : step ts with
    | none =>
      have same : advance ts = ts := by simp [advance,h]
      have all (m : Nat) : (advance^[m]) ts = ts := by
        induction m with
        | zero => rfl
        | succ m done => rw [Function.iterate_succ_apply',done,same]
      rw [all,same]
    | some us =>
      have small := step_shorter h
      have desc : advance ts = us := by simp [advance,h]
      rw [Function.iterate_succ_apply,desc]
      exact ih (by omega)

theorem run_fixed (ts : Board) : step (run ts) = none := by
  have fixed := advance_fixed_of_budget (ts := ts) (Nat.le_refl _)
  change advance (run ts) = run ts at fixed
  cases h : step (run ts) with
  | none => rfl
  | some us =>
    have eq : us = run ts := by simpa [advance,h] using fixed
    have lt := step_shorter h
    simp [eq] at lt

def finish (ts : Board) : Option Bool :=
  if ts.any (fun t => t.2.isEmpty) then some false
  else if ts.dedup.length ≤ 1 then some true else none

theorem finish_exact {ts : Board} {b : Bool} (known : finish ts = some b) :
    b = true ↔ Satisfiable ts := by
  unfold finish at known
  split at known
  · rename_i no
    obtain ⟨t,seen,empty⟩ := List.any_eq_true.mp no
    cases Option.some.inj known
    refine ⟨fun err => Bool.noConfusion err,?_⟩
    rintro ⟨a,model⟩
    obtain ⟨w,hw,_⟩ := model t seen
    exact (List.not_mem_nil (List.isEmpty_iff.mp empty ▸ hw)).elim
  · rename_i nonempty
    split at known
    · rename_i one
      cases Option.some.inj known
      refine ⟨fun _ => ?_,fun _ => rfl⟩
      cases d : ts.dedup with
      | nil =>
        exact ⟨fun _ => false,fun t used => by
          have was := List.mem_dedup.mpr used
          simp [d] at was⟩
      | cons t rest =>
        have tailEmpty : rest = [] := List.length_eq_zero_iff.mp (by
          have h : (t :: rest).length ≤ 1 := d ▸ one
          simp only [List.length_cons] at h
          omega)
        have live : t ∈ ts := List.mem_dedup.mp (by simp [d])
        have present : t.2 ≠ [] := by
          intro empty
          exact nonempty (List.any_eq_true.mpr ⟨t,live,by simp [empty]⟩)
        obtain ⟨w,hw⟩ := List.exists_mem_of_ne_nil _ present
        refine ⟨w.contains,fun q used => ?_⟩
        have recorded := List.mem_dedup.mpr used
        have same : q = t := by simpa [d,tailEmpty] using recorded
        subst q
        exact ⟨w,hw,by intros; rfl⟩
    · contradiction

def solve (ts : Board) : Option Bool := finish (run ts)

theorem solve_exact {ts : Board} {b : Bool} (known : solve ts = some b) :
    b = true ↔ Satisfiable ts := (finish_exact known).trans (run_exact ts)

end CanonicalResidual.SemanticSupport.PrivateWitness.Phases.Connector.Join
