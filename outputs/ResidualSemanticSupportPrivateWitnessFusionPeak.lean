import ResidualSemanticSupportPrivateWitnessSparseFusionNative

namespace CanonicalResidual.SemanticSupport.PrivateWitness.Phases.Connector.Join.Sparse.Peak

open Cslib.Logic.PL
open Join (Board Factor Satisfiable)
open Sparse (Pair)

set_option maxHeartbeats 2000000
set_option maxRecDepth 18500

def bits (t : Board) : Nat := (Join.encBoard t).length

def cheaper {α : Type} (price : α → Nat) (old : Option α) (candidate : α) : Option α :=
  match old with
  | none => some candidate
  | some best => if price candidate < price best then some candidate else old

def least {α : Type} (price : α → Nat) (xs : List α) : Option α :=
  xs.foldl (cheaper price) none

private theorem cheaper_spec {α : Type} (price : α → Nat) (old : Option α) (a : α) :
    ∃ best, cheaper price old a = some best ∧ best ∈ old.toList ++ [a] ∧
      ∀ other ∈ old.toList ++ [a],price best ≤ price other := by
  cases old with
  | none => exact ⟨a,rfl,by simp,by simp⟩
  | some b =>
    by_cases lower : price a < price b
    · refine ⟨a,by simp [cheaper,lower],by simp,?_⟩
      intro other found
      simp only [Option.toList_some,List.singleton_append,List.mem_cons,List.not_mem_nil,or_false] at found
      rcases found with rfl | rfl
      · exact Nat.le_of_lt lower
      · exact Nat.le_refl _
    · refine ⟨b,by simp [cheaper,lower],by simp,?_⟩
      intro other found
      simp only [Option.toList_some,List.singleton_append,List.mem_cons,List.not_mem_nil,or_false] at found
      rcases found with rfl | rfl
      · exact Nat.le_refl _
      · exact Nat.le_of_not_gt lower

private theorem fold_spec {α : Type} (price : α → Nat) (xs : List α) (old : Option α)
    {best : α} (hit : xs.foldl (cheaper price) old = some best) :
    best ∈ old.toList ++ xs ∧ ∀ a ∈ old.toList ++ xs,price best ≤ price a := by
  induction xs generalizing old with
  | nil =>
    have eq : old = some best := hit
    simp [eq]
  | cons x xs ih =>
    obtain ⟨one,chosen,oneMem,minOne⟩ := cheaper_spec price old x
    have tail : xs.foldl (cheaper price) (some one) = some best := by
      simpa only [List.foldl_cons,chosen] using hit
    obtain ⟨memBest,minBest⟩ := ih (some one) tail
    have cat : old.toList ++ x :: xs = (old.toList ++ [x]) ++ xs := by simp [List.append_assoc]
    rw [cat]
    constructor
    · rcases List.mem_append.mp memBest with h | h
      · have eq : best = one := by simpa using h
        exact List.mem_append_left _ (eq.symm ▸ oneMem)
      · exact List.mem_append_right _ h
    · intro a used
      rcases List.mem_append.mp used with start | rest
      · exact (minBest one (by simp)).trans (minOne a start)
      · exact minBest a (List.mem_append_right _ rest)

theorem least_spec {α : Type} {price : α → Nat} {xs : List α} {best : α}
    (hit : least price xs = some best) :
    best ∈ xs ∧ ∀ a ∈ xs,price best ≤ price a :=
  fold_spec price xs none hit

theorem least_total {α : Type} {price : α → Nat} {xs : List α} (live : xs ≠ []) :
    (least price xs).isSome = true := by
  have someAfter (zs : List α) (b : α) : (zs.foldl (cheaper price) (some b)).isSome = true := by
    induction zs generalizing b with
    | nil => rfl
    | cons x tail ih =>
      obtain ⟨u,chosen,_,_⟩ := cheaper_spec price (some b) x
      simpa only [List.foldl_cons,chosen] using ih u
  cases xs with
  | nil => exact (live rfl).elim
  | cons a tail => exact someAfter tail a

def eligible (p : Pair) : Bool := p.1 != p.2 && !(Sparse.shared p.1 p.2).isEmpty

def fusions (ts : Board) : List Board :=
  ((Join.pairs ts).filter eligible).map (Sparse.replace ts)

def direct (ts : Board) : List Board :=
  (Join.pairs ts).flatMap (fun p => (Join.trial ts p).toList)

def legal (ts : Board) : List Board := direct ts ++ fusions ts

private theorem direct_pair {ts us : Board} (available : us ∈ direct ts) :
    ∃ p ∈ Join.pairs ts,Join.trial ts p = some us := by
  simpa [direct,List.mem_flatMap] using available

private theorem chosen_direct {ts us : Board} (hit : Join.step ts = some us) : us ∈ direct ts := by
  obtain ⟨l,lh,r,rh,found⟩ := Join.step_found hit
  exact List.mem_flatMap.mpr ⟨(l,r),Join.mem_pairs.mpr ⟨lh,rh⟩,by simp [found]⟩

theorem legal_exact {ts us : Board} (used : us ∈ legal ts) :
    (Satisfiable us ↔ Satisfiable ts) ∧ us.length < ts.length := by
  rcases List.mem_append.mp used with old | fresh
  · obtain ⟨⟨l,r⟩,listed,hit⟩ := direct_pair old
    obtain ⟨lh,rh⟩ := Join.mem_pairs.mp listed
    exact ⟨Join.trial_exact lh rh hit,Join.trial_shorter lh hit⟩
  · obtain ⟨⟨l,r⟩,listed,rfl⟩ := List.mem_map.mp fresh
    obtain ⟨inPairs,extra⟩ := List.mem_filter.mp listed
    obtain ⟨lh,rh⟩ := Join.mem_pairs.mp inPairs
    have different : l ≠ r := by
      change ((l != r) && !(Sparse.shared l r).isEmpty) = true at extra
      simp only [Bool.and_eq_true] at extra
      simpa using extra.1
    exact ⟨Sparse.replace_sat lh rh,Sparse.replace_shorter lh rh different⟩

def preferred (ts : Board) : Option Board :=
  (Join.step ts).orElse (fun _ => least bits (fusions ts))

theorem preferred_legal {ts us : Board} (hit : preferred ts = some us) : us ∈ legal ts := by
  cases old : Join.step ts with
  | some t =>
    have same : t = us := by simpa [preferred,old] using hit
    subst t
    exact List.mem_append_left _ (chosen_direct old)
  | none =>
    have chosen : least bits (fusions ts) = some us := by simpa [preferred,old] using hit
    exact List.mem_append_right _ (least_spec chosen).1

theorem preferred_peak {ts us : Board} (available : us ∈ legal ts) :
    ∃ best,preferred ts = some best ∧ max (bits ts) (bits best) ≤ max (bits ts) (bits us) := by
  cases old : Join.step ts with
  | some best =>
    obtain ⟨l,_,r,_,hit⟩ := Join.step_found old
    have small : bits best ≤ bits ts := Join.trial_bits hit
    exact ⟨best,by simp [preferred,old],by rw [max_eq_left small]; exact Nat.le_max_left ..⟩
  | none =>
    have fresh : us ∈ fusions ts := by
      rcases List.mem_append.mp available with h | h
      · obtain ⟨p,listed,hit⟩ := direct_pair h
        have absent := List.findSome?_eq_none_iff.mp old p listed
        rw [hit] at absent
        contradiction
      · exact h
    have found := least_total (price := bits) (List.ne_nil_of_mem fresh)
    obtain ⟨best,picked⟩ := Option.isSome_iff_exists.mp found
    exact ⟨best,by simp [preferred,old,picked],max_le_max (Nat.le_refl _) ((least_spec picked).2 us fresh)⟩

abbrev Prefix := Board × Board

def price (p : Prefix) : Nat := max (bits p.1) (bits p.2)

def extend (t : Board) : Option Prefix :=
  if (Join.finish t).isSome then some (t,t)
  else (preferred t).map (t,·)

def prefixes (ts : Board) : List Prefix :=
  (legal ts).filterMap extend

def start (ts : Board) : Option Prefix := least price (prefixes ts)

theorem prefix_spec {ts : Board} {p : Prefix} (hit : start ts = some p) :
    p.1 ∈ legal ts ∧
      (p.2 = p.1 ∧ (Join.finish p.1).isSome = true ∨ p.2 ∈ legal p.1) ∧
      ∀ q ∈ prefixes ts,price p ≤ price q := by
  obtain ⟨used,small⟩ := least_spec hit
  obtain ⟨t,live,out⟩ := List.mem_filterMap.mp used
  have parent : t = p.1 := by
    by_cases h : (Join.finish t).isSome = true
    · have same : (t,t) = p := by simpa [extend,h] using out
      exact congrArg Prod.fst same
    · obtain ⟨u,found,same⟩ := Option.map_eq_some_iff.mp (by simpa [extend,h] using out)
      exact congrArg Prod.fst same
  subst t
  refine ⟨live,?_,small⟩
  by_cases h : (Join.finish p.1).isSome = true
  · have same : (p.1,p.1) = p := by simpa [extend,h] using out
    exact Or.inl ⟨(congrArg Prod.snd same).symm,h⟩
  · obtain ⟨u,found,same⟩ := Option.map_eq_some_iff.mp (by simpa [extend,h] using out)
    exact Or.inr ((congrArg Prod.snd same) ▸ preferred_legal found)

theorem start_exact {ts : Board} {p : Prefix} (hit : start ts = some p) :
    Satisfiable p.2 ↔ Satisfiable ts := by
  obtain ⟨first,last,_⟩ := prefix_spec hit
  rcases last with ⟨same,_⟩ | next
  · exact same.symm ▸ (legal_exact first).1
  · exact (legal_exact next).1.trans (legal_exact first).1

theorem prefix_optimal {ts first : Board} {last : Option Board}
    (begins : first ∈ legal ts)
    (continuation : match last with
      | none => (Join.finish first).isSome = true
      | some t => t ∈ legal first) :
    ∃ p,start ts = some p ∧ price p ≤ max (bits first) ((last.map bits).getD 0) := by
  have possible : ∃ p ∈ prefixes ts,price p ≤ max (bits first) ((last.map bits).getD 0) := by
    by_cases done : (Join.finish first).isSome = true
    · refine ⟨(first,first),List.mem_filterMap.mpr ⟨first,begins,by simp [extend,done]⟩,?_⟩
      exact (max_self _).le.trans (Nat.le_max_left ..)
    · cases last with
      | none => exact (done continuation).elim
      | some t =>
        obtain ⟨v,small,low⟩ := preferred_peak continuation
        refine ⟨(first,v),List.mem_filterMap.mpr ⟨first,begins,?_⟩,low⟩
        simp [extend,done,small]
  obtain ⟨q,seen,upper⟩ := possible
  have has := least_total (price := price) (List.ne_nil_of_mem seen)
  obtain ⟨p,found⟩ := Option.isSome_iff_exists.mp has
  exact ⟨p,found,((least_spec found).2 q seen).trans upper⟩

inductive LegalRun (cap : Nat) : Board → Board → Prop
  | stop {t} : bits t ≤ cap → LegalRun cap t t
  | go {t u v} : bits t ≤ cap → u ∈ legal t → LegalRun cap u v → LegalRun cap t v

theorem legal_run_root_bound {cap : Nat} {ts us : Board} (path : LegalRun cap ts us) :
    bits ts ≤ cap := by cases path <;> assumption

theorem prefix_lower_bound {cap : Nat} {ts us : Board} {b : Bool}
    (unsettled : Join.finish ts = none) (path : LegalRun cap ts us)
    (done : Join.finish us = some b) :
    ∃ p,start ts = some p ∧ price p ≤ cap := by
  cases path with
  | stop h => rw [unsettled] at done; contradiction
  | go root first tail =>
    cases tail with
    | stop small =>
      obtain ⟨p,found,low⟩ := prefix_optimal (last := none) first (by simp [done])
      exact ⟨p,found,low.trans (max_le small (Nat.zero_le cap))⟩
    | go small next suffix =>
      obtain ⟨p,found,low⟩ := prefix_optimal (last := some _) first next
      exact ⟨p,found,low.trans (max_le small (legal_run_root_bound suffix))⟩

def advance (cap : Nat) (ts : Board) : Board :=
  if (Join.finish ts).isSome then ts
  else ((preferred ts).filter (fun next => decide (bits next ≤ cap))).getD ts

theorem advance_exact (cap : Nat) (ts : Board) :
    Satisfiable (advance cap ts) ↔ Satisfiable ts := by
  by_cases done : (Join.finish ts).isSome = true
  · simp [advance,done]
  · cases h : preferred ts with
    | none => simp [advance,done,h]
    | some u =>
      by_cases fit : bits u ≤ cap
      · simpa [advance,done,h,Option.filter,fit] using (legal_exact (preferred_legal h)).1
      · simp [advance,done,h,Option.filter,fit]

theorem advance_bits {cap : Nat} {ts : Board} (fit : bits ts ≤ cap) :
    bits (advance cap ts) ≤ cap := by
  by_cases done : (Join.finish ts).isSome = true
  · simpa [advance,done] using fit
  · cases h : preferred ts with
    | none => simpa [advance,done,h] using fit
    | some u =>
      by_cases next : bits u ≤ cap
      · simpa [advance,done,h,Option.filter,next] using next
      · simpa [advance,done,h,Option.filter,next] using fit

theorem advance_size (cap : Nat) (ts : Board) :
    bits (advance cap ts) ≤ max cap (bits ts) := by
  by_cases done : (Join.finish ts).isSome = true
  · simpa [advance,done] using Nat.le_max_right cap (bits ts)
  · cases h : preferred ts with
    | none => simpa [advance,done,h] using Nat.le_max_right cap (bits ts)
    | some u =>
      by_cases next : bits u ≤ cap
      · simpa [advance,done,h,Option.filter,next] using next.trans (Nat.le_max_left cap (bits ts))
      · simpa [advance,done,h,Option.filter,next] using Nat.le_max_right cap (bits ts)

theorem iterates_size (cap : Nat) (ts : Board) (n : Nat) :
    bits ((advance cap)^[n] ts) ≤ max cap (bits ts) := by
  induction n with
  | zero => exact Nat.le_max_right ..
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact (advance_size _ _).trans (max_le (Nat.le_max_left ..) ih)

theorem advance_path {cap : Nat} {ts : Board} (fit : bits ts ≤ cap) :
    LegalRun cap ts (advance cap ts) := by
  by_cases done : (Join.finish ts).isSome = true
  · simpa [advance,done] using (LegalRun.stop fit)
  · cases h : preferred ts with
    | none => simpa [advance,done,h] using (LegalRun.stop fit)
    | some u =>
      by_cases next : bits u ≤ cap
      · simpa [advance,done,h,Option.filter,next] using LegalRun.go fit (preferred_legal h) (LegalRun.stop next)
      · simpa [advance,done,h,Option.filter,next] using (LegalRun.stop fit)

private theorem paths_append {cap : Nat} {t u v : Board}
    (one : LegalRun cap t u) (two : LegalRun cap u v) : LegalRun cap t v := by
  induction one with
  | stop _ => exact two
  | go capFit allowed _ ih => exact LegalRun.go capFit allowed (ih two)

def runWithin (cap : Nat) (ts : Board) : Board := (advance cap)^[ts.length] ts

theorem run_exact (cap : Nat) (ts : Board) : Satisfiable (runWithin cap ts) ↔ Satisfiable ts := by
  have keep (n : Nat) : Satisfiable ((advance cap)^[n] ts) ↔ Satisfiable ts := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply',advance_exact,ih]
  exact keep _

theorem all_iterates_fit {cap : Nat} {ts : Board} (fit : bits ts ≤ cap) (n : Nat) :
    bits ((advance cap)^[n] ts) ≤ cap := by
  induction n with
  | zero => exact fit
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact advance_bits ih

theorem run_path {cap : Nat} {ts : Board} (fit : bits ts ≤ cap) :
    LegalRun cap ts (runWithin cap ts) := by
  have keep (n : Nat) : LegalRun cap ts ((advance cap)^[n] ts) := by
    induction n with
    | zero => exact .stop fit
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact paths_append ih (advance_path (all_iterates_fit fit n))
  exact keep _

def enter (cap : Nat) (ts : Board) : Option Board :=
  if bits ts ≤ cap then
    if (Join.finish ts).isSome then some ts
    else (start ts).bind fun p => if price p ≤ cap then some p.2 else none
  else none

theorem enter_exact {cap : Nat} {ts us : Board} (hit : enter cap ts = some us) :
    (Satisfiable us ↔ Satisfiable ts) ∧ bits us ≤ cap ∧ LegalRun cap ts us := by
  by_cases fit : bits ts ≤ cap
  · by_cases done : (Join.finish ts).isSome = true
    · have same : ts = us := by simpa [enter,fit,done] using hit
      subst us
      exact ⟨Iff.rfl,fit,LegalRun.stop fit⟩
    · have bind : (start ts).bind (fun p => if price p ≤ cap then some p.2 else none) = some us :=
        by simpa [enter,fit,done] using hit
      obtain ⟨p,found,selected⟩ := Option.bind_eq_some_iff.mp bind
      by_cases capFit : price p ≤ cap
      · have same : p.2 = us := by simpa [capFit] using selected
        have first : bits p.1 ≤ cap := (Nat.le_max_left ..).trans capFit
        have last : bits p.2 ≤ cap := (Nat.le_max_right ..).trans capFit
        obtain ⟨allowed,route,_⟩ := prefix_spec found
        have walk : LegalRun cap ts p.2 := by
          apply LegalRun.go fit allowed
          rcases route with ⟨eq,_⟩ | next
          · rw [eq]
            exact LegalRun.stop first
          · exact LegalRun.go first next (LegalRun.stop last)
        exact same ▸ ⟨start_exact found,last,walk⟩
      · simp [capFit] at selected
  · simp [enter,fit] at hit

def solveWithin (cap : Nat) (ts : Board) : Option Bool :=
  (enter cap ts).bind fun us => Join.finish (runWithin cap us)

theorem solve_within_exact {cap : Nat} {ts : Board} {b : Bool} (known : solveWithin cap ts = some b) :
    b = true ↔ Satisfiable ts := by
  obtain ⟨u,entered,done⟩ := Option.bind_eq_some_iff.mp known
  exact (Join.finish_exact done).trans ((run_exact cap u).trans (enter_exact entered).1)

theorem solve_within_peak {cap : Nat} {ts : Board} {b : Bool} (hit : solveWithin cap ts = some b) :
    ∃ us,LegalRun cap ts us ∧ Join.finish us = some b := by
  obtain ⟨u,entered,done⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨_,fit,path⟩ := enter_exact entered
  exact ⟨_,paths_append path (run_path fit),done⟩

def raw (f : CNF Nat) : Option Bool :=
  if NAE.SharedSelectors.widthCheck f then
    let root := Sparse.run (Join.fromCNF f)
    solveWithin (2 * bits root) root
  else some false

end CanonicalResidual.SemanticSupport.PrivateWitness.Phases.Connector.Join.Sparse.Peak
