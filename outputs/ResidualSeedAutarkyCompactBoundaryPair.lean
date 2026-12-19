import ResidualSeedAutarkyCompactBoundaryProjection

namespace CanonicalResidual.SeedAutarky.Compact.BoundaryProjection.PairCut

open Cslib.Logic.PL
open TwoTerminal (Ends Names bits bits_complete)
open SeparatorProjection (Arm leaf leaf_exact leaf_size)
open Paired.RegionalProjection (Bank Prepared buildBank live)

set_option maxRecDepth 24000
set_option maxHeartbeats 8600000

abbrev Input := CNF Nat × Ends
abbrev Mode := Bool × Bool

def ports (e : Ends) : Names := [e.1,e.2]
def value (e : Ends) (m : Mode) (v : Nat) : Bool := if v == e.1 then m.1 else m.2
def cofactor (f : CNF Nat) (e : Ends) (m : Mode) : CNF Nat :=
  (f.restrict e.1 m.1).restrict e.2 m.2

theorem fit_iff {e : Ends} (different : e.1 ≠ e.2) {f : CNF Nat} {m : Mode} {a : Nat → Bool} :
    Fits f (ports e) (value e m) a ↔ f.eval a = true ∧ a e.1 = m.1 ∧ a e.2 = m.2 := by
  simp [Fits,ports,value,Ne.symm different]

private theorem no_first (f : CNF Nat) (e : Ends) (m : Mode) : e.1 ∉ (cofactor f e m).vars := by
  intro used
  obtain ⟨r,hr,b,hl⟩ := CNF.mem_vars.mp used
  obtain ⟨s,hs,_,eq⟩ := CNF.mem_restrict.mp hr
  rw [← eq] at hl
  exact CNF.notMem_vars_restrict f e.1 m.1 (CNF.mem_vars.mpr ⟨s,hs,b,(List.mem_filter.mp hl).1⟩)

theorem cofactor_live_iff {e : Ends} (different : e.1 ≠ e.2)
    (f : CNF Nat) (m : Mode) {v : Nat} (off : v ∉ ports e) :
    (∃ a : Nat → Bool,(cofactor f e m).eval a = true ∧ a v = true) ↔
    ∃ a : Nat → Bool,Fits f (ports e) (value e m) a ∧ a v = true := by
  have left : v ≠ e.1 := fun same => off (by simp [ports,same])
  have right : v ≠ e.2 := fun same => off (by simp [ports,same])
  constructor
  · rintro ⟨a,model,on⟩
    let b := Function.update (Function.update a e.2 m.2) e.1 m.1
    refine ⟨b,(fit_iff different).mpr ⟨?_,by simp [b],by simp [b,Ne.symm different]⟩,?_⟩
    · simpa only [cofactor,CNF.eval_restrict] using model
    · simpa only [b,Function.update_of_ne left,Function.update_of_ne right] using on
  · rintro ⟨a,model,on⟩
    obtain ⟨sat,leftVal,rightVal⟩ := (fit_iff different).mp model
    exact ⟨a,(CNF.eval_restrict_of_eq rightVal).trans ((CNF.eval_restrict_of_eq leftVal).trans sat),on⟩

theorem cofactor_query_iff {e : Ends} (different : e.1 ≠ e.2) (f : CNF Nat) (m : Mode) :
    (∃ a : Nat → Bool,(cofactor f e m).eval a = true ∧ a e.1 = true) ↔
    ∃ a : Nat → Bool,Fits f (ports e) (value e m) a := by
  constructor
  · rintro ⟨a,model,_⟩
    let b := Function.update (Function.update a e.2 m.2) e.1 m.1
    refine ⟨b,(fit_iff different).mpr ⟨?_,by simp [b],by simp [b,Ne.symm different]⟩⟩
    simpa only [cofactor,CNF.eval_restrict] using model
  · rintro ⟨a,model⟩
    obtain ⟨sat,leftVal,rightVal⟩ := (fit_iff different).mp model
    have conditioned : (cofactor f e m).eval a = true :=
      (CNF.eval_restrict_of_eq rightVal).trans ((CNF.eval_restrict_of_eq leftVal).trans sat)
    have same : (cofactor f e m).eval (Function.update a e.1 true) = (cofactor f e m).eval a := by
      apply CNF.eval_congr
      intro v hv
      have off : v ≠ e.1 := fun eq => no_first f e m (eq ▸ hv)
      exact Function.update_of_ne off _ _
    exact ⟨Function.update a e.1 true,same.trans conditioned,by simp⟩

abbrev Layout := Ends × (CNF Nat × List Arm)
abbrev Schedule := List (Mode × List Arm)
abbrev Reply := CNF Nat × Option (List Bank)
abbrev Table := List Reply
abbrev Route := Ends × Schedule × Table

def layout (q : Input) : Layout :=
  let cut := (q.1,ports q.2)
  (q.2,(guard cut,(regions cut).map fun s => (s,TwoTerminal.localRows q.1 s)))

def scheduled (l : Layout) : Schedule :=
  (bits.filter fun m => l.2.1.eval (value l.1 m)).map fun m =>
    (m,l.2.2.map fun p => (p.1,cofactor p.2 l.1 m))

def requests (xs : Schedule) : List (CNF Nat) :=
  (xs.flatMap fun m => m.2.map Prod.snd).dedup

def reply (f : CNF Nat) : Reply := (f,(leaf f).map fun xs => xs.map buildBank)
def answers (xs : Schedule) : Table := (requests xs).map reply

def lookup (t : Table) (f : CNF Nat) : Option (List Bank) :=
  (t.find? fun p => p.1 == f).bind Prod.snd

def hit (t : Table) (f : CNF Nat) (v : Nat) : Bool :=
  ((lookup t f).getD []).any fun bank => live bank v

def offer (q : Input) : Option Route :=
  let l := layout q
  if l.1.1 == l.1.2 || l.2.2.length < 2 then none else
    let xs := scheduled l
    let t := answers xs
    if t.all (fun p => p.2.isSome) then some (l.1,xs,t) else none

def reads (t : Table) (probe v : Nat) (p : Arm) : Bool :=
  hit t p.2 probe && (if p.1.contains v then hit t p.2 v else true)

def reach (r : Route) (v : Nat) : Bool :=
  r.2.1.any fun s =>
    (if (ports r.1).contains v then value r.1 s.1 v else true) &&
      s.2.all (reads r.2.2 r.1.1 v)

def attempt (f : CNF Nat) : Option Route :=
  let ns := f.distinctVars
  ns.findSome? fun v => ns.findSome? fun w => offer (f,v,w)

theorem request_mem {xs : Schedule} {f : CNF Nat} :
    f ∈ requests xs ↔ ∃ s ∈ xs,∃ p ∈ s.2,p.2 = f := by
  simp only [requests,List.mem_dedup,List.mem_flatMap,List.mem_map]

theorem requests_count (xs : Schedule) :
    (requests xs).length ≤ (xs.map fun s => s.2.length).sum := by
  refine (List.dedup_sublist _).length_le.trans ?_
  induction xs with
  | nil => simp
  | cons x xs ih => simpa only [List.flatMap_cons,List.length_append,List.length_map,List.map_cons,List.sum_cons]
      using Nat.add_le_add_left ih x.2.length

theorem pair_request_bound (l : Layout) :
    (requests (scheduled l)).length ≤ 4 * l.2.2.length := by
  let accepted := bits.filter fun m => l.2.1.eval (value l.1 m)
  have count : accepted.length ≤ 4 := List.length_filter_le _ _
  refine (requests_count (scheduled l)).trans ?_
  have total : ((scheduled l).map fun s => s.2.length).sum = accepted.length * l.2.2.length := by
    simp only [scheduled,List.map_map,Function.comp_def,List.length_map,List.map_const',List.sum_replicate,
      Nat.nsmul_eq_mul,accepted]
  rw [total]
  exact Nat.mul_le_mul_right l.2.2.length count

theorem distinct_answers (xs : Schedule) :
    ((answers xs).map Prod.fst).Nodup := by
  simpa [answers,reply,List.map_map,Function.comp_def,requests] using
    (List.nodup_dedup (xs.flatMap fun m => m.2.map Prod.snd))

theorem lookup_exact {xs : Schedule} {f : CNF Nat} (inside : f ∈ requests xs) :
    lookup (answers xs) f = (leaf f).map (fun qs => qs.map buildBank) := by
  unfold lookup
  cases chosen : (answers xs).find? (fun p => p.1 == f) with
  | none =>
    have no := List.find?_eq_none.mp chosen (reply f) (List.mem_map_of_mem inside)
    simp [reply] at no
  | some p =>
    have same := beq_iff_eq.mp (List.find?_some (p := fun p : Reply => p.1 == f) chosen)
    obtain ⟨g,_,rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some chosen)
    change g = f at same
    subst g
    rfl

private theorem lookup_hit {xs : Schedule} {f : CNF Nat} (inside : f ∈ requests xs)
    (all : (answers xs).all (fun p => p.2.isSome) = true) (v : Nat) :
    hit (answers xs) f v = true ↔ ∃ a : Nat → Bool,f.eval a = true ∧ a v = true := by
  have found := List.all_eq_true.mp all (reply f) (List.mem_map_of_mem inside)
  have compiled : (leaf f).isSome = true := by simpa [reply] using found
  obtain ⟨qs,selected⟩ := Option.isSome_iff_exists.mp compiled
  simpa only [hit,lookup_exact inside,selected,Option.map_some,Option.getD_some,GuardedRegions.hit] using leaf_exact selected v

private theorem reads_exact {q : Input} {xs : Schedule} {s : Names} {m : Mode}
    (different : q.2.1 ≠ q.2.2) (here : s ∈ regions (q.1,ports q.2))
    (inside : cofactor (TwoTerminal.localRows q.1 s) q.2 m ∈ requests xs)
    (all : (answers xs).all (fun p => p.2.isSome) = true) (v : Nat) :
    reads (answers xs) q.2.1 v (s,cofactor (TwoTerminal.localRows q.1 s) q.2 m) = true ↔
      ∃ a : Nat → Bool,Fits (TwoTerminal.localRows q.1 s) (ports q.2) (value q.2 m) a ∧
        (v ∈ s → a v = true) := by
  have feasible := (lookup_hit inside all q.2.1).trans (cofactor_query_iff different _ _)
  simp only [reads,Bool.and_eq_true]
  by_cases part : v ∈ s
  · have membership : s.contains v = true := List.contains_iff_mem.mpr part
    have observable := (lookup_hit inside all v).trans (cofactor_live_iff different _ _ (excludes here part))
    simp only [membership,ite_true,part,true_implies]
    rw [feasible,observable]
    constructor
    · exact And.right
    · rintro ⟨a,adequate,on⟩
      exact ⟨⟨a,adequate⟩,⟨a,adequate,on⟩⟩
  · have absent : ¬ s.contains v = true := fun on => part (List.contains_iff_mem.mp on)
    simpa only [ite_eq_right absent,and_true,part,false_implies] using feasible

theorem offer_exact {q : Input} {r : Route} (chosen : offer q = some r) (v : Nat) :
    reach r v = true ↔ ∃ a : Nat → Bool,q.1.eval a = true ∧ a v = true := by
  let cut := (q.1,ports q.2)
  let xs := scheduled (layout q)
  let t := answers xs
  change (if (q.2.1 == q.2.2 || decide ((layout q).2.2.length < 2)) then none
    else if t.all (fun p => p.2.isSome) then some (q.2,xs,t) else none) = some r at chosen
  split at chosen
  · contradiction
  · rename_i good
    have different : q.2.1 ≠ q.2.2 := by
      exact fun eq => good (by simp [eq])
    have installed : (if t.all (fun p => p.2.isSome) then some (q.2,xs,t) else none) = some r := chosen
    split at installed
    · rename_i all
      obtain rfl := (Option.some.inj installed).symm
      have schedule (m : Mode) (s : List Arm) :
          (m,s) ∈ xs ↔ (guard cut).eval (value q.2 m) = true ∧
            s = (regions cut).map (fun u => (u,cofactor (TwoTerminal.localRows q.1 u) q.2 m)) := by
        simp only [xs,scheduled,layout,List.mem_map,List.mem_filter,Prod.mk.injEq]
        constructor
        · rintro ⟨mode,⟨_,yes⟩,rfl,rfl⟩
          exact ⟨yes,List.map_map⟩
        · rintro ⟨yes,rfl⟩
          exact ⟨m,⟨bits_complete m.1 m.2,yes⟩,rfl,List.map_map⟩
      have sideExact {m : Mode} {s : List Arm} (sel : (m,s) ∈ xs) :
          ((if (ports q.2).contains v then value q.2 m v else true) &&
            s.all (reads t q.2.1 v)) = true ↔
          ∃ a : Nat → Bool,Fits q.1 (ports q.2) (value q.2 m) a ∧ a v = true := by
        obtain ⟨guardWorks,eq⟩ := (schedule m s).mp sel
        have observed := observed_iff cut (value q.2 m) [v] (fun _ => true)
        rw [show (∃ a : Nat → Bool,Fits q.1 (ports q.2) (value q.2 m) a ∧ a v = true) ↔
          (guard cut).eval (value q.2 m) = true ∧
          (v ∈ ports q.2 → value q.2 m v = true) ∧
          ∀ u ∈ regions cut,∃ a : Nat → Bool,
            Fits (TwoTerminal.localRows q.1 u) (ports q.2) (value q.2 m) a ∧ (v ∈ u → a v = true)
          by simpa only [List.mem_singleton,forall_eq] using observed]
        have root : (if (ports q.2).contains v then value q.2 m v else true) = true ↔
            (v ∈ ports q.2 → value q.2 m v = true) := by
          by_cases pin : v ∈ ports q.2 <;> simp [pin]
        simp only [Bool.and_eq_true,root,guardWorks,true_and,List.all_eq_true]
        apply and_congr_right
        intro _
        constructor
        · intro allReads u hu
          let p : Arm := (u,cofactor (TwoTerminal.localRows q.1 u) q.2 m)
          have hp : p ∈ s := by rw [eq]; exact List.mem_map_of_mem hu
          have request : p.2 ∈ requests xs := request_mem.mpr ⟨(m,s),sel,p,hp,rfl⟩
          exact (reads_exact different hu request all v).mp (allReads p hp)
        · intro works p hp
          have request : p.2 ∈ requests xs := request_mem.mpr ⟨(m,s),sel,p,hp,rfl⟩
          rw [eq] at hp
          obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hp
          exact (reads_exact different hu request all v).mpr (works u hu)
      unfold reach
      rw [List.any_eq_true]
      constructor
      · rintro ⟨⟨m,s⟩,sel,yes⟩
        obtain ⟨a,model,on⟩ := (sideExact sel).mp yes
        exact ⟨a,model.1,on⟩
      · rintro ⟨a,model,on⟩
        let m := (a q.2.1,a q.2.2)
        have fit : Fits q.1 (ports q.2) (value q.2 m) a := (fit_iff different).mpr ⟨model,rfl,rfl⟩
        have guardWorks : (guard cut).eval (value q.2 m) = true :=
          ((observed_iff cut (value q.2 m) [] a).mp ⟨a,fit,by simp⟩).1
        let s := (regions cut).map fun u => (u,cofactor (TwoTerminal.localRows q.1 u) q.2 m)
        have present := (schedule m s).mpr ⟨guardWorks,rfl⟩
        exact ⟨(m,s),present,(sideExact present).mpr ⟨a,fit,on⟩⟩
    · contradiction

theorem attempt_exact {f : CNF Nat} {r : Route} (chosen : attempt f = some r) (v : Nat) :
    reach r v = true ↔ ∃ a : Nat → Bool,f.eval a = true ∧ a v = true := by
  obtain ⟨x,_,next⟩ := List.exists_of_findSome?_eq_some chosen
  obtain ⟨y,_,hit⟩ := List.exists_of_findSome?_eq_some next
  exact offer_exact hit v

#print axioms cofactor_live_iff
#print axioms cofactor_query_iff
#print axioms requests_count
#print axioms pair_request_bound
#print axioms distinct_answers
#print axioms lookup_exact
#print axioms offer_exact
#print axioms attempt_exact

end CanonicalResidual.SeedAutarky.Compact.BoundaryProjection.PairCut
