import ResidualSemanticSupportSplitAlignNative
import ResidualSinglePairPivotNative

/-! Infer split labels from signed row occurrences, then check the inferred renaming. -/
namespace CanonicalResidual.SemanticSupport.SplitRetag

open Cslib Cslib.Logic.PL Cslib.Complexity
open SinglePairPivot (rowCount)

def marked (f : CNF Nat) (v : Nat) : Bool :=
  (rowCount f (v,false) == 1) && (rowCount f (v,true) == 1)

def readLink (f : CNF Nat) (s : Bool) (r : Clause Nat) : Option Nat :=
  (r.find? fun l => (l.2 == s) && marked f l.1).map Prod.fst

def owner (f : CNF Nat) (v : Nat) : Option (Clause Nat × Nat) :=
  f.zipIdx.find? fun r => r.1.contains (v,true)

def parent (f : CNF Nat) (v : Nat) : Option Nat :=
  (owner f v).bind fun p => readLink f false p.1

def step (f : CNF Nat) (state : Nat × Nat) : Nat × Nat :=
  (parent f state.1).elim state (fun p => (p,state.2+1))

def trace (f : CNF Nat) (v : Nat) : Nat × Nat := (step f)^[f.length] (v,0)

def isStart (f : CNF Nat) (r : Clause Nat) : Bool :=
  (readLink f true r).isSome && (readLink f false r).isNone

def starts (f : CNF Nat) : List Nat := (f.zipIdx.filter fun p => isStart f p.1).map Prod.snd

def rootIndex (f : CNF Nat) (v : Nat) : Nat := ((owner f v).map Prod.snd).getD f.length

def rank (f : CNF Nat) (i : Nat) : Nat := ((starts f).takeWhile (· != i)).length

def label (f : CNF Nat) (v : Nat) : Nat :=
  if marked f v then
    let h := trace f v
    2 * Nat.pair (rank f (rootIndex f h.1)) h.2 + 1
  else 2*v

def renamed (f : CNF Nat) : CNF Nat := f.relabel (label f)

def safe (f : CNF Nat) : Bool :=
  ((f.distinctVars.map (label f)).dedup.length == f.distinctVars.length)

theorem safe_iff (f : CNF Nat) : safe f = true ↔
    ∀ v ∈ f.vars, ∀ w ∈ f.vars, label f v = label f w → v = w := by
  let renamed := f.distinctVars.map (label f)
  have lengthEq : safe f = true ↔ renamed.dedup.length = renamed.length := by
    simp [safe,renamed]
  rw [lengthEq]
  constructor
  · intro h
    have same := (List.dedup_sublist renamed).eq_of_length h
    have nodup : renamed.Nodup := same ▸ List.nodup_dedup _
    intro v hv w hw eq
    exact List.inj_on_of_nodup_map nodup ((CNF.mem_distinctVars).mpr hv) ((CNF.mem_distinctVars).mpr hw) eq
  · intro h
    have nodup : renamed.Nodup := (CNF.nodup_distinctVars f).map_on (fun v hv w hw eq =>
      h v (CNF.mem_distinctVars.mp hv) w (CNF.mem_distinctVars.mp hw) eq)
    rw [List.dedup_eq_self.mpr nodup]

theorem renamed_sat {f : CNF Nat} (ok : safe f = true) : (renamed f).Satisfiable ↔ f.Satisfiable := by
  constructor
  · rintro ⟨a,model⟩
    exact ⟨a ∘ label f,(CNF.eval_relabel _ _ _).symm ▸ model⟩
  · rintro ⟨a,model⟩
    let e (v : {v : Nat // v ∈ f.vars}) := label f v.1
    have inj : Function.Injective e := fun v w same =>
      Subtype.ext ((safe_iff f).mp ok v.1 v.2 w.1 w.2 same)
    let lifted := Function.extend e (fun v => a v.1) (fun _ => false)
    have agrees (v : Nat) (hv : v ∈ f.vars) : (lifted ∘ label f) v = a v :=
      congrFun (Function.extend_comp inj _ _) ⟨v,hv⟩
    refine ⟨lifted,?_⟩
    rw [renamed,CNF.eval_relabel,CNF.eval_congr agrees]
    exact model

def attempt (f : CNF Nat) : Option Bool :=
  if safe f then SplitAlign.attempt (renamed f) else none

theorem attempt_sound {f : CNF Nat} {b : Bool} (h : attempt f = some b) : b = true ↔ f.Satisfiable := by
  unfold attempt at h
  split at h
  · exact (SplitAlign.attempt_sound h).trans (renamed_sat (by assumption))
  · contradiction

theorem parent_live {f : CNF Nat} {x y : Nat} (found : parent f x = some y) : y ∈ f.vars := by
  cases hw : owner f x with
  | none => simp [parent,hw] at found
  | some p =>
    have present : p ∈ f.zipIdx := List.mem_of_find?_eq_some hw
    have row : p.1 ∈ f := by
      have h := List.mem_map_of_mem (f := Prod.fst) present
      rw [List.zipIdx_map_fst] at h
      exact h
    have read : readLink f false p.1 = some y := by simpa [parent,hw] using found
    cases hl : p.1.find? (fun l => (l.2 == false) && marked f l.1) with
    | none => simp only [readLink,hl,Option.map_none,reduceCtorEq] at read
    | some l =>
      have mem := List.mem_of_find?_eq_some hl
      have eq : l.1 = y := by simpa only [readLink,hl,Option.map_some,Option.some.injEq] using read
      exact CNF.mem_vars.mpr ⟨p.1,row,l.2,eq ▸ mem⟩

theorem trace_chain (f : CNF Nat) (values : Nat → Nat) (j : Nat)
    (first : parent f (values 0) = none)
    (links : ∀ i < j, parent f (values (i+1)) = some (values i))
    (fuel : j ≤ f.length) : trace f (values j) = (values 0,j) := by
  have go (k n d : Nat) (hk : k ≤ j) (hn : k ≤ n) :
      (step f)^[n] (values k,d) = (values 0,d+k) := by
    induction k generalizing n d with
    | zero =>
      have fixed : step f (values 0,d) = (values 0,d) := by simp [step,first]
      simpa using Function.iterate_fixed fixed n
    | succ k ih =>
      obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      rw [Function.iterate_succ_apply]
      have eq : step f (values (k+1),d) = (values k,d+1) := by simp [step,links k (by omega)]
      rw [eq,ih m (d+1) (by omega) (by omega)]
      congr 1
      omega
  simpa [trace] using go j f.length 0 le_rfl fuel

theorem label_chain (f : CNF Nat) (values : Nat → Nat) (j : Nat)
    (enabled : marked f (values j) = true) (first : parent f (values 0) = none)
    (links : ∀ i < j, parent f (values (i+1)) = some (values i)) (fuel : j ≤ f.length) :
    label f (values j) = 2 * Nat.pair (rank f (rootIndex f (values 0))) j + 1 := by
  simp [label,enabled,trace_chain f values j first links fuel]

end CanonicalResidual.SemanticSupport.SplitRetag
