import ResidualPhaseBucketNative

/-! Exact substitution from two mandatory binary clauses in a factored residual. -/
namespace CanonicalResidual.PhaseJoin.Alias

open Cslib.Logic.PL Turing.MultiTapeTM
open Bucket (Query names factorNames mem_names)

abbrev Target := Nat × Bool

def frames (net : Network) : CNF Nat := net.flatMap Prod.fst

def pairPresent (f : CNF Nat) (a b : Literal Nat) : Bool :=
  f.contains [a,b] || f.contains [b,a]

def witnessed (q : Query) (t : Target) : Bool :=
  decide (t.1 < q.2) &&
    pairPresent (frames q.1) (q.2,false) (t.1,!t.2) &&
    pairPresent (frames q.1) (q.2,true) (t.1,t.2)

private theorem frame_model {net : Network} {a : Nat → Bool} (model : eval net a = true)
    {r : Clause Nat} (seen : r ∈ frames net) : r.eval a = true := by
  obtain ⟨f,member,row⟩ := List.mem_flatMap.mp seen
  have valid := List.all_eq_true.mp model f member
  simp only [evalFactor,Bool.and_eq_true] at valid
  exact (CNF.eval_eq_true_iff ..).mp valid.1 r row

private theorem pair_model {net : Network} {a : Nat → Bool} (model : eval net a = true)
    {l r : Literal Nat} (hit : pairPresent (frames net) l r = true) :
    a l.1 = l.2 ∨ a r.1 = r.2 := by
  simp only [pairPresent,Bool.or_eq_true] at hit
  rcases hit with direct | reverse
  · obtain ⟨x,used,value⟩ := (Clause.eval_eq_true_iff ..).mp
      (frame_model model (List.contains_iff_mem.mp direct))
    exact Or.imp (fun h => by simpa [h] using value) (fun h => by simpa [h] using value)
      (show x = l ∨ x = r by simpa using used)
  · obtain ⟨x,used,value⟩ := (Clause.eval_eq_true_iff ..).mp
      (frame_model model (List.contains_iff_mem.mp reverse))
    exact (show x = r ∨ x = l by simpa using used).elim
      (fun h => .inr (by simpa [h] using value)) (fun h => .inl (by simpa [h] using value))

theorem witnessed_lt {q : Query} {t : Target} (seen : witnessed q t = true) : t.1 < q.2 := by
  simp only [witnessed,Bool.and_eq_true,decide_eq_true_eq] at seen
  exact seen.1.1

theorem witnessed_forces {q : Query} {t : Target} (seen : witnessed q t = true)
    {a : Nat → Bool} (model : eval q.1 a = true) : a q.2 = (a t.1 ^^ t.2) := by
  simp only [witnessed,Bool.and_eq_true] at seen
  have left := pair_model model seen.1.2
  have right := pair_model model seen.2
  obtain ⟨w,flip⟩ := t
  cases flip <;> cases hv : a q.2 <;> cases hw : a w <;> simp_all

private theorem witnessed_live {q : Query} {t : Target} (seen : witnessed q t = true) :
    t.1 ∈ names q.1 := by
  simp only [witnessed,Bool.and_eq_true] at seen
  have first := seen.1.2
  have member : ∃ r ∈ frames q.1, (t.1,!t.2) ∈ r := by
    simp only [pairPresent,Bool.or_eq_true] at first
    rcases first with direct | reverse
    · exact ⟨_,List.contains_iff_mem.mp direct,by simp⟩
    · exact ⟨_,List.contains_iff_mem.mp reverse,by simp⟩
  obtain ⟨r,known,lit⟩ := member
  obtain ⟨f,inNet,inFrame⟩ := List.mem_flatMap.mp known
  exact mem_names.mpr ⟨f,inNet,List.mem_append_left _ (CNF.mem_vars.mpr ⟨r,inFrame,!t.2,lit⟩)⟩

def renameLit (v : Nat) (t : Target) (l : Literal Nat) : Literal Nat :=
  if l.1 = v then (t.1,l.2 ^^ t.2) else l

def renameRow (v : Nat) (t : Target) (r : Clause Nat) : Clause Nat := r.map (renameLit v t)
def renameCNF (v : Nat) (t : Target) (f : CNF Nat) : CNF Nat := f.map (renameRow v t)
def renameFactor (v : Nat) (t : Target) (f : Factor) : Factor :=
  (renameCNF v t f.1,f.2.map (renameCNF v t))
def substitute (q : Query) (t : Target) : Network := q.1.map (renameFactor q.2 t)

def lift (v : Nat) (t : Target) (a : Nat → Bool) : Nat → Bool :=
  Function.update a v (a t.1 ^^ t.2)

private theorem renameLit_eval (v : Nat) (t : Target) (l : Literal Nat) (a : Nat → Bool) :
    a (renameLit v t l).1 = (renameLit v t l).2 ↔ lift v t a l.1 = l.2 := by
  obtain ⟨w,b⟩ := l
  obtain ⟨target,flip⟩ := t
  by_cases same : w = v
  · subst w
    cases flip <;> cases read : a target <;> cases b <;> simp [renameLit,lift,read]
  · simp [renameLit,lift,same]

private theorem renameRow_eval (v : Nat) (t : Target) (r : Clause Nat) (a : Nat → Bool) :
    (renameRow v t r).eval a = true ↔ r.eval (lift v t a) = true := by
  simp only [Clause.eval_eq_true_iff,renameRow]
  constructor
  · rintro ⟨l,seen,holds⟩
    obtain ⟨old,inRow,rfl⟩ := List.mem_map.mp seen
    exact ⟨old,inRow,(renameLit_eval v t old a).mp holds⟩
  · rintro ⟨old,inRow,holds⟩
    exact ⟨renameLit v t old,List.mem_map_of_mem inRow,(renameLit_eval v t old a).mpr holds⟩

private theorem renameCNF_eval (v : Nat) (t : Target) (f : CNF Nat) (a : Nat → Bool) :
    (renameCNF v t f).eval a = true ↔ f.eval (lift v t a) = true := by
  simp only [CNF.eval_eq_true_iff,renameCNF,List.forall_mem_map,renameRow_eval]

theorem substitute_eval (q : Query) (t : Target) (a : Nat → Bool) :
    eval (substitute q t) a = true ↔ eval q.1 (lift q.2 t a) = true := by
  simp only [substitute,eval,List.all_eq_true,List.forall_mem_map,renameFactor,evalFactor,
    Bool.and_eq_true,List.any_eq_true,renameCNF_eval]
  apply forall_congr' fun f => forall_congr' fun _ => and_congr_right fun _ => ?_
  constructor
  · rintro ⟨g,used,test⟩
    obtain ⟨old,given,rfl⟩ := List.mem_map.mp used
    exact ⟨old,given,(renameCNF_eval q.2 t old a).mp test⟩
  · rintro ⟨old,given,test⟩
    exact ⟨_,List.mem_map_of_mem given,(renameCNF_eval q.2 t old a).mpr test⟩

theorem substitute_exact {q : Query} {t : Target} (seen : witnessed q t = true) (a : Nat → Bool) :
    eval (substitute q t) a = true ↔ ∃ bit : Bool, eval q.1 (Function.update a q.2 bit) = true := by
  rw [substitute_eval]
  constructor
  · exact fun yes => ⟨_,yes⟩
  · rintro ⟨bit,model⟩
    have off := (witnessed_lt seen).ne
    have same := witnessed_forces seen model
    simp only [Function.update_self,Function.update_of_ne off] at same
    simpa only [lift,same] using model

private theorem renameCNF_names {v : Nat} {t : Target} {f : CNF Nat} {w : Nat}
    (other : t.1 ≠ v) (live : w ∈ (renameCNF v t f).vars) :
    (w ∈ f.vars ∨ w = t.1) ∧ w ≠ v := by
  obtain ⟨r,hr,b,hl⟩ := CNF.mem_vars.mp live
  obtain ⟨r',hr',rfl⟩ := List.mem_map.mp hr
  obtain ⟨l,inside,shape⟩ := List.mem_map.mp hl
  have eq : (renameLit v t l).1 = w := congrArg Prod.fst shape
  by_cases atPivot : l.1 = v
  · simp [renameLit,atPivot] at eq
    exact ⟨.inr eq.symm,fun h => other (eq.trans h)⟩
  · simp [renameLit,atPivot] at eq
    exact ⟨.inl (eq ▸ (CNF.mem_vars.mpr ⟨r',hr',l.2,inside⟩)),fun h => atPivot (eq.trans h)⟩

theorem substitute_names {q : Query} {t : Target} (seen : witnessed q t = true)
    {w : Nat} (live : w ∈ names (substitute q t)) : w ∈ names q.1 ∧ w ≠ q.2 := by
  obtain ⟨g,inNet,inFactor⟩ := mem_names.mp live
  obtain ⟨f,known,rfl⟩ := List.mem_map.mp inNet
  have off := (witnessed_lt seen).ne
  have before : (w ∈ factorNames f ∨ w = t.1) ∧ w ≠ q.2 := by
    rcases List.mem_append.mp inFactor with left | right
    · obtain ⟨old | target,apart⟩ := renameCNF_names off left
      · exact ⟨.inl (List.mem_append_left _ old),apart⟩
      · exact ⟨.inr target,apart⟩
    · obtain ⟨g,phase,used⟩ := List.mem_flatMap.mp right
      obtain ⟨g',earlier,rfl⟩ := List.mem_map.mp phase
      obtain ⟨old | target,apart⟩ := renameCNF_names off used
      · exact ⟨.inl (List.mem_append_right _ (List.mem_flatMap.mpr ⟨g',earlier,old⟩)),apart⟩
      · exact ⟨.inr target,apart⟩
  exact ⟨before.1.elim (fun old => mem_names.mpr ⟨f,known,old⟩)
    (fun eq => eq.symm ▸ witnessed_live seen),before.2⟩

def candidate (q : Query) (w : Nat) : Bool := witnessed q (w,false) || witnessed q (w,true)

def targetFor (q : Query) (w : Nat) : Target := (w,!witnessed q (w,false))

def find (q : Query) : Option Target :=
  ((Bucket.boundary q).find? (candidate q)).map (targetFor q)

theorem find_witnessed {q : Query} {t : Target} (hit : find q = some t) : witnessed q t = true := by
  cases h : (Bucket.boundary q).find? (candidate q) with
  | none => simp [find,h] at hit
  | some w =>
    have eq : targetFor q w = t := by simpa [find,h] using hit
    have check := List.find?_some h
    subst t
    cases a : witnessed q (w,false) <;> simp_all [candidate,targetFor]

def step (k : Nat) (q : Query) : Option Network :=
  (find q).elim (Bucket.step k q) (fun t => some (substitute q t))

theorem step_exact {k : Nat} {q : Query} {out : Network} (found : step k q = some out)
    (a : Nat → Bool) : eval out a = true ↔ ∃ bit : Bool, eval q.1 (Function.update a q.2 bit) = true := by
  cases h : find q with
  | none => exact Bucket.step_exact (by simpa [step,h] using found) a
  | some t =>
    have eq : substitute q t = out := by simpa [step,h] using found
    exact eq ▸ substitute_exact (find_witnessed h) a

theorem step_names {k : Nat} {q : Query} {out : Network} (found : step k q = some out)
    {w : Nat} (live : w ∈ names out) : w ∈ names q.1 ∧ w ≠ q.2 := by
  cases h : find q with
  | none => exact Bucket.step_names (by simpa [step,h] using found) live
  | some t =>
    have eq : substitute q t = out := by simpa [step,h] using found
    exact substitute_names (find_witnessed h) (eq.symm ▸ live)

end CanonicalResidual.PhaseJoin.Alias

#print axioms CanonicalResidual.PhaseJoin.Alias.substitute_exact
#print axioms CanonicalResidual.PhaseJoin.Alias.step_exact
#print axioms CanonicalResidual.PhaseJoin.Alias.step_names
