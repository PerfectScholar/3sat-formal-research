import ResidualAffinePhaseMaskSignedGram

namespace CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram

open Cslib.Logic.PL Cslib.Complexity
open AffineRows (Equations)
open Cofactor (Assignment)

def below (p : Table × Equations) : Table := p.1.filter fun t => implies (t.1,p.2)

def outside (p : Table × Equations) : Table := p.1.filter fun t => !implies (t.1,p.2)

def replacement (p : Entry) : Table := if p.2 = 0 then [] else [p]

def errorTerms (p : Equations × Table) : Table :=
  p.2 ++ [(p.1,-anchorWeight p)]

def attempt (p : Table × Equations) : Option Table :=
  let group := below p
  let candidate := (p.2,group)
  if 2 ≤ group.length ∧ energy (errorTerms candidate) = 0 then
    some (outside p ++ replacement (p.2,anchorWeight candidate))
  else none

def pick (ts : Table) : Option Table :=
  (ts.map Prod.fst).findSome? fun h => attempt (ts,h)

def reduce (ts : Table) : Table := (pick ts).getD ts

private theorem filter_split (test : Entry → Bool) (ts : Table) (a : Assignment) :
    value a ts = value a (ts.filter test) + value a (ts.filter fun t => !test t) ∧
      ts.length = (ts.filter test).length + (ts.filter fun t => !test t).length := by
  induction ts with
  | nil => simp [value]
  | cons t ts ih =>
    have head (rest : Table) : value a (t::rest) = indicator t.1 a * t.2 + value a rest := rfl
    cases h : test t <;>
      simp only [List.filter_cons,h,Bool.not_true,Bool.not_false,Bool.false_eq_true,ite_false,
        ite_true,head,List.length_cons] <;>
      obtain ⟨exactValue,size⟩ := ih <;> constructor <;> omega

theorem error_exact (H : Equations) (ts : Table) :
    energy (errorTerms (H,ts)) = 0 ↔ ∀ a, value a ts = value a [(H,anchorWeight (H,ts))] :=
  difference_exact ts [(H,anchorWeight (H,ts))]

theorem attempt_value {p : Table × Equations} {out : Table} (hit : attempt p = some out) (a : Assignment) :
    value a out = value a p.1 := by
  by_cases h : 2 ≤ (below p).length ∧ energy (errorTerms (p.2,below p)) = 0
  · have shape : outside p ++ replacement (p.2,anchorWeight (p.2,below p)) = out := by simpa [attempt,h] using hit
    have split := (filter_split (fun t => implies (t.1,p.2)) p.1 a).1
    change value a p.1 = value a (below p) + value a (outside p) at split
    have replace (t : Entry) : value a (replacement t) = value a [t] := by
      by_cases hz : t.2 = 0 <;> simp [replacement,hz,value]
    rw [← shape,value_append,replace,← (error_exact ..).mp h.2 a,split,add_comm]
  · simp [attempt,h] at hit

theorem attempt_shrinks {p : Table × Equations} {out : Table} (hit : attempt p = some out) :
    out.length < p.1.length := by
  by_cases h : 2 ≤ (below p).length ∧ energy (errorTerms (p.2,below p)) = 0
  · have shape : outside p ++ replacement (p.2,anchorWeight (p.2,below p)) = out := by simpa [attempt,h] using hit
    have split := (filter_split (fun t => implies (t.1,p.2)) p.1 (fun _ => false)).2
    change p.1.length = (below p).length + (outside p).length at split
    have small (t : Entry) : (replacement t).length ≤ 1 := by unfold replacement; split <;> simp
    rw [← shape,List.length_append]
    have := small (p.2,anchorWeight (p.2,below p))
    omega
  · simp [attempt,h] at hit

theorem attempt_detects {p : Table × Equations} (liveH : XORSAT.solve p.2 = true)
    (size : 2 ≤ (below p).length) :
    (∃ out, attempt p = some out) ↔ ∃ w : Int, ∀ a, value a (below p) = value a [(p.2,w)] := by
  constructor
  · rintro ⟨out,hit⟩
    refine ⟨anchorWeight (p.2,below p),(error_exact ..).mp ?_⟩
    by_contra no
    simp [attempt,no,size] at hit
  · rintro ⟨w,constant⟩
    have eq := anchorWeight_exact liveH constant
    have zero := (error_exact p.2 (below p)).mpr (by simpa only [eq] using constant)
    exact ⟨outside p ++ replacement (p.2,w),by simp [attempt,size,zero,eq]⟩

theorem reduce_value (ts : Table) (a : Assignment) : value a (reduce ts) = value a ts := by
  cases h : pick ts with
  | none => simp [reduce,h]
  | some out =>
    obtain ⟨H,_,used⟩ := List.exists_of_findSome?_eq_some h
    simpa [reduce,h] using attempt_value used a

theorem reduce_length (ts : Table) : (reduce ts).length ≤ ts.length := by
  cases h : pick ts with
  | none => simp [reduce,h]
  | some out =>
    obtain ⟨H,_,used⟩ := List.exists_of_findSome?_eq_some h
    simpa [reduce,h] using (attempt_shrinks used).le

def advance (cap : Nat) (s : Option Table) (c : Row) : Option Table :=
  s.bind fun ts => Parallel.polish cap (reduce (step ts c))

def bounded (cap : Nat) (q : Query) : Option Table :=
  q.2.foldl (advance cap) (clip cap (start q.1))

theorem advance_fits {cap : Nat} {s : Option Table} {c : Row} {out : Table}
    (hit : advance cap s c = some out) : (encTable out).length ≤ cap := by
  cases s with
  | none => simp [advance] at hit
  | some _ => exact Parallel.polish_fits hit

theorem bounded_value {cap : Nat} {q : Query} {out : Table} (hit : bounded cap q = some out) (a : Assignment) :
    value a out = value a (run q.1 q.2) := by
  have foldLaw (state : Option Table) (f : CNF Nat) :
      f.foldl (advance cap) state = some out →
        ∃ ts, state = some ts ∧ value a out = if f.eval a = true then value a ts else 0 := by
    induction f generalizing state with
    | nil => intro h; exact ⟨out,h,by simp⟩
    | cons c cs ih =>
      intro h
      obtain ⟨t,next,law⟩ := ih _ h
      cases state with
      | none => simp [advance] at next
      | some ts =>
        refine ⟨ts,rfl,?_⟩
        rw [law,Parallel.polish_value next a,reduce_value,step_value,CNF.eval_cons]
        cases c.eval a <;> cases CNF.eval a cs <;> rfl
  obtain ⟨ts,seed,law⟩ := foldLaw _ q.2 hit
  have eq : ts = start q.1 := by
    by_cases h : (encTable (start q.1)).length ≤ cap <;> simp_all [clip]
  rw [law,eq,run,SignedCoverStream.fold_value]

def decideBounded (cap : Nat) (q : Query) : Option Bool :=
  (bounded cap q).map fun ts => decide (total ts ≠ 0)

theorem decideBounded_exact {cap : Nat} {q : Query} {b : Bool} (h : decideBounded cap q = some b) :
    b = true ↔ AffineClauseVolume.Satisfiable q := by
  obtain ⟨out,hit,eq⟩ := Option.map_eq_some_iff.mp h
  change decide (total out ≠ 0) = b at eq
  rw [← eq,decide_eq_true_eq]
  exact (not_congr ((Parallel.equal_total_zero (bounded_value hit)).trans (run_total_zero q))).trans not_not

end CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram
