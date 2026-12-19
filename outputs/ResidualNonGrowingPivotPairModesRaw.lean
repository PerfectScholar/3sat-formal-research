import ResidualNonGrowingPivotPairModes

namespace CanonicalResidual.NonGrowingPivot.Overlap.PairModes

open Cslib.Logic.PL
open TwoShared (Pair arm)

set_option maxHeartbeats 1150000

abbrev Query := CNF Nat × Clause Nat
abbrev Frame := CNF Nat × Anchor

def orderPair (p : Pair) : Pair :=
  if p.1.1 ≤ p.2.1 then p else (p.2,p.1)

def ordered (t : Anchor) : Anchor :=
  let first := orderPair (t.1,t.2.1)
  let second := orderPair (first.2,t.2.2)
  let last := orderPair (first.1,second.1)
  (last.1,last.2,second.2)

def framed (p : Query) : Frame := (p.1,ordered (anchor p.2))

def base (p : Frame) : Bool :=
  p.2.1.2 && (p.2.1.1 < p.2.2.1.1) && (p.2.2.1.1 < p.2.2.2.1) && covered p.1 (common p.2)

def leg (t : Anchor) (l : Lit) : Edge := ((t.1,t.2.1),(t.2.2,l))

def discovered (p : Frame) : Bank :=
  ((tails p).filter fun l => p.2.2.2.1 < l.1).map (leg p.2)

def fromRow (p : Query) : Bank :=
  if p.2.length == 3 && base (framed p) then discovered (framed p) else []

def extract (f : CNF Nat) : Bank := (f.flatMap fun r => fromRow (f,r)).dedup

private theorem fromRow_sound {f : CNF Nat} {r : Clause Nat} {e : Edge}
    (found : e ∈ fromRow (f,r)) : covered f (arm e.1 e.2) = true := by
  let p := framed (f,r)
  change e ∈ (if (r.length == 3 && base p) = true then discovered p else []) at found
  by_cases ready : (r.length == 3 && base p) = true
  · rw [ite_eq_left ready] at found
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp found
    have tail := (List.mem_filter.mp hl).1
    have extra := (Bool.and_eq_true_iff.mp (List.mem_filter.mp tail).2).2
    have seed := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ready).2).2
    change covered f (packet p.2 l) = true
    rw [covered,packet,List.all_append]
    exact Bool.and_eq_true_iff.mpr ⟨seed,extra⟩
  · rw [ite_eq_right ready] at found
    exact (List.not_mem_nil found).elim

theorem extract_covered {f : CNF Nat} {e : Edge} (used : e ∈ extract f) :
    covered f (arm e.1 e.2) = true := by
  obtain ⟨r,_,listed⟩ := List.mem_flatMap.mp (List.mem_dedup.mp used)
  exact fromRow_sound listed

theorem extract_sound (f : CNF Nat) {a : Nat → Bool} (model : f.eval a = true) :
    (encode (extract f)).eval a = true := by
  apply (encode_exact _ a).mpr
  intro e he
  exact covered_exact (extract_covered he) model

def finish (f : CNF Nat) (b : Bank) : Option Bool :=
  (solve b).elim none fun v =>
    if v then if covered (encode b) f then some true else none else some false

def attemptCNF (f : CNF Nat) : Option Bool := finish f (extract f)

attribute [local irreducible] solve extract encode in
theorem attemptCNF_exact {f : CNF Nat} {v : Bool} (h : attemptCNF f = some v) :
    v = true ↔ f.Satisfiable := by
  unfold attemptCNF finish at h
  cases found : solve (extract f) with
  | none => rw [found,Option.elim_none] at h; cases h
  | some ans =>
    rw [found,Option.elim_some] at h
    cases ans with
    | false =>
      have verdictEq : v = false := (Option.some.inj (show some false = some v from h)).symm
      rw [verdictEq]
      constructor
      · intro absent
        exact Bool.noConfusion absent
      · rintro ⟨a,mod⟩
        exact (solve_exact found).mpr ⟨a,extract_sound f mod⟩
    | true =>
      by_cases cover : covered (encode (extract f)) f = true
      · have returned : some true = some v := by
          simpa only [cover,ite_true] using h
        rw [← Option.some.inj returned]
        constructor
        · intro _
          obtain ⟨a,mod⟩ := (solve_exact found).mp rfl
          exact ⟨a,covered_exact cover mod⟩
        · intro _
          rfl
      · have impossible : (none : Option Bool) = some v := by
          simpa only [cover,Bool.false_eq_true,ite_true,ite_false] using h
        cases impossible

end CanonicalResidual.NonGrowingPivot.Overlap.PairModes
