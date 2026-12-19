import ResidualAffineBoundarySyndromeGuardPathChoiceColourPathWitness

namespace CanonicalResidual.PhaseJoin.GuardPathProjection.ChoiceColourFrame.Interface.Path.Symbolic.Witness

open Cslib.Logic.PL Cslib.Complexity
open AffineRows (Eqn Equations)

set_option maxHeartbeats 1250000
set_option maxRecDepth 4450

abbrev Pick := Nat × Nat
abbrev Picks := List Pick

def choices (q : Query) (r : Nat) : Picks :=
  (List.range (q.2.getD r []).length).map (fun i => (r,i))

def catalog (q : Query) : Picks := (List.range q.2.length).flatMap (choices q)

def equationAt (q : Query) (p : Pick) : Eqn :=
  (offers (q.2.getD p.1 [])).getD p.2 ⟨[],false⟩

def rowsAt (q : Query) (ps : Picks) : Equations := ps.map (equationAt q)

def takeOne (q : Query) (previous : Equations) (r : Nat) : Option Pick :=
  (choices q r).find? (fun p => free q.1 previous (equationAt q p))

def greedy (q : Query) (ps : Picks) (r : Nat) : Option Picks :=
  (takeOne q (rowsAt q ps) r).map fun p => p :: ps

def tryOne (q : Query) (rest : Picks) (other : Nat) (p : Pick) : Option Picks :=
  let base := rowsAt q rest
  let e := equationAt q p
  if free q.1 base e then
    (takeOne q (e::base) other).map (fun p' => p :: p' :: rest)
  else none

def replaceOne (q : Query) (ps : Picks) (r : Nat) (old : Pick × Nat) : Option Picks :=
  (choices q r).findSome? (tryOne q (ps.eraseIdx old.2) old.1.1)

def augment (q : Query) (ps : Picks) (r : Nat) : Option Picks :=
  (greedy q ps r).orElse (fun _ => ps.zipIdx.findSome? (replaceOne q ps r))

def tick (q : Query) (ps : Option Picks) (r : Nat) : Option Picks :=
  ps.bind (fun seen => augment q seen r)

def build (q : Query) : Option Picks :=
  (List.range q.2.length).foldl (tick q) (some [])

def verified (q : Query) (ps : Picks) : Bool :=
  let es := rowsAt q ps
  independent q.1 es && covers q.2 es

def certificate (q : Query) : Bool :=
  XORSAT.solve q.1 && ((build q).map (verified q)).getD false

def attempt (q : Query) : Option Bool :=
  if certificate q then some true else Symbolic.attempt q

theorem choices_catalog {q : Query} {r : Nat} {p : Pick} (listed : p ∈ choices q r) :
    p ∈ catalog q := by
  have valid : r < q.2.length := by
    by_contra outside
    have missing : q.2[r]? = none := List.getElem?_eq_none (Nat.le_of_not_gt outside)
    simp [choices,List.getD_eq_getElem?_getD,missing] at listed
  exact List.mem_flatMap.mpr ⟨r,List.mem_range.mpr valid,listed⟩

theorem takeOne_catalog {q : Query} {previous : Equations} {r : Nat} {p : Pick}
    (hit : takeOne q previous r = some p) : p ∈ catalog q :=
  choices_catalog (List.mem_of_find?_eq_some hit)

theorem augment_shape {q : Query} {ps : Picks} {r : Nat} {out : Picks}
    (hit : augment q ps r = some out) :
    (∃ p ∈ catalog q,out = p::ps) ∨
      ∃ p ∈ catalog q,∃ p' ∈ catalog q,∃ i,out = p::p'::ps.eraseIdx i := by
  cases old : greedy q ps r with
  | some seen =>
    have same : seen = out := by simpa [augment,old] using hit
    subst out
    obtain ⟨p,usingPick,rfl⟩ := Option.map_eq_some_iff.mp old
    exact Or.inl ⟨p,takeOne_catalog usingPick,rfl⟩
  | none =>
    have moved : ps.zipIdx.findSome? (replaceOne q ps r) = some out := by simpa [augment,old] using hit
    obtain ⟨slot,_,next⟩ := List.exists_of_findSome?_eq_some moved
    unfold replaceOne at next
    obtain ⟨p,hp,combined⟩ := List.exists_of_findSome?_eq_some next
    simp only [tryOne] at combined
    split at combined
    · obtain ⟨p',used,rfl⟩ := Option.map_eq_some_iff.mp combined
      exact Or.inr ⟨p,choices_catalog hp,p',takeOne_catalog used,slot.2,rfl⟩
    · simp at combined

theorem verified_exact {q : Query} {ps : Picks} (ambient : XORSAT.Satisfiable q.1) (check : verified q ps = true) :
    Satisfiable q := by
  obtain ⟨sig,cover⟩ := Bool.and_eq_true_iff.mp check
  exact witnessed ambient sig cover

theorem certificate_sound {q : Query} (hit : certificate q = true) : Satisfiable q := by
  obtain ⟨ambient,cert⟩ := Bool.and_eq_true_iff.mp hit
  cases got : build q with
  | none => simp [got] at cert
  | some ps =>
    exact verified_exact ((XORSAT.solve_eq_true_iff _).mp ambient) (by simpa [got] using cert)

theorem attempt_exact {q : Query} {b : Bool} (hit : attempt q = some b) :
    b = true ↔ Satisfiable q := by
  unfold attempt at hit
  split at hit
  · rename_i cert
    obtain rfl := Option.some.inj hit
    exact iff_of_true rfl (certificate_sound cert)
  · exact Symbolic.attempt_exact hit

end CanonicalResidual.PhaseJoin.GuardPathProjection.ChoiceColourFrame.Interface.Path.Symbolic.Witness
