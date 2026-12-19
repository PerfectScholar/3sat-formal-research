import ResidualTwoPinChoiceChains

namespace CanonicalResidual.ConditionalPartitionParity.Transversal.Range.TwoPin.Copies.Structural.Chains

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.ConditionalPartitionParity.Transversal.Range.TwoPin.Recovery (sameClauses sameClauses_eval)

set_option maxRecDepth 8500
set_option maxHeartbeats 2400000

def topHead (q : Pair × Clause Nat) : List Nat :=
  let p := q.1
  let r := q.2
  let pair := (read r 0,read r 1)
  let direct := pair == ((p.1,false),(p.2,false))
  let reverse := pair == ((p.2,false),(p.1,false))
  if (r.length == 3) && ((direct || reverse) && (read r 2).2) then [(read r 2).1] else []

def findNegative (p : CNF Nat × Nat) : Option (Clause Nat) :=
  p.1.find? fun r => read r 0 == (p.2,false)

def assemblePacket (p : Nat × Clause Nat × Clause Nat) : Packet :=
  ((p.1,(read p.2.1 2).1),read p.2.1 1,read p.2.2 1,read p.2.2 2)

def packetAt (p : CNF Nat × Nat) : List Packet :=
  match findNegative p with
  | none => []
  | some one =>
    match findNegative (p.1,(read one 2).1) with
    | none => []
    | some two => [assemblePacket (p.2,one,two)]

def readPackets (p : Pair × CNF Nat) : List Packet :=
  p.2.flatMap fun r => (topHead (p.1,r)).flatMap fun h => packetAt (p.2,h)

def validates (p : (Pair × CNF Nat) × List Packet) : Bool :=
  fresh p.1.1 p.2 && sameClauses (p.1.2,rebuild p.1.1 p.2)

def recover (p : Pair × CNF Nat) : Option (CNF Nat) :=
  let ks := readPackets p
  if validates (p,ks) then some (sourceRows ks) else none

theorem recover_exact {p : Pair} {g h : CNF Nat} (hit : recover (p,g) = some h) :
    g.Satisfiable ↔ h.Satisfiable := by
  change (if validates ((p,g),readPackets (p,g)) then some (sourceRows (readPackets (p,g))) else none) =
    some h at hit
  split at hit
  · rename_i checked
    obtain rfl := Option.some.inj hit
    have ⟨freshOk,same⟩ := Bool.and_eq_true_iff.mp checked
    exact (exists_congr (sameClauses_eval same)).trans (rebuild_sat freshOk)
  · contradiction

def reduce (p : Pair × CNF Nat) : CNF Nat := (recover p).getD p.2

theorem reduce_exact (p : Pair × CNF Nat) : (reduce p).Satisfiable ↔ p.2.Satisfiable := by
  obtain ⟨s,g⟩ := p
  unfold reduce
  cases hit : recover (s,g)
  · exact Iff.rfl
  · exact (recover_exact hit).symm

def projected (d : Layout) : Sources :=
  let p := d.1.2
  let q := subproblems d
  (reduce (p.1,q.1),reduce (p.2.1,q.2.1),reduce (p.2.2,q.2.2))

theorem projected_exact {g : CNF Nat} {d : Layout} (found : discover g = some d) :
    g.Satisfiable ↔ (projected d).1.Satisfiable ∨ (projected d).2.1.Satisfiable ∨
      (projected d).2.2.Satisfiable := by
  exact (discover_exact found).trans (or_congr (reduce_exact (d.1.2.1,(subproblems d).1)).symm
    (or_congr (reduce_exact (d.1.2.2.1,(subproblems d).2.1)).symm
      (reduce_exact (d.1.2.2.2,(subproblems d).2.2)).symm))

def solve (g : CNF Nat) : Option Bool := (discover g).bind fun d => solveSources (projected d)

theorem solve_exact {g : CNF Nat} {b : Bool} (found : solve g = some b) :
    b = true ↔ g.Satisfiable := by
  unfold solve at found
  cases hit : discover g with
  | none => simp [hit] at found
  | some d =>
      rw [hit,Option.bind_some] at found
      exact (solveSources_exact found).trans (projected_exact hit).symm

end CanonicalResidual.ConditionalPartitionParity.Transversal.Range.TwoPin.Copies.Structural.Chains
