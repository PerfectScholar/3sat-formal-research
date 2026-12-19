import ResidualImplicationSyndromeOracle
import ResidualSameScopeBinaryClosureNative

namespace CanonicalResidual.ImplicationSyndrome.Binary.Replay

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.SameScopeTrim.BinaryClosure (fastTwo fastTwo_same)
open ParityMajorityCover (Word)

set_option maxHeartbeats 3100000
set_option maxRecDepth 13000

def finiteSAT {n : Nat} (f : CNF (Fin n)) : Bool := fastTwo (f.relabel Fin.val)

theorem finiteSAT_oracle (n : Nat) : SatOracle (finiteSAT (n := n)) := by
  intro f width
  have target : ∀ r ∈ f.relabel Fin.val, r.length ≤ 2 := by
    intro r used
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp used
    rw [Clause.length_relabel]
    exact width c hc
  rw [finiteSAT,fastTwo_same,TwoSAT.solve_eq_true_iff_mem,mem_TwoSAT,and_iff_right target]
  simp only [CNF.Satisfiable,CNF.eval_relabel]
  constructor
  · rintro ⟨a,ha⟩
    exact ⟨a ∘ Fin.val,ha⟩
  · rintro ⟨a,ha⟩
    let b (v : Nat) := if h : v < n then a ⟨v,h⟩ else false
    have reads : b ∘ Fin.val = a := by
      funext i
      exact dite_eq_left i.isLt
    exact ⟨b,reads.symm ▸ ha⟩

def chain : CNF (Fin 6) :=
  (List.finRange 5).flatMap fun i => [[(i.castSucc,false),(i.succ,true)],[(i.castSucc,true),(i.succ,false)]]

def wideBit (a : Word (Fin 6)) : Bool := (List.finRange 5 |>.map (fun j => a j.castSucc)).sum

def pairBits (a : Word (Fin 2)) : Bool := a 0 && a 1

#eval materialize finiteSAT (List.finRange 6) chain (fun _ => false) [0]
#guard materialize finiteSAT (List.finRange 6) chain (fun _ => false) [0] == some (List.finRange 6)
#guard search 1 finiteSAT (List.finRange 6) chain (fun _ => false) wideBit
#guard !search 0 finiteSAT (List.finRange 6) chain (fun _ => false) wideBit

#guard search 2 finiteSAT (List.finRange 2) [] (fun _ => false) pairBits
#guard !search 1 finiteSAT (List.finRange 2) [] (fun _ => false) pairBits
#guard !search 2 finiteSAT (List.finRange 2) [[(0,false),(1,false)]] (fun _ => false) pairBits

end CanonicalResidual.ImplicationSyndrome.Binary.Replay
