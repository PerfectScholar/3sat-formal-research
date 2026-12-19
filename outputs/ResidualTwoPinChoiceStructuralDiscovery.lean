import ResidualTwoPinChoiceStructural

namespace CanonicalResidual.ConditionalPartitionParity.Transversal.Range.TwoPin.Copies.Structural

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.OppositeBinaryBalance (Assignment)
open CanonicalResidual.ConditionalPartitionParity.Transversal.Range.TwoPin.Recovery
  (sameClauses sameClauses_eval)

set_option maxRecDepth 8500
set_option maxHeartbeats 2350000

def positive (r : Clause Nat) : Bool := r.all Prod.snd

def switchRows (g : CNF Nat) : CNF Nat := g.filter positive

def payload (g : CNF Nat) : CNF Nat := g.filter (fun r => !positive r)

theorem split_eval (g : CNF Nat) (a : Assignment) :
    g.eval a = true ↔ (switchRows g).eval a = true ∧ (payload g).eval a = true := by
  simp only [CNF.eval_eq_true_iff,switchRows,payload,List.mem_filter]
  constructor
  · intro all
    exact ⟨fun _ h => all _ h.1,fun _ h => all _ h.1⟩
  · rintro ⟨x,y⟩ r used
    cases h : positive r
    · exact y r ⟨used,by simp [h]⟩
    · exact x r ⟨used,h⟩

theorem payload_off (g : CNF Nat) : (payload g).eval (fun _ => false) = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r used
  have bad := (List.mem_filter.mp used).2
  change (!positive r) = true at bad
  rw [Bool.not_eq_true'] at bad
  by_contra no
  have all : positive r = true := by
    apply List.all_eq_true.mpr
    intro l member
    cases bit : l.2
    · exact (no ((Clause.eval_eq_true_iff ..).mpr ⟨l,member,bit.symm⟩)).elim
    · rfl
  exact Bool.false_ne_true (bad.symm.trans all)

def column (g : CNF Nat) (i : Nat) : List Nat :=
  (g.map fun r => (read r i).1).dedup

def two (ns : List Nat) : Option Pair :=
  match ns with
  | [x,y] => some (x,y)
  | _ => none

def readSelectors (g : CNF Nat) : Option Selectors := do
  let a ← two (column g 0)
  let b ← two (column g 1)
  let c ← two (column g 2)
  pure (a,b,c)

def touching (ns : List Nat) (r : Clause Nat) : Bool :=
  r.any fun l => ns.contains l.1

def grow (p : CNF Nat × List Nat) : List Nat :=
  (p.2 ++ CNF.vars (p.1.filter (touching p.2))).dedup

theorem mem_grow {f : CNF Nat} {ns : List Nat} {n : Nat} :
    n ∈ grow (f,ns) ↔ n ∈ ns ∨
      ∃ r ∈ f, touching ns r = true ∧ ∃ b : Bool,(n,b) ∈ r := by
  simp only [grow,List.mem_dedup,List.mem_append,CNF.mem_vars,List.mem_filter,and_assoc]

def reach (f : CNF Nat) (p : Pair) : List Nat :=
  let first := grow (f,pairNames p)
  let second := grow (f,first)
  grow (f,second)

def buildLayout (p : CNF Nat × Selectors) : Layout :=
  (p,reach p.1 p.2.1,reach p.1 p.2.2.1,reach p.1 p.2.2.2)

def rawLayout (g : CNF Nat) : Option Layout :=
  (readSelectors (switchRows g)).map fun s => buildLayout (payload g,s)

def layoutTest (p : CNF Nat × Layout) : Bool :=
  sameClauses (switchRows p.1,switchesOf p.2.1.2) && goodLayout p.2

def discover (g : CNF Nat) : Option Layout :=
  (rawLayout g).bind fun d => if layoutTest (g,d) then some d else none

theorem rawLayout_body {g : CNF Nat} {d : Layout} (found : rawLayout g = some d) :
    d.1.1 = payload g := by
  unfold rawLayout at found
  cases selected : readSelectors (switchRows g) with
  | none => simp [selected] at found
  | some s =>
      rw [selected,Option.map_some] at found
      change some (buildLayout (payload g,s)) = some d at found
      obtain rfl := Option.some.inj found
      rfl

theorem discover_reaches {g : CNF Nat} {d : Layout}
    (layout : rawLayout g = some d) (checked : layoutTest (g,d) = true) :
    discover g = some d := by
  simp only [discover,layout,Option.bind_some,checked,ite_true]

theorem discover_exact {g : CNF Nat} {d : Layout} (found : discover g = some d) :
    g.Satisfiable ↔ (subproblems d).1.Satisfiable ∨ (subproblems d).2.1.Satisfiable ∨
      (subproblems d).2.2.Satisfiable := by
  unfold discover at found
  cases layout : rawLayout g with
  | none => simp [layout] at found
  | some x =>
      rw [layout,Option.bind_some] at found
      split at found
      · rename_i ok
        obtain rfl := Option.some.inj found
        have check := Bool.and_eq_true_iff.mp ok
        have body := rawLayout_body layout
        refine (exists_congr (fun a => (split_eval g a).trans ?_)).trans (factor_sat check.2)
        rw [CNF.eval_append,Bool.and_eq_true,body,sameClauses_eval check.1]
      · contradiction

def solve (g : CNF Nat) : Option Bool :=
  (discover g).bind fun d => solveSources (subproblems d)

theorem solve_exact {g : CNF Nat} {b : Bool} (found : solve g = some b) :
    b = true ↔ g.Satisfiable := by
  unfold solve at found
  cases layout : discover g with
  | none => simp [layout] at found
  | some d =>
      rw [layout,Option.bind_some] at found
      exact (solveSources_exact found).trans (discover_exact layout).symm

end CanonicalResidual.ConditionalPartitionParity.Transversal.Range.TwoPin.Copies.Structural
