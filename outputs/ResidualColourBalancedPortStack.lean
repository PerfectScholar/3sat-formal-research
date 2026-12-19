import ResidualColourBalancedPortVisit

/-! An explicit continuation stack for the balanced two-port recursion. -/
namespace CanonicalResidual.ColourApexFold.BalancedPort

open TwoPortProjection (rewrite)
open TwoPortProjection.Discovery (Region)

abbrev Frame := (Graph × Region) × Option Bool
abbrev Command := Graph ⊕ Verdict
abbrev State := Command × List Frame

def ask (g : Graph) (stack : List Frame) : State := (.inl g,stack)
def reply (v : Verdict) (stack : List Frame) : State := (.inr v,stack)

def tick (base : Oracle) (s : State) : State :=
  match s.1 with
  | .inl g =>
    match locate g with
    | none => reply (base g) s.2
    | some cut => ask (regionGraph g cut true) (((g,cut),none)::s.2)
  | .inr result =>
    match s.2 with
    | [] => s
    | ((g,cut),entered)::rest =>
      match result with
      | none => reply none rest
      | some vote =>
        match entered with
        | none => ask (regionGraph g cut false) (((g,cut),some vote)::rest)
        | some same =>
          match rewrite g cut.1 cut.2 same vote with
          | none => reply (some false) rest
          | some next => ask next rest

def Follows (base : Oracle) (n : Nat) (first last : State) : Prop :=
  (tick base)^[n] first = last

theorem follows_tick (base : Oracle) (s : State) : Follows base 1 s (tick base s) := by
  simp [Follows]

theorem follows_then {base : Oracle} {i j : Nat} {a b c : State}
    (first : Follows base i a b) (last : Follows base j b c) : Follows base (i+j) a c := by
  unfold Follows at *
  rw [Nat.add_comm i j,Function.iterate_add_apply,first,last]

theorem walk_finishes (base : Oracle) (g : Graph) (stack : List Frame) :
    ∃ t ≤ 3*(visit base g).2, Follows base t (ask g stack) (reply (visit base g).1 stack) := by
  induction g using (measure (fun x : Graph => x.1.length)).wf.induction generalizing stack with
  | h g ih =>
    cases entry : locate g with
    | none =>
      have done : visit base g = (base g,1) := by rw [visit.eq_def,entry]
      refine ⟨1,by rw [done]; change 1 ≤ 3; decide,?_⟩
      simpa only [done,tick,ask,entry] using follows_tick base (ask g stack)
    | some cut =>
      have valid := locate_valid entry
      let sameFrame : Frame := ((g,cut),none)
      let s := visit base (regionGraph g cut true)
      obtain ⟨t,fast,seen⟩ := ih _ (phase_smaller valid true) (sameFrame::stack)
      have enter : tick base (ask g stack) = ask (regionGraph g cut true) (sameFrame::stack) := by
        simp [tick,ask,sameFrame,entry]
      have visitSame : Follows base (1+t) (ask g stack) (reply s.1 (sameFrame::stack)) :=
        follows_then (enter ▸ follows_tick base (ask g stack)) seen
      cases ans : s.1 with
      | none =>
        have run : visit base g = (none,1+s.2) := by
          rw [visit.eq_def,entry]
          simp only [s,ans]
        have pop : tick base (reply s.1 (sameFrame::stack)) = reply none stack := by
          simp [tick,reply,sameFrame,ans]
        refine ⟨1+t+1,by rw [run]; change t ≤ 3*s.2 at fast; omega,?_⟩
        simpa only [run] using follows_then visitSame (pop ▸ follows_tick base (reply s.1 (sameFrame::stack)))
      | some same =>
        let diffFrame : Frame := ((g,cut),some same)
        let d := visit base (regionGraph g cut false)
        obtain ⟨u,quick,look⟩ := ih _ (phase_smaller valid false) (diffFrame::stack)
        have send : tick base (reply s.1 (sameFrame::stack)) =
            ask (regionGraph g cut false) (diffFrame::stack) := by
          simp [tick,reply,sameFrame,diffFrame,ans]
        have visitBoth : Follows base (1+t+1+u) (ask g stack) (reply d.1 (diffFrame::stack)) :=
          follows_then (follows_then visitSame (send ▸ follows_tick base (reply s.1 (sameFrame::stack)))) look
        have fast' : t ≤ 3*s.2 := fast
        have quick' : u ≤ 3*d.2 := quick
        cases other : d.1 with
        | none =>
          have run : visit base g = (none,1+s.2+d.2) := by
            rw [visit.eq_def,entry]
            simp only [s,d,ans,other]
          have pop : tick base (reply d.1 (diffFrame::stack)) = reply none stack := by
            simp [tick,reply,diffFrame,other]
          refine ⟨1+t+1+u+1,by rw [run]; omega,?_⟩
          simpa only [run] using follows_then visitBoth (pop ▸ follows_tick base (reply d.1 (diffFrame::stack)))
        | some diff =>
          cases rest : rewrite g cut.1 cut.2 same diff with
          | none =>
            have run : visit base g = (some false,1+s.2+d.2) := by
              rw [visit.eq_def,entry]
              simp only [s,d,ans,other]
              rw [rest]
            have pop : tick base (reply d.1 (diffFrame::stack)) = reply (some false) stack := by
              simp [tick,reply,diffFrame,other,rest]
            refine ⟨1+t+1+u+1,by rw [run]; omega,?_⟩
            simpa only [run] using follows_then visitBoth (pop ▸ follows_tick base (reply d.1 (diffFrame::stack)))
          | some next =>
            obtain ⟨v,fits,left⟩ := ih _ (remainder_smaller valid rest) stack
            have run : visit base g = ((visit base next).1,1+s.2+d.2+(visit base next).2) := by
              rw [visit.eq_def,entry]
              simp only [s,d,ans,other]
              rw [rest]
            have pop : tick base (reply d.1 (diffFrame::stack)) = ask next stack := by
              simp [tick,reply,diffFrame,other,rest]
            refine ⟨1+t+1+u+1+v,by rw [run]; omega,?_⟩
            simpa only [run] using
              follows_then (follows_then visitBoth (pop ▸ follows_tick base (reply d.1 (diffFrame::stack)))) left

def fuel (g : Graph) : Nat := 3*budget g.1.length

def execute (base : Oracle) (g : Graph) : State :=
  (tick base)^[fuel g] (ask g [])

theorem execute_agrees (base : Oracle) (g : Graph) :
    execute base g = reply (visit base g).1 [] := by
  obtain ⟨t,spent,walk⟩ := walk_finishes base g []
  have enough := spent.trans (Nat.mul_le_mul_left _ (visit_budget base g))
  have wait : Follows base (fuel g-t) (reply (visit base g).1 []) (reply (visit base g).1 []) :=
    Function.iterate_fixed (by rfl) _
  have steps : t+(fuel g-t) = fuel g := Nat.add_sub_of_le enough
  change Follows base (fuel g) (ask g []) (reply (visit base g).1 [])
  simpa only [steps] using follows_then walk wait

open Cslib.Complexity Turing.MultiTapeTM

abbrev EncName := encNat
abbrev EncNames := encList EncName
abbrev EncPorts := TileKeys.encPorts
abbrev EncGraph := TileKeys.encNetwork
abbrev EncRegion := encPair EncPorts EncNames
abbrev EncVerdict := encOption encBool
abbrev EncFrame := encPair (encPair EncGraph EncRegion) EncVerdict
abbrev EncStack := encList EncFrame
abbrev EncCommand := encSum EncGraph EncVerdict
abbrev EncState := encPair EncCommand EncStack

end CanonicalResidual.ColourApexFold.BalancedPort
