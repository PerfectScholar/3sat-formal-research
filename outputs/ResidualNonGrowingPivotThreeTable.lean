import ResidualNonGrowingPivotModeThreePorts
import ResidualNonGrowingPivotModeInterfaceGlue
import ResidualCNFParityEliminationSupportProjection

namespace CanonicalResidual.NonGrowingPivot.Overlap.PairModes.Interfaces.ThreeTable

open Cslib.Logic.PL Cslib.Complexity
open ParityElimination (ParityLiteral ParityCNF parityEval)

set_option maxHeartbeats 1600000

abbrev Face := Bool × Bool
abbrev Profile := Face × Face
abbrev Scope := Nat × (Nat × Nat)
abbrev Code := List (List (Face × Bool))

def faces : List Face := [(false,false),(false,true),(true,false),(true,true)]

def read (m : Profile) (f : Face) : Bool :=
  if f.1 then if f.2 then m.2.2 else m.2.1
  else if f.2 then m.1.2 else m.1.1

def allowed (m : Profile) : List Face := faces.filter (read m)

def observation (mask f : Face) : Bool :=
  (mask.1 && f.1) + (mask.2 && f.2)

def masks : List Face := [(true,false),(false,true),(true,true)]

def writeCode (m : Profile) : Code :=
  let live := allowed m
  if live.isEmpty then [[]] else
    if live.length == 3 then
      let dead := faces.find? fun p => !read m p
      dead.elim [] (fun p => [[((true,false),!p.1),((false,true),!p.2)]])
    else
      let first := live.headD (false,false)
      ((masks.filterMap fun mask =>
        let bit := observation mask first
        if live.all (fun f => observation mask f == bit) then some [(mask,bit)] else none).take 2)

def evalCode (c : Code) (f : Face) : Bool :=
  c.all fun row => row.any fun l => observation l.1 f == l.2

theorem writeCode_exact (m : Profile) (f : Face) :
    evalCode (writeCode m) f = read m f := by
  have checked : ∀ m : Profile, ∀ f : Face, evalCode (writeCode m) f = read m f := by
    decide +kernel
  exact checked m f

theorem nonAffine_code (m : Profile) :
    (writeCode m).any (fun r => r.length == 2) = true ↔ (allowed m).length = 3 := by
  have checked : ∀ m : Profile,
      (writeCode m).any (fun r => r.length == 2) = true ↔ (allowed m).length = 3 := by
    decide +kernel
  exact checked m

theorem at_most_two_rows (m : Profile) : (writeCode m).length ≤ 2 := by
  have checked : ∀ m : Profile, (writeCode m).length ≤ 2 := by decide +kernel
  exact checked m

def face (p : Scope) (a : Nat → Bool) : Face :=
  (a p.1 + a p.2.1,a p.1 + a p.2.2)

def branchProbe (fs : XORSAT.System × XORSAT.System) (p : Scope) (f : Face) : Bool :=
  let x := difference p.1 p.2.1 f.1
  let y := difference p.1 p.2.2 f.2
  XORSAT.solve (x :: y :: fs.1) || XORSAT.solve (x :: y :: fs.2)

def table (g : Bank) (p : Scope) : Profile :=
  let fs := (fiber true g,fiber false g)
  let probe := branchProbe fs p
  ((probe (false,false),probe (false,true)),(probe (true,false),probe (true,true)))

private theorem test_branch (g : Bank) (p : Scope) (f : Face) (b : Bool) :
    XORSAT.solve (difference p.1 p.2.1 f.1 :: difference p.1 p.2.2 f.2 :: fiber b g) = true ↔
      ∃ a : Nat → Bool, face p a = f ∧ (encode g).eval a = true ∧ ∀ e ∈ g, mode a e.1 = b := by
  rw [XORSAT.solve_eq_true_iff]
  unfold XORSAT.Satisfiable
  apply exists_congr
  intro a
  have split : AffineSystem.Holds (difference p.1 p.2.1 f.1 :: difference p.1 p.2.2 f.2 :: fiber b g) a ↔
      (difference p.1 p.2.1 f.1).Holds a ∧ (difference p.1 p.2.2 f.2).Holds a ∧ (fiber b g).Holds a := by
    simp [AffineSystem.Holds]
  rw [split,fiber_exact]
  rcases f with ⟨x,y⟩
  simp only [difference,AffineEquation.Holds,face,Prod.mk.injEq,List.map_cons,List.map_nil,
    List.sum_cons,List.sum_nil,add_zero]
  tauto

theorem table_exact (g : Bank) (p : Scope) (f : Face) :
    read (table g p) f = true ↔ ∃ a : Nat → Bool, Phase g a ∧ face p a = f := by
  have selected : read (table g p) f = branchProbe (fiber true g,fiber false g) p f := by
    rcases f with ⟨x,y⟩
    cases x <;> cases y <;> rfl
  rw [selected]
  unfold branchProbe
  rw [Bool.or_eq_true_iff,test_branch _ _ _ true,test_branch _ _ _ false]
  constructor
  · rintro (⟨a,port,yes,mode⟩ | ⟨a,port,yes,mode⟩)
    · exact ⟨a,⟨yes,true,mode⟩,port⟩
    · exact ⟨a,⟨yes,false,mode⟩,port⟩
  · rintro ⟨a,⟨yes,b,mode⟩,port⟩
    cases b
    · exact .inr ⟨a,port,yes,mode⟩
    · exact .inl ⟨a,port,yes,mode⟩

private theorem flip_face (p : Scope) (a : Nat → Bool) : face p (fun v => !a v) = face p a := by
  cases x : a p.1 <;> cases y : a p.2.1 <;> cases z : a p.2.2 <;> simp [face,x,y,z,Bool.add_eq_xor]

private theorem align (p : Scope) (a w : Nat → Bool) (same : face p w = face p a)
    (root : w p.1 = a p.1) : ∀ v ∈ [p.1,p.2.1,p.2.2], w v = a v := by
  obtain ⟨near,far⟩ := Prod.mk.inj same
  change w p.1 + w p.2.1 = a p.1 + a p.2.1 at near
  change w p.1 + w p.2.2 = a p.1 + a p.2.2 at far
  rw [root] at near far
  intro v used
  rcases List.mem_cons.mp used with rfl | next
  · exact root
  rcases List.mem_cons.mp next with rfl | last
  · exact add_left_cancel near
  · obtain rfl := List.mem_singleton.mp last
    exact add_left_cancel far

theorem table_extension (g : Bank) (p : Scope) (a : Nat → Bool) :
    read (table g p) (face p a) = true ↔
      ∃ w : Nat → Bool, Phase g w ∧ ∀ v ∈ [p.1,p.2.1,p.2.2], w v = a v := by
  rw [table_exact]
  constructor
  · rintro ⟨w,h,same⟩
    by_cases root : w p.1 = a p.1
    · exact ⟨w,h,align p a w same root⟩
    · have flipped : (!w p.1) = a p.1 := by
        cases ew : w p.1 <;> cases ea : a p.1 <;> simp_all
      exact ⟨fun v => !w v,toggle_phase h,align p a _ ((flip_face ..).trans same) flipped⟩
  · rintro ⟨w,h,agrees⟩
    exact ⟨w,h,by
      have h0 := agrees p.1 (by simp)
      have h1 := agrees p.2.1 (by simp)
      have h2 := agrees p.2.2 (by simp)
      simp [face,h0,h1,h2]⟩

def namesFor (p : Scope) (m : Face) : List Nat :=
  if m.1 then if m.2 then [p.2.1,p.2.2] else [p.1,p.2.1]
  else if m.2 then [p.1,p.2.2] else []

def lowerLit (p : Scope) (l : Face × Bool) : ParityLiteral := (namesFor p l.1,l.2)

def lower (p : Scope) (c : Code) : ParityCNF :=
  c.map (List.map (lowerLit p))

private theorem lower_observation (p : Scope) (m : Face) (a : Nat → Bool) :
    ParityElimination.evalSupport (namesFor p m) a = observation m (face p a) := by
  rcases m with ⟨x,y⟩
  cases x <;> cases y
  · rfl
  · change a p.1 + (a p.2.2 + 0) = 0 + (a p.1 + a p.2.2)
    simp only [add_zero,zero_add]
  · change a p.1 + (a p.2.1 + 0) = (a p.1 + a p.2.1) + 0
    simp only [add_zero]
  · simp [namesFor,ParityElimination.evalSupport,observation,face]
    calc
      a p.2.1 + a p.2.2 = (a p.1 + a p.1) + (a p.2.1 + a p.2.2) := by
        rw [BooleanRing.add_self,zero_add]
      _ = _ := by ac_rfl

theorem lower_exact (p : Scope) (c : Code) (a : Nat → Bool) :
    parityEval (lower p c) a = evalCode c (face p a) := by
  simp [parityEval,lower,evalCode,lowerLit,List.all_map,List.any_map,Function.comp_def,lower_observation]

def threeSummary (g : Bank) (p : Scope) : ParityCNF :=
  lower p (writeCode (table g p))

theorem threeSummary_exact (g : Bank) (p : Scope) (a : Nat → Bool) :
    parityEval (threeSummary g p) a = true ↔
      ∃ w : Nat → Bool, Phase g w ∧ ∀ v ∈ [p.1,p.2.1,p.2.2], w v = a v := by
  rw [threeSummary,lower_exact,writeCode_exact,table_extension]

end CanonicalResidual.NonGrowingPivot.Overlap.PairModes.Interfaces.ThreeTable
