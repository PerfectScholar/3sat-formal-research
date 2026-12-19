import ResidualCyclicWindowAffinePortSymmetrySolver

/-! A fixed direction need only transport the unwanted source branch. The
binary projection of that branch determines the permitted shifts on each row. -/
namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin
open AffineAbsorption (State)
open AffineRows (Eqn)
open AffineClauseVolume (Satisfiable pin_holds)
open CanonicalResidual.PinSummary.ExteriorScope
open PortSymmetry (Bits Table Scope Oracle words words_complete get tabulate get_tabulate moveWord
  dot scope translate allowed tableAt allowed_exact)

set_option maxHeartbeats 2300000
set_option maxRecDepth 17000

def source (f : CNF Nat) (l : Literal Nat) : CNF Nat := [l.negate] :: f

theorem source_model (f : CNF Nat) (l : Literal Nat) (a : Nat → Bool) :
    (source f l).eval a = true ↔ a l.1 = !l.2 ∧ f.eval a = true := by
  rcases l with ⟨x,b⟩
  simp [source,CNF.eval_cons,Clause.eval_cons,Clause.eval_nil,Literal.eval,Std.Sat.Literal.negate]

theorem source_width {f : CNF Nat} (thin : ∀ r ∈ f,r.length ≤ 2) (l : Literal Nat) :
    ∀ r ∈ source f l,r.length ≤ 2 := by
  intro r hr
  rcases List.mem_cons.mp hr with rfl | old
  · exact Nat.le_succ 1
  · exact thin r old

def forbidden (r : Clause Nat) : Bits :=
  let first := r.headD (0,false)
  (!first.2,!(r.tail.headD first).2)

theorem forbidden_exact {r : Clause Nat} (width : r.length ≤ 2) (nonempty : r ≠ []) (a : Nat → Bool) :
    r.eval a = false ↔ PortSymmetry.read (scope r) a = forbidden r := by
  rcases r with _ | ⟨⟨x,b⟩,_ | ⟨⟨y,c⟩,tail⟩⟩
  · contradiction
  · cases b <;> cases h : a x <;>
      simp [scope,PortSymmetry.read,forbidden,Clause.eval_cons,Clause.eval_nil,Literal.eval,h]
  · have nil : tail = [] := by simpa using width
    subst tail
    cases b <;> cases c <;> cases hx : a x <;> cases hy : a y <;>
      simp [scope,PortSymmetry.read,forbidden,Clause.eval_cons,Clause.eval_nil,Literal.eval,hx,hy]

theorem move_cancel (w d : Bits) : moveWord (moveWord w d) d = w := by
  rcases w with ⟨x,y⟩
  rcases d with ⟨a,b⟩
  cases x <;> cases y <;> cases a <;> cases b <;> rfl

theorem read_translate (s : Scope) (d a : Nat → Bool) :
    PortSymmetry.read s (translate d a) = moveWord (PortSymmetry.read s a) (PortSymmetry.read s d) := rfl

def avoiding (old : Table) (bad : Bits) : Table :=
  tabulate fun d => !get old (moveWord bad d)

def rowTable (o : Oracle) (r : Clause Nat) : Table :=
  if r.isEmpty then tabulate fun _ => o.1
  else avoiding (tableAt o (scope r)) (forbidden r)

theorem rowTable_exact {f : CNF Nat} (thin : ∀ c ∈ f,c.length ≤ 2)
    {r : Clause Nat} (width : r.length ≤ 2) (d : Nat → Bool) :
    get (rowTable (GuardImplicationTable.build f) r) (PortSymmetry.read (scope r) d) = true ↔
      ∀ a,f.eval a = true → r.eval (translate d a) = true := by
  by_cases empty : r = []
  · subst r
    have dead : (GuardImplicationTable.build f).1 = true ↔ ¬ f.Satisfiable :=
      GuardImplicationTable.conflict_exact thin
    simp only [rowTable,List.isEmpty_nil,ite_true,get_tabulate,dead,Clause.eval_nil,
      Bool.false_eq_true,CNF.Satisfiable]
    exact ⟨fun no a model => no ⟨a,model⟩,fun no ⟨a,model⟩ => no a model⟩
  · have present : r.isEmpty = false := List.isEmpty_eq_false_iff.mpr empty
    simp only [rowTable,present,Bool.false_eq_true,ite_false,avoiding,tableAt,get_tabulate,
      Bool.not_eq_true',Bool.eq_false_iff]
    change (¬ allowed (GuardImplicationTable.build f) (scope r)
        (moveWord (forbidden r) (PortSymmetry.read (scope r) d)) = true) ↔ _
    rw [allowed_exact thin]
    have fail (a : Nat → Bool) : r.eval (translate d a) = false ↔
        PortSymmetry.read (scope r) a = moveWord (forbidden r) (PortSymmetry.read (scope r) d) := by
      rw [forbidden_exact width empty,read_translate]
      exact ⟨fun h => by rw [← h,move_cancel],fun h => by rw [h,move_cancel]⟩
    constructor
    · intro no a model
      cases h : r.eval (translate d a)
      · exact (no ⟨a,model,(fail a).mp h⟩).elim
      · rfl
    · rintro all ⟨a,model,bad⟩
      exact Bool.false_ne_true (((fail a).mpr bad).symm.trans (all a model))

def liveWords (t : Table) : List Bits := words.filter (get t)

def affineTable (t : Table) : Bool := (liveWords t).length != 3

def tests : List (Bits × Bool) := words.flatMap fun w => [(w,false),(w,true)]

def equationsFor (t : Table) : List (Bits × Bool) :=
  tests.filter fun p => words.all fun w => !get t w || (dot p.1 w == p.2)

private theorem compile_finite (t : Table) (w : Bits) :
    affineTable t = true → get t w = (equationsFor t).all (fun p => dot p.1 w == p.2) := by
  rcases t with ⟨⟨a,b⟩,⟨c,d⟩⟩
  rcases w with ⟨x,y⟩
  cases a <;> cases b <;> cases c <;> cases d <;> cases x <;> cases y <;>
    first | exact fun _ => rfl | exact fun h => Bool.noConfusion h

def emitEquation (s : Scope) (p : Bits × Bool) : Eqn :=
  ⟨(PortSymmetry.equation s p.1).vars,p.2⟩

theorem emitEquation_exact (s : Scope) (p : Bits × Bool) (d : Nat → Bool) :
    (emitEquation s p).Holds d ↔ dot p.1 (PortSymmetry.read s d) = p.2 := by
  rcases p with ⟨⟨x,y⟩,b⟩
  cases x <;> cases y <;> cases b <;> cases hx : d s.1 <;> cases hy : d s.2 <;>
    simp [emitEquation,PortSymmetry.equation,AffineEquation.Holds,dot,PortSymmetry.read,hx,hy,
      Bool.add_eq_xor,Bool.zero_eq_false]

def denyWord (s : Scope) (m : Bits) : Clause Nat := [(s.1,!m.1),(s.2,!m.2)]

theorem denyWord_eval (s : Scope) (m : Bits) (d : Nat → Bool) :
    (denyWord s m).eval d = false ↔ PortSymmetry.read s d = m := by
  rcases m with ⟨x,y⟩
  cases x <;> cases y <;> cases hx : d s.1 <;> cases hy : d s.2 <;>
    simp [denyWord,Clause.eval_cons,Clause.eval_nil,Literal.eval,PortSymmetry.read,hx,hy]

abbrev Entry := Scope × Table

def emit (p : Entry) : State :=
  if affineTable p.2 then ((equationsFor p.2).map (emitEquation p.1),[])
  else ([],(words.filter fun m => !get p.2 m).map (denyWord p.1))

theorem emit_exact (p : Entry) (d : Nat → Bool) :
    (emit p).1.Holds d ∧ (emit p).2.eval d = true ↔ get p.2 (PortSymmetry.read p.1 d) = true := by
  by_cases linear : affineTable p.2 = true
  · simp only [emit,linear,ite_true,CNF.eval_nil,and_true,AffineSystem.Holds,List.forall_mem_map,
      emitEquation_exact,compile_finite p.2 (PortSymmetry.read p.1 d) linear,List.all_eq_true,beq_iff_eq]
  · simp only [emit,linear,Bool.false_eq_true,ite_false,AffineSystem.Holds,List.not_mem_nil,false_implies,implies_true,
      true_and,CNF.eval_eq_true_iff,List.forall_mem_map,List.mem_filter]
    constructor
    · intro check
      by_contra! miss
      have off := (denyWord_eval p.1 (PortSymmetry.read p.1 d) d).mpr rfl
      exact Bool.false_ne_true (off.symm.trans (check _ ⟨words_complete _,by simp [miss]⟩))
    · intro good w ⟨_,blocked⟩
      cases h : (denyWord p.1 w).eval d
      · have same := (denyWord_eval p.1 w d).mp h
        rw [← same,good] at blocked
        contradiction
      · rfl

theorem residual_binary (p : Entry) :
    ∀ r ∈ (emit p).2,r.length ≤ 2 := by
  by_cases linear : affineTable p.2 = true
  · simp [emit,linear]
  · intro r hr
    simp only [emit,linear,Bool.false_eq_true,ite_false] at hr
    obtain ⟨w,_,rfl⟩ := List.mem_map.mp hr
    exact Nat.le_refl 2

theorem avoiding_count (old : Table) (bad : Bits) :
    (liveWords (avoiding old bad)).length + (liveWords old).length = 4 := by
  rcases old with ⟨⟨a,b⟩,⟨c,d⟩⟩
  rcases bad with ⟨x,y⟩
  cases a <;> cases b <;> cases c <;> cases d <;> cases x <;> cases y <;> rfl

theorem nonlinear_source_fixed {f : CNF Nat} (thin : ∀ c ∈ f,c.length ≤ 2)
    (r : Clause Nat) (nonlinear : affineTable (rowTable (GuardImplicationTable.build f) r) = false) :
    ∃ w : Bits,∀ a,f.eval a = true → PortSymmetry.read (scope r) a = w := by
  have nonempty : r.isEmpty = false := by
    cases h : r.isEmpty
    · rfl
    · cases bit : (GuardImplicationTable.build f).1 <;>
        simp [rowTable,h,affineTable,liveWords,words,get_tabulate,bit] at nonlinear
  let t := tableAt (GuardImplicationTable.build f) (scope r)
  have count : (liveWords (avoiding t (forbidden r))).length = 3 := by
    simpa [affineTable,rowTable,nonempty,t] using nonlinear
  have one : (liveWords t).length = 1 := by
    have total := avoiding_count t (forbidden r)
    omega
  obtain ⟨w,only⟩ := List.length_eq_one_iff.mp one
  refine ⟨w,fun a model => ?_⟩
  have local_ : get t (PortSymmetry.read (scope r) a) = true := by
    simpa only [t,tableAt,get_tabulate] using
      (allowed_exact thin (scope r) (PortSymmetry.read (scope r) a)).mpr ⟨a,model,rfl⟩
  have inside : PortSymmetry.read (scope r) a ∈ liveWords t :=
    List.mem_filter.mpr ⟨words_complete _,local_⟩
  rw [only] at inside
  exact List.mem_singleton.mp inside

#print axioms rowTable_exact
#print axioms emit_exact
#print axioms nonlinear_source_fixed

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask
