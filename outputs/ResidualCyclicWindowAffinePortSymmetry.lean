import ResidualCyclicWindowAffineRegionalFeedbackSolver
import ResidualAffineClauseRepairNative

/-! Exact translation symmetries of a binary scaffold can be assembled from
its projections onto the scopes of its own clauses. -/
namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.PortSymmetry

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin
open AffineRows (Eqn)
open CanonicalResidual.PinSummary.ExteriorScope
open CanonicalResidual.BinaryFrameMonomials.SharedProjection (clauseCheck clauseCheck_exact)

set_option maxHeartbeats 2400000
set_option maxRecDepth 17000

abbrev Bits := Bool × Bool
abbrev Table := Bits × Bits
abbrev Scope := Nat × Nat
abbrev Oracle := GuardImplicationTable.Oracle

def words : List Bits := [(false,false),(false,true),(true,false),(true,true)]

theorem words_complete (w : Bits) : w ∈ words := by
  rcases w with ⟨a,b⟩
  cases a <;> cases b <;> decide

def tabulate (test : Bits → Bool) : Table :=
  ((test (false,false),test (false,true)),(test (true,false),test (true,true)))

def get (t : Table) (w : Bits) : Bool :=
  let half := if w.1 then t.2 else t.1
  if w.2 then half.2 else half.1

@[simp] theorem get_tabulate (test : Bits → Bool) (w : Bits) : get (tabulate test) w = test w := by
  rcases w with ⟨a,b⟩
  cases a <;> cases b <;> rfl

def moveWord (w m : Bits) : Bits := (m.1 + w.1,m.2 + w.2)

def dot (d m : Bits) : Bool := (d.1 && m.1) + (d.2 && m.2)

def preserves (t : Table) (m : Bits) : Bool :=
  words.all fun w => get t w == get t (moveWord w m)

def normals (t : Table) : List Bits :=
  words.filter fun d => words.all fun m => !preserves t m || !dot d m

theorem preserves_exact (t : Table) (m : Bits) :
    preserves t m = true ↔ ∀ w,get t w = get t (moveWord w m) := by
  simp only [preserves,List.all_eq_true,beq_iff_eq]
  exact ⟨fun law w => law w (words_complete w),fun law w _ => law w⟩

private theorem finite_annihilator (t : Table) (m : Bits) :
    preserves t m = (normals t).all (fun d => !dot d m) := by
  rcases t with ⟨⟨a,b⟩,⟨c,d⟩⟩
  rcases m with ⟨u,v⟩
  cases a <;> cases b <;> cases c <;> cases d <;> cases u <;> cases v <;> rfl

theorem normals_exact (t : Table) (m : Bits) :
    preserves t m = true ↔ ∀ d ∈ normals t,dot d m = false := by
  rw [finite_annihilator]
  simp only [List.all_eq_true,Bool.not_eq_true']

def scope (r : Clause Nat) : Scope :=
  let head := r.headD (0,false)
  (head.1,(r.tail.headD head).1)

theorem scope_covers {r : Clause Nat} (thin : r.length ≤ 2) {l : Literal Nat} (hl : l ∈ r) :
    l.1 = (scope r).1 ∨ l.1 = (scope r).2 := by
  rcases r with _ | ⟨x,_ | ⟨y,tail⟩⟩
  · cases hl
  · simpa [scope] using congrArg Prod.fst (List.mem_singleton.mp hl)
  · have nil : tail = [] := by simpa using thin
    subst tail
    rcases List.mem_cons.mp hl with rfl | hl
    · exact Or.inl rfl
    · cases List.mem_singleton.mp hl
      exact Or.inr rfl

def read (s : Scope) (a : Nat → Bool) : Bits := (a s.1,a s.2)

def translate (m a : Nat → Bool) (v : Nat) : Bool := m v + a v

theorem translate_twice (m a : Nat → Bool) : translate m (translate m a) = a := by
  funext v
  unfold translate
  cases m v <;> cases a v <;> rfl

def allowed (o : Oracle) (s : Scope) (w : Bits) : Bool :=
  !clauseCheck o [(s.1,!w.1),(s.2,!w.2)]

def tableAt (o : Oracle) (s : Scope) : Table := tabulate (allowed o s)

theorem allowed_exact {f : CNF Nat} (thin : ∀ r ∈ f,r.length ≤ 2) (s : Scope) (w : Bits) :
    allowed (GuardImplicationTable.build f) s w = true ↔ ∃ a,f.eval a = true ∧ read s a = w := by
  rw [allowed,Bool.not_eq_true',Bool.eq_false_iff]
  change (¬ clauseCheck (GuardImplicationTable.build f) [(s.1,!w.1),(s.2,!w.2)] = true) ↔ _
  rw [clauseCheck_exact thin [(s.1,!w.1),(s.2,!w.2)] (Nat.le_refl 2)]
  have failure (a : Nat → Bool) :
      Clause.eval a [(s.1,!w.1),(s.2,!w.2)] = false ↔ read s a = w := by
    rcases w with ⟨u,v⟩
    cases hu : a s.1 <;> cases hv : a s.2 <;> cases u <;> cases v <;>
      simp [Clause.eval_cons,Clause.eval_nil,Literal.eval,hu,hv,read]
  constructor
  · intro h
    by_contra no
    apply h
    intro a model
    cases seen : Clause.eval a [(s.1,!w.1),(s.2,!w.2)]
    · exact (no ⟨a,model,(failure a).mp seen⟩).elim
    · rfl
  · rintro ⟨a,model,word⟩ h
    exact Bool.false_ne_true (((failure a).mpr word).symm.trans (h a model))

def equation (s : Scope) (d : Bits) : Eqn :=
  ⟨(if d.1 then [s.1] else []) ++ (if d.2 then [s.2] else []),false⟩

theorem equation_exact (s : Scope) (d : Bits) (m : Nat → Bool) :
    (equation s d).Holds m ↔ dot d (read s m) = false := by
  rcases d with ⟨a,b⟩
  cases a <;> cases b <;> cases h₁ : m s.1 <;> cases h₂ : m s.2 <;>
    simp [equation,AffineEquation.Holds,dot,read,h₁,h₂,Bool.add_eq_xor,Bool.zero_eq_false]

def onScope (o : Oracle) (s : Scope) : XORSAT.System :=
  (normals (tableAt o s)).map (equation s)

def scopes (f : CNF Nat) : List Scope := (f.map scope).dedup

def board (f : CNF Nat) : XORSAT.System :=
  let o := GuardImplicationTable.build f
  (scopes f).flatMap (onScope o)

def Symmetry (f : CNF Nat) (m : Nat → Bool) : Prop :=
  ∀ a,f.eval a = true → f.eval (translate m a) = true

theorem board_local (f : CNF Nat) (m : Nat → Bool) :
    (board f).Holds m ↔ ∀ r ∈ f,preserves (tableAt (GuardImplicationTable.build f) (scope r))
      (read (scope r) m) = true := by
  simp only [board,AffineSystem.Holds,List.forall_mem_flatMap,scopes,List.mem_dedup,
    onScope,List.forall_mem_map,equation_exact,normals_exact]

theorem preserves_projection {f : CNF Nat} {m : Nat → Bool}
    (thin : ∀ r ∈ f,r.length ≤ 2) (symm : Symmetry f m) (s : Scope) :
    preserves (tableAt (GuardImplicationTable.build f) s) (read s m) = true := by
  apply (preserves_exact ..).mpr
  intro w
  have rw_move (a : Nat → Bool) : read s (translate m a) = moveWord (read s a) (read s m) := rfl
  have undo (u : Bits) : moveWord (moveWord u (read s m)) (read s m) = u := by
    rcases u with ⟨x,y⟩
    unfold moveWord read
    cases x <;> cases y <;> cases m s.1 <;> cases m s.2 <;> rfl
  simp only [tableAt,get_tabulate]
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro present
    obtain ⟨a,model,equal⟩ := (allowed_exact thin s w).mp present
    exact (allowed_exact thin s _).mpr ⟨translate m a,symm a model,by rw [rw_move,equal]⟩
  · intro present
    obtain ⟨a,model,equal⟩ := (allowed_exact thin s _).mp present
    exact (allowed_exact thin s w).mpr ⟨translate m a,symm a model,by rw [rw_move,equal,undo]⟩

theorem board_exact {f : CNF Nat} (thin : ∀ r ∈ f,r.length ≤ 2) (m : Nat → Bool) :
    (board f).Holds m ↔ Symmetry f m := by
  constructor
  · intro cert a model
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r hr
    let s := scope r
    have word : allowed (GuardImplicationTable.build f) s (read s a) = true :=
      (allowed_exact thin s _).mpr ⟨a,model,rfl⟩
    have transported : allowed (GuardImplicationTable.build f) s (read s (translate m a)) = true := by
      have stable := (preserves_exact ..).mp ((board_local f m).mp cert r hr) (read s a)
      have equal : allowed (GuardImplicationTable.build f) s (read s a) =
          allowed (GuardImplicationTable.build f) s (read s (translate m a)) := by
        rw [show read s (translate m a) = moveWord (read s a) (read s m) from rfl]
        simpa only [tableAt,get_tabulate,s] using stable
      exact equal.symm.trans word
    obtain ⟨b,sat,agree⟩ := (allowed_exact thin s _).mp transported
    have same : r.eval (translate m a) = r.eval b := by
      apply Clause.eval_congr
      intro l hl
      rcases scope_covers (thin r hr) hl with first | second
      · rw [first]
        exact (congrArg Prod.fst agree).symm
      · rw [second]
        exact (congrArg Prod.snd agree).symm
    exact same.trans ((CNF.eval_eq_true_iff ..).mp sat r hr)
  · intro symm
    exact (board_local f m).mpr fun r _ => preserves_projection thin symm (scope r)

#print axioms allowed_exact
#print axioms normals_exact
#print axioms board_exact

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.PortSymmetry
