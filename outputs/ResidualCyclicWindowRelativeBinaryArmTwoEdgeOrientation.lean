
import ResidualCyclicWindowRelativeBinaryArmTwoEdgeBoundaryNative

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin
open AffineAbsorption (State)
open AffineClauseVolume (Satisfiable)

set_option maxHeartbeats 3500000
set_option maxRecDepth 15000

def atPath (n : Nat) (phase : Bool) (i : Nat) : CNF Nat :=
  let w := size n + middle i
  [[(left i,false),(w,phase)],[(right i,false),(w,!phase)],[(middle i,false),(w,true)]]

def oppositeGuard (phase : Bool) : Nat := if phase then 1 else 0

def formula (n : Nat) (phase : Bool) : CNF Nat :=
  [(oppositeGuard phase,false)] :: (List.range n).flatMap (atPath n phase)

def conditioned (n : Nat) (phase : Bool) (g : Rows) : State :=
  (pin (size n) phase :: g, formula n phase)

def reduced (n : Nat) (phase : Bool) (g : Rows) : State :=
  AffineRelativeBasis.project (conditioned n phase g)

def Supported (s : State) : Prop :=
  s.2 = board (size (Boundary.header s)) ∧
    ∀ a, s.1.Holds a → (topology (Boundary.header s)).Holds a

def recognized (s : State) : Bool :=
  let n := Boundary.header s
  decide (s.2 = board (size n)) && Implication.implies (s.1,topology n)

theorem recognized_exact (s : State) : recognized s = true ↔ Supported s := by
  simp only [recognized, Supported, Bool.and_eq_true, decide_eq_true_eq, Implication.implies_exact]

theorem recognized_of_implication {s : State} {n : Nat} (shape : s.2 = board (size n))
    (forces : ∀ a, s.1.Holds a → (topology n).Holds a) : recognized s = true := by
  apply (recognized_exact s).mpr
  unfold Supported
  rw [Boundary.header_eq shape]
  exact ⟨shape,forces⟩

private theorem pair_value (a : Nat → Bool) (u w : Nat) (b : Bool) :
    Clause.eval a [(u,false),(w,b)] = true ↔ (a u = true → a w = b) := by
  cases hu : a u <;> cases hw : a w <;> cases b <;>
    simp [Clause.eval_cons, Literal.eval, hu, hw]

private theorem unit_value (a : Nat → Bool) (v : Nat) :
    Clause.eval a [(v,false)] = true ↔ a v = false := by
  cases hv : a v <;> simp [Clause.eval_cons, Literal.eval, hv]

theorem formula_exact (n : Nat) (phase : Bool) (a : Nat → Bool) :
    (formula n phase).eval a = true ↔ a (oppositeGuard phase) = false ∧
      ∀ i < n, let w := a (size n+middle i)
      (a (left i) = true → w = phase) ∧
      (a (right i) = true → w = !phase) ∧
      (a (middle i) = true → w = true) := by
  rw [formula, CNF.eval_cons, Bool.and_eq_true, unit_value, CNF.eval_flatMap_eq_true_iff]
  simp only [List.mem_range, atPath, CNF.eval_cons, CNF.eval_nil, Bool.and_eq_true,
    pair_value, and_true]

private theorem terminal_scope (n : Nat) : 0 < size n ∧ 1 < size n := by
  unfold size
  omega

private theorem all_slots {n v : Nat} (hv : v < size n) :
    v = 0 ∨ v = 1 ∨ ∃ i < n, v = left i ∨ v = right i ∨ v = middle i := by
  by_cases small : v < 2
  · omega
  · let i := (v-2)/3
    have q : v = 3*i+2 ∨ v = 3*i+3 ∨ v = 3*i+4 := by dsimp [i]; omega
    unfold size at hv
    exact .inr (.inr ⟨i, by dsimp [i]; omega, q⟩)

private theorem sameBit (x y : Bool) : (!(x ^^ y)) = true ↔ x = y := by
  cases x <;> cases y <;> decide

private theorem oriented_ends {n : Nat} {phase : Bool} {a : Nat → Bool}
    (start : a (size n) = phase) (distinct : a (size n) ≠ a (size n+1)) :
    a (size n+1) = !phase := by
  cases phase <;> simpa [start] using distinct

theorem board_in_orientation {n : Nat} {phase : Bool} {a : Nat → Bool}
    (wires : (topology n).Holds a) (start : a (size n) = phase) :
    (board (size n)).eval a = true ↔ (formula n phase).eval a = true := by
  obtain ⟨different,wired⟩ := (topology_exact n a).mp wires
  have finish := oriented_ends start different
  have link (i : Nat) (hi : i < n) :
      (a (size n+left i) = true ↔ a (size n+middle i) = phase) ∧
      (a (size n+right i) = true ↔ a (size n+middle i) = !phase) := by
    obtain ⟨l,r⟩ := wired i hi
    simp only [l,r,start,finish,sameBit,eq_comm (a := phase),iff_self,and_self]
  rw [board_exact, formula_exact]
  constructor
  · intro old
    refine ⟨?_, ?_⟩
    · apply Bool.eq_false_iff.mpr
      intro active
      cases phase with
      | false =>
        have on := old 0 (terminal_scope n).1 active
        rw [Nat.add_zero,start] at on
        cases on
      | true =>
        have on := old 1 (terminal_scope n).2 active
        rw [finish] at on
        cases on
    · intro i inside
      obtain ⟨l,r,m⟩ := guard_lt inside
      obtain ⟨le,re⟩ := link i inside
      exact ⟨fun on => le.mp (old _ l on),fun on => re.mp (old _ r on),old _ m⟩
  · rintro ⟨endOff, paths⟩ v range active
    rcases all_slots range with rfl | rfl | ⟨i,inside,rfl | rfl | rfl⟩
    · rw [Nat.add_zero,start]
      cases phase with
      | false => exact (Bool.noConfusion (endOff.symm.trans active))
      | true => rfl
    · rw [finish]
      cases phase with
      | false => rfl
      | true => exact (Bool.noConfusion (endOff.symm.trans active))
    · exact (link i inside).1.mpr ((paths i inside).1 active)
    · exact (link i inside).2.mpr ((paths i inside).2.1 active)
    · exact (paths i inside).2.2 active

theorem formula_count (n : Nat) (phase : Bool) : (formula n phase).length = 3*n+1 := by
  have count (xs : List Nat) : (xs.flatMap (atPath n phase)).length = 3*xs.length := by
    induction xs with
    | nil => rfl
    | cons i tail old => simp [atPath,old]; omega
  simp [formula,count]

theorem formula_width (n : Nat) (phase : Bool) : ∀ c ∈ formula n phase, c.length ≤ 2 := by
  intro c h
  rcases List.mem_cons.mp h with rfl | h
  · exact Nat.le_succ _
  · obtain ⟨i,_,seen⟩ := List.mem_flatMap.mp h
    simp only [atPath,List.mem_cons,List.not_mem_nil,or_false] at seen
    rcases seen with rfl | rfl | rfl <;> exact le_rfl

theorem formula_scope {n : Nat} {phase : Bool} {v : Nat} (used : v ∈ (formula n phase).vars) :
    v < size n ∨ ∃ i < n, v = size n+middle i := by
  obtain ⟨c,h,b,hb⟩ := CNF.mem_vars.mp used
  rcases List.mem_cons.mp h with rfl | h
  · simp at hb
    have lo : oppositeGuard phase < size n := by
      cases phase
      · exact (terminal_scope n).1
      · exact (terminal_scope n).2
    exact .inl (hb.1.symm ▸ lo)
  · obtain ⟨i,seen,whereAt⟩ := List.mem_flatMap.mp h
    have hi := List.mem_range.mp seen
    obtain ⟨l,r,m⟩ := guard_lt hi
    simp only [atPath,List.mem_cons,List.not_mem_nil,or_false] at whereAt
    rcases whereAt with rfl | rfl | rfl <;>
      rcases List.mem_pair.mp hb with val | val
    · have eq : v = left i := congrArg Prod.fst val
      exact .inl (eq.symm ▸ l)
    · exact .inr ⟨i,hi,congrArg Prod.fst val⟩
    · have eq : v = right i := congrArg Prod.fst val
      exact .inl (eq.symm ▸ r)
    · exact .inr ⟨i,hi,congrArg Prod.fst val⟩
    · have eq : v = middle i := congrArg Prod.fst val
      exact .inl (eq.symm ▸ m)
    · exact .inr ⟨i,hi,congrArg Prod.fst val⟩

def ErasedTarget (n v : Nat) : Prop :=
  v = size n ∨ v = size n+1 ∨
    ∃ i < n, v = size n+left i ∨ v = size n+right i

theorem erased_not_read {n v : Nat} (erase : ErasedTarget n v) (phase : Bool) :
    v ∉ (formula n phase).vars := by
  intro read
  rcases formula_scope read with small | ⟨j,hj,eq⟩
  · rcases erase with rfl | rfl | ⟨i,hi,rfl | rfl⟩ <;> omega
  · unfold middle at eq
    rcases erase with h | h | ⟨i,hi,h | h⟩
    · omega
    · omega
    · unfold left at h
      omega
    · unfold right at h
      omega

theorem reduced_forgets {n v : Nat} (erase : ErasedTarget n v) (phase : Bool) (g : Rows) :
    ∀ e ∈ (reduced n phase g).1, v ∉ e.vars := by
  let h := conditioned n phase g
  let hidden := AffineAbsorption.hidden (h,[])
  intro e he ev
  have inLabels : v ∈ XORSAT.labels h.1 :=
    (AffineRows.project_board h.1 hidden e he).subset ev
  have unseen := erased_not_read erase phase
  have erased : v ∈ hidden := List.mem_filter.mpr ⟨inLabels, by
    simp [h,conditioned,unseen]⟩
  exact AffineRows.project_omits h.1 hidden erased e he ev

theorem conditioned_models {n : Nat} (phase : Bool) {g : Rows}
    (forces : ∀ a, g.Holds a → (topology n).Holds a) (a : Nat → Bool) :
    (conditioned n phase g).1.Holds a ∧ (conditioned n phase g).2.eval a = true ↔
      g.Holds a ∧ (board (size n)).eval a = true ∧ a (size n) = phase := by
  have rows : (conditioned n phase g).1.Holds a ↔ a (size n) = phase ∧ g.Holds a := by
    simp only [conditioned,AffineSystem.Holds,List.forall_mem_cons,pin_exact]
  rw [rows]
  constructor
  · rintro ⟨⟨pin,base⟩,ordinary⟩
    exact ⟨base,(board_in_orientation (forces a base) pin).mpr ordinary,pin⟩
  · rintro ⟨base,ordinary,pin⟩
    exact ⟨⟨pin,base⟩,(board_in_orientation (forces a base) pin).mp ordinary⟩

theorem reduced_fibre {n : Nat} (phase : Bool) {g : Rows}
    (forces : ∀ a, g.Holds a → (topology n).Holds a) (a : Nat → Bool) :
    (reduced n phase g).1.Holds a ∧ (reduced n phase g).2.eval a = true ↔
      ∃ b, Cofactor.AgreesOutside (AffineAbsorption.hidden (conditioned n phase g,[])) b a ∧
        g.Holds b ∧ (board (size n)).eval b = true ∧ b (size n) = phase := by
  let src := conditioned n phase g
  let hidden := AffineAbsorption.hidden (src,[])
  have same {b : Nat → Bool} (off : Cofactor.AgreesOutside hidden b a) : src.2.eval b = src.2.eval a :=
    CNF.eval_congr fun v hv => off v (by simp [hidden,AffineAbsorption.hidden,hv])
  change (AffineRows.project src.1 hidden).Holds a ∧ src.2.eval a = true ↔ _
  rw [AffineRows.project_exact]
  constructor
  · rintro ⟨⟨b,off,h⟩,c⟩
    exact ⟨b,off,(conditioned_models phase forces b).mp ⟨h,(same off).trans c⟩⟩
  · rintro ⟨b,off,h⟩
    obtain ⟨rows,ordinary⟩ := (conditioned_models phase forces b).mpr h
    exact ⟨⟨b,off,rows⟩,(same off).symm.trans ordinary⟩

theorem reduced_sat {n : Nat} (phase : Bool) {g : Rows}
    (forces : ∀ a, g.Holds a → (topology n).Holds a) :
    Satisfiable (reduced n phase g) ↔
      ∃ a, g.Holds a ∧ (board (size n)).eval a = true ∧ a (size n) = phase := by
  exact (AffineRelativeBasis.project_sat (conditioned n phase g)).trans
    (exists_congr (conditioned_models phase forces))

theorem orientations_exact {s : State} (ok : Supported s) :
    Satisfiable s ↔ Satisfiable (reduced (Boundary.header s) false s.1) ∨
      Satisfiable (reduced (Boundary.header s) true s.1) := by
  rw [reduced_sat false ok.2,reduced_sat true ok.2]
  constructor
  · rintro ⟨a,h,m⟩
    rw [ok.1] at m
    cases b : a (size (Boundary.header s))
    · exact .inl ⟨a,h,m,b⟩
    · exact .inr ⟨a,h,m,b⟩
  · rintro (⟨a,h,m,_⟩ | ⟨a,h,m,_⟩) <;> exact ⟨a,h,ok.1.symm ▸ m⟩

def merge : Option Bool × Option Bool → Option Bool
  | (some true,_) | (_,some true) => some true
  | (some false,some false) => some false
  | _ => none

private theorem merge_exact {l r : Option Bool} {L R : Prop} {b : Bool}
    (hl : ∀ x, l = some x → (x = true ↔ L))
    (hr : ∀ x, r = some x → (x = true ↔ R))
    (got : merge (l,r) = some b) : b = true ↔ L ∨ R := by
  rcases l with _ | (_|_) <;> rcases r with _ | (_|_) <;> simp_all [merge]

def solveBranch (cap n : Nat) (phase : Bool) (g : Rows) : Option Bool :=
  Boundary.finish cap (reduced n phase g)

def attempt (cap : Nat) (s : State) : Option Bool :=
  if recognized s then
    let n := Boundary.header s
    merge (solveBranch cap n false s.1,solveBranch cap n true s.1)
  else none

theorem attempt_exact {cap : Nat} {s : State} {b : Bool} (hit : attempt cap s = some b) :
    b = true ↔ Satisfiable s := by
  by_cases h : recognized s = true
  · let n := Boundary.header s
    have choice : merge (solveBranch cap n false s.1,solveBranch cap n true s.1) = some b := by
      simpa only [attempt,ite_eq_left h,n] using hit
    have exactEach (t x : Bool) (ok : solveBranch cap n t s.1 = some x) :
        x = true ↔ Satisfiable (reduced n t s.1) :=
      Boundary.finish_exact (p := reduced n t s.1) (formula_width n t) ok
    exact (merge_exact (exactEach false) (exactEach true) choice).trans
      (orientations_exact ((recognized_exact s).mp h)).symm
  · simp [attempt,h] at hit

def solveMixed (cap : Nat) (s : State) : Option Bool :=
  (Boundary.attempt cap s).orElse fun _ =>
    (attempt cap s).orElse fun _ => UniformPath.PathCut.solveMixed cap s

theorem solveMixed_exact {cap : Nat} {s : State} {b : Bool} (hit : solveMixed cap s = some b) :
    b = true ↔ Satisfiable s := by
  cases first : Boundary.attempt cap s with
  | some c =>
    have eq : c = b := by simpa [solveMixed,first] using hit
    exact Boundary.attempt_exact (eq ▸ first)
  | none =>
    cases second : attempt cap s with
    | some c =>
      have eq : c = b := by simpa [solveMixed,first,second] using hit
      exact attempt_exact (eq ▸ second)
    | none => exact UniformPath.PathCut.solveMixed_exact (by simpa [solveMixed,first,second] using hit)

theorem solveMixed_retains {cap : Nat} {s : State} {b : Bool}
    (old : Boundary.solveMixed cap s = some b) : solveMixed cap s = some b := by
  cases h : solveMixed cap s with
  | some c =>
    have eq := Bool.eq_iff_iff.mpr ((solveMixed_exact h).trans (Boundary.solveMixed_exact old).symm)
    exact congrArg some eq
  | none =>
    cases left : Boundary.attempt cap s <;> cases right : attempt cap s <;>
      simp_all [solveMixed,Boundary.solveMixed]

#print axioms recognized_exact
#print axioms board_in_orientation
#print axioms formula_count
#print axioms formula_width
#print axioms reduced_forgets
#print axioms reduced_fibre
#print axioms orientations_exact
#print axioms attempt_exact
#print axioms solveMixed_exact
#print axioms solveMixed_retains

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation
