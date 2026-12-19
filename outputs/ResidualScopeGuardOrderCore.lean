import ResidualScopeGuardComparableNative

/-! Two signed implication cycles realize one missing exterior pattern. -/
namespace CanonicalResidual.PinSummary.ExteriorScope.GuardOrder

open Cslib.Logic.PL

def root : Nat := 1

def wire (side : Bool) (j : Nat) : Nat := 4*j + if side then 5 else 3

def source (twist side : Bool) : Bool := if twist then side else true

def target (twist side : Bool) : Bool := if twist then !side else true

def port (twist side : Bool) (n j : Nat) : Literal Nat :=
  if j = 0 then (root,source twist side)
  else if j = n+2 then (root,target twist side)
  else (wire side (j-1),true)

def edge (twist side : Bool) (n i : Nat) : Clause Nat :=
  [SemanticMinorityGuards.flip (port twist side n i),port twist side n (i+1)]

theorem edge_eval (twist side : Bool) (n i : Nat) (a : Nat → Bool) :
    (edge twist side n i).eval a =
      (!Literal.eval a (port twist side n i) || Literal.eval a (port twist side n (i+1))) := by
  have flip (l : Literal Nat) : Literal.eval a (SemanticMinorityGuards.flip l) = !Literal.eval a l := by
    obtain ⟨v,b⟩ := l
    cases h : a v <;> cases b <;> simp [Literal.eval,SemanticMinorityGuards.flip,h]
  simp only [edge,Clause.eval_cons,Clause.eval_nil,flip,Bool.or_false]

private def rootBit (twist side : Bool) (cut : Nat) : Bool := if twist then side else decide (cut = 0)

private def wireBit (twist side : Bool) (cut : Nat) (lane : Bool) (j : Nat) : Bool :=
  if side = lane then
    if twist then decide (j < cut) else decide (j+1 = cut)
  else !twist && decide (cut = 0)

def witness (twist side : Bool) (cut v : Nat) : Bool :=
  if v = root then rootBit twist side cut
  else if v % 4 = 3 then wireBit twist side cut false ((v-3)/4)
  else wireBit twist side cut true ((v-5)/4)

private theorem witness_root (twist side : Bool) (cut : Nat) :
    witness twist side cut root = rootBit twist side cut := by simp [witness]

private theorem witness_wire (twist side : Bool) (cut : Nat) (lane : Bool) (j : Nat) :
    witness twist side cut (wire lane j) = wireBit twist side cut lane j := by
  cases lane
  · have off : wire false j ≠ root := by simp [wire,root]
    have bit : wire false j % 4 = 3 := by simp [wire]
    have idx : (wire false j-3)/4 = j := by simp [wire]
    simp [witness,off,bit,idx]
  · have off : wire true j ≠ root := by simp [wire,root]
    have bit : wire true j % 4 ≠ 3 := by simp [wire]
    have idx : (wire true j-5)/4 = j := by simp [wire]
    simp [witness,off,bit,idx]

private theorem bad_current {n cut : Nat} (inside : cut < n+2) (side : Bool) {j : Nat} (near : j ≤ n+2) :
    Literal.eval (witness true side cut) (port true side n j) = decide (j ≤ cut) := by
  rcases eq_or_ne j 0 with rfl | head
  · simp [port,Literal.eval,witness_root,rootBit,source]
  by_cases last : j = n+2
  · subst j
    have no : ¬ n+2 ≤ cut := by omega
    cases side <;> simp [port,Literal.eval,witness_root,rootBit,target,no]
  · have eq : j-1 < cut ↔ j ≤ cut := by omega
    simp [port,head,last,Literal.eval,witness_wire,wireBit,eq]

private theorem bad_other {n cut : Nat} {side lane : Bool} (different : side ≠ lane) (j : Nat) :
    Literal.eval (witness true side cut) (port true lane n j) = decide (j = n+2) := by
  by_cases begin : j = 0
  · have notLast : j ≠ n+2 := by omega
    cases side <;> cases lane <;> simp_all [port,Literal.eval,witness_root,rootBit,source]
  by_cases last : j = n+2
  · cases side <;> cases lane <;> simp_all [port,Literal.eval,witness_root,rootBit,target]
  · simp [port,begin,last,Literal.eval,witness_wire,wireBit,different]

private theorem good_current {n cut : Nat} (inside : cut < n+2) (side : Bool) (j : Nat) :
    Literal.eval (witness false side cut) (port false side n j) =
      decide (j = cut ∨ (j = n+2 ∧ cut = 0)) := by
  by_cases begin : j = 0
  · simp [port,begin,Literal.eval,witness_root,rootBit,source,eq_comm]
  by_cases last : j = n+2
  · subst j
    have different : n+2 ≠ cut := by omega
    simp [port,Literal.eval,witness_root,rootBit,target,different]
  · have eq : j-1+1 = cut ↔ j = cut := by omega
    simp [port,begin,last,Literal.eval,witness_wire,wireBit,eq]

private theorem good_other {n cut : Nat} {side lane : Bool} (different : side ≠ lane) (j : Nat) :
    Literal.eval (witness false side cut) (port false lane n j) = decide (cut = 0) := by
  by_cases begin : j = 0
  · simp [port,begin,Literal.eval,witness_root,rootBit,source]
  by_cases last : j = n+2
  · simp [port,last,Literal.eval,witness_root,rootBit,target]
  · simp [port,begin,last,Literal.eval,witness_wire,wireBit,different]

theorem witness_exact {n cut i : Nat} (inside : cut < n+2) (inEdge : i < n+2)
    (twist side lane : Bool) :
    (edge twist lane n i).eval (witness twist side cut) = true ↔ (lane,i) ≠ (side,cut) := by
  rw [edge_eval]
  by_cases same : side = lane
  · subst lane
    cases twist
    · rw [good_current inside,good_current inside]
      have notLast : i ≠ n+2 := by omega
      simp only [Bool.or_eq_true,Bool.not_eq_true',Bool.eq_false_iff,decide_eq_true_eq,notLast,
        false_and,or_false,Prod.mk.injEq,true_and,ne_eq]
      omega
    · rw [bad_current inside side (by omega),bad_current inside side (by omega)]
      simp only [Bool.or_eq_true,Bool.not_eq_true',Bool.eq_false_iff,decide_eq_true_eq,
        Prod.mk.injEq,true_and,ne_eq]
      omega
  · have off : lane ≠ side := fun eq => same eq.symm
    cases twist
    · rw [good_other same,good_other same]
      simp [off]
    · rw [bad_other same,bad_other same]
      have short : i ≠ n+2 := by omega
      simp [short,off]

theorem all_good (n i : Nat) (side : Bool) :
    (edge false side n i).eval (fun _ => true) = true := by
  rw [edge_eval]
  have positive (j : Nat) : Literal.eval (fun _ => true) (port false side n j) = true := by
    unfold port
    split <;> simp [Literal.eval,source,target]
    split <;> rfl
  simp [positive]

theorem no_all_bad (n : Nat) (a : Nat → Bool)
    (all : ∀ (side : Bool) (i : Nat), i < n+2 → (edge true side n i).eval a = true) : False := by
  let side := a root
  have reaches (j : Nat) : j ≤ n+2 → Literal.eval a (port true side n j) = true := by
    induction j with
    | zero => intro _; simp [port,source,Literal.eval,side]
    | succ j ih =>
      intro small
      have link := all side j (by omega)
      rw [edge_eval,ih (by omega)] at link
      simpa only [Bool.not_true,Bool.false_or] using link
  have endHit := reaches (n+2) (Nat.le_refl _)
  have notFirst : n+2 ≠ 0 := by omega
  simp only [port,notFirst,ite_false,ite_true,target,Literal.eval] at endHit
  cases h : a root <;> simp [side,h] at endHit

end CanonicalResidual.PinSummary.ExteriorScope.GuardOrder
