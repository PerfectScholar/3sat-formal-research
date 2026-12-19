import ResidualPairProjectionNative

/-! Exact signed summaries of pair projections across at most one public name. -/
namespace CanonicalResidual.PairProjection.OneBoundary

open Cslib.Logic.PL

set_option maxHeartbeats 1250000
set_option maxRecDepth 4600

def boundary (p : Input) : List Nat :=
  (localRows p).distinctVars.filter fun v => (v != p.2.1) && (v != p.2.2)

theorem mem_boundary {p : Input} {v : Nat} :
    v ∈ boundary p ↔ v ∈ (localRows p).vars ∧ v ≠ p.2.1 ∧ v ≠ p.2.2 := by
  simp [boundary,CNF.mem_distinctVars,Bool.and_eq_true]

def canExtend (p : Input) (a : Nat → Bool) : Bool :=
  ((phase p false false).eval a || (phase p false true).eval a) ||
    ((phase p true false).eval a || (phase p true true).eval a)

theorem canExtend_exact (p : Input) (a : Nat → Bool) :
    canExtend p a = true ↔ (localProjection p).eval a = true := by
  rw [localProjection_eval]
  simp only [canExtend,Bool.or_eq_true]
  constructor
  · rintro ((ff | ft) | (tf | tt))
    · exact ⟨false,false,ff⟩
    · exact ⟨false,true,ft⟩
    · exact ⟨true,false,tf⟩
    · exact ⟨true,true,tt⟩
  · rintro ⟨x,y,h⟩
    cases x <;> cases y
    · exact .inl (.inl h)
    · exact .inl (.inr h)
    · exact .inr (.inl h)
    · exact .inr (.inr h)

theorem canExtend_agrees (p : Input) {a b : Nat → Bool}
    (same : ∀ v ∈ boundary p,a v = b v) : canExtend p a = canExtend p b := by
  have eq (x y : Bool) : (phase p x y).eval a = (phase p x y).eval b := by
    simp only [phase,CNF.eval_restrict]
    apply CNF.eval_congr
    intro v used
    by_cases first : v = p.2.1
    · simp [first]
    by_cases second : v = p.2.2
    · have apart : p.2.2 ≠ p.2.1 := second ▸ first
      simp [second,Function.update_of_ne,apart]
    have val := same v (mem_boundary.mpr ⟨used,first,second⟩)
    simp [Function.update_of_ne,first,second,val]
  simp only [canExtend,eq]

def point (v : Nat) (b : Bool) (x : Nat) : Bool := b && (x == v)

def emit (v : Nat) (passFalse passTrue : Bool) : CNF Nat :=
  match passFalse,passTrue with
  | true,true => []
  | false,false => [[]]
  | true,false => [[(v,false)]]
  | false,true => [[(v,true)]]

theorem emit_eval (v : Nat) (p0 p1 : Bool) (a : Nat → Bool) :
    (emit v p0 p1).eval a = if a v then p1 else p0 := by
  cases p0 <;> cases p1 <;> cases h : a v <;>
    simp [emit,h,CNF.eval_cons,Clause.eval_cons,Clause.eval_nil,Literal.eval]

def summaryOn (p : Input) (outer : List Nat) : Option (CNF Nat) :=
  match outer with
  | [] => let bit := canExtend p (point 0 false); some (emit 0 bit bit)
  | [v] => some (emit v (canExtend p (point v false)) (canExtend p (point v true)))
  | _ => none

def summary (p : Input) : Option (CNF Nat) := summaryOn p (boundary p)

theorem summary_exists (p : Input) (few : (boundary p).length ≤ 1) : ∃ out,summary p = some out := by
  cases shape : boundary p with
  | nil =>
    exact ⟨emit 0 (canExtend p (point 0 false)) (canExtend p (point 0 false)),
      by simp [summary,shape,summaryOn]⟩
  | cons v rest =>
    cases rest with
    | nil =>
      exact ⟨emit v (canExtend p (point v false)) (canExtend p (point v true)),
        by simp [summary,shape,summaryOn]⟩
    | cons w rest => simp [shape] at few

theorem summary_shape {p : Input} {out : CNF Nat} (hit : summary p = some out) :
    out = [] ∨ out = [[]] ∨ ∃ v ∈ boundary p,∃ b : Bool,out = [[(v,b)]] := by
  cases shape : boundary p with
  | nil =>
    cases tested : canExtend p (point 0 false) <;> simp [summary,summaryOn,shape,tested,emit] at hit
    · exact .inr (.inl hit.symm)
    · exact .inl hit
  | cons v rest =>
    cases rest with
    | cons w rest => simp [summary,summaryOn,shape] at hit
    | nil =>
      cases b0 : canExtend p (point v false) <;> cases b1 : canExtend p (point v true) <;>
        simp [summary,summaryOn,shape,b0,b1,emit] at hit
      · exact .inr (.inl hit.symm)
      · exact .inr (.inr ⟨v,by simp,true,hit.symm⟩)
      · exact .inr (.inr ⟨v,by simp,false,hit.symm⟩)
      · exact .inl hit

theorem summary_eval {p : Input} {out : CNF Nat} (hit : summary p = some out) (a : Nat → Bool) :
    out.eval a = canExtend p a := by
  cases shape : boundary p with
  | nil =>
    simp only [summary,shape,summaryOn,Option.some.injEq] at hit
    rw [← hit,emit_eval,ite_self]
    exact canExtend_agrees p (by simp [shape])
  | cons v rest =>
    cases rest with
    | cons w rest => simp [summary,summaryOn,shape] at hit
    | nil =>
      simp only [summary,shape,summaryOn,Option.some.injEq] at hit
      rw [← hit,emit_eval]
      have agrees : canExtend p (point v (a v)) = canExtend p a := by
        apply canExtend_agrees p
        intro w used
        have eq : w = v := by simpa [shape] using used
        subst w
        simp [point]
      cases b : a v <;> simpa [b] using agrees

def contract (p : Input) : Option (CNF Nat) :=
  (summary p).map (fun out => outsideRows p ++ out)

theorem contract_projection {p : Input} {out : CNF Nat} (found : contract p = some out)
    (a : Nat → Bool) :
    out.eval a = true ↔ ∃ b : Nat → Bool,
      (∀ v, v ≠ p.2.1 → v ≠ p.2.2 → b v = a v) ∧ p.1.eval b = true := by
  obtain ⟨table,checked,rfl⟩ := Option.map_eq_some_iff.mp found
  rw [CNF.eval_append,Bool.and_eq_true,summary_eval checked,canExtend_exact,
    ← Bool.and_eq_true,← CNF.eval_append]
  exact project_exact p a

theorem contract_sat {p : Input} {out : CNF Nat} (found : contract p = some out) :
    out.Satisfiable ↔ p.1.Satisfiable := by
  constructor
  · rintro ⟨a,yes⟩
    obtain ⟨b,_,good⟩ := (contract_projection found a).mp yes
    exact ⟨b,good⟩
  · rintro ⟨b,good⟩
    exact ⟨b,(contract_projection found b).mpr ⟨b,fun _ _ _ => rfl,good⟩⟩

theorem contract_rows {p : Input} {out : CNF Nat} (found : contract p = some out) :
    ∀ c ∈ out,c ∈ outsideRows p ∨ c.length ≤ 1 := by
  obtain ⟨table,checked,rfl⟩ := Option.map_eq_some_iff.mp found
  intro c used
  rcases List.mem_append.mp used with keep | new
  · exact .inl keep
  · apply Or.inr
    rcases summary_shape checked with rfl | rfl | ⟨_,_,_,rfl⟩ <;> simp_all

theorem contract_width {p : Input} {out : CNF Nat} (found : contract p = some out)
    (width : ∀ c ∈ p.1,c.length ≤ 3) : ∀ c ∈ out,c.length ≤ 3 := by
  intro c used
  rcases contract_rows found c used with old | tiny
  · exact width c (List.mem_filter.mp old).1
  · exact tiny.trans (by decide)

end CanonicalResidual.PairProjection.OneBoundary
