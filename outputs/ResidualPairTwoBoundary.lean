import ResidualPairOneBoundarySweep

/-! Compile a two-name boundary to a signed CNF with at most two clauses. -/
namespace CanonicalResidual.PairProjection.TwoBoundary

open Cslib.Logic.PL

set_option maxHeartbeats 1800000

abbrev Ends := Nat × Nat
abbrev Table := Bool × Bool × Bool × Bool

def read (t : Table) (x y : Bool) : Bool :=
  if x then (if y then t.2.2.2 else t.2.2.1) else (if y then t.2.1 else t.1)

def unit (v : Nat) (s : Bool) : Clause Nat := [(v,s)]

def row (e : Ends) (x y : Bool) : Clause Nat := [(e.1,x),(e.2,y)]

def emit (e : Ends) : Table → CNF Nat
  | (false,false,false,false) => [[]]
  | (false,false,false,true) => [unit e.1 true,unit e.2 true]
  | (false,false,true,false) => [unit e.1 true,unit e.2 false]
  | (false,false,true,true) => [unit e.1 true]
  | (false,true,false,false) => [unit e.1 false,unit e.2 true]
  | (false,true,false,true) => [unit e.2 true]
  | (false,true,true,false) => [row e true true,row e false false]
  | (false,true,true,true) => [row e true true]
  | (true,false,false,false) => [unit e.1 false,unit e.2 false]
  | (true,false,false,true) => [row e true false,row e false true]
  | (true,false,true,false) => [unit e.2 false]
  | (true,false,true,true) => [row e true false]
  | (true,true,false,false) => [unit e.1 false]
  | (true,true,false,true) => [row e false true]
  | (true,true,true,false) => [row e false false]
  | (true,true,true,true) => []

theorem emit_eval (e : Ends) (t : Table) (a : Nat → Bool) :
    (emit e t).eval a = read t (a e.1) (a e.2) := by
  obtain ⟨ff,ft,tf,tt⟩ := t
  cases ff <;> cases ft <;> cases tf <;> cases tt <;>
    cases he : a e.1 <;> cases hf : a e.2 <;>
    simp [emit,read,row,unit,he,hf,CNF.eval_cons,Clause.eval_cons,Clause.eval_nil,Literal.eval]

theorem emit_length (e : Ends) (t : Table) : (emit e t).length ≤ 2 := by
  obtain ⟨ff,ft,tf,tt⟩ := t
  cases ff <;> cases ft <;> cases tf <;> cases tt <;> simp [emit]

theorem emit_width {e : Ends} {t : Table} {c : Clause Nat} (h : c ∈ emit e t) :
    c.length ≤ 2 := by
  obtain ⟨ff,ft,tf,tt⟩ := t
  cases ff <;> cases ft <;> cases tf <;> cases tt <;>
    simp only [emit,List.mem_cons,List.not_mem_nil,or_false] at h <;>
    rcases h with (rfl | rfl) <;> simp [row,unit]

theorem emit_scope {e : Ends} {t : Table} {c : Clause Nat} {l : Literal Nat}
    (hc : c ∈ emit e t) (hl : l ∈ c) : l.1 = e.1 ∨ l.1 = e.2 := by
  obtain ⟨ff,ft,tf,tt⟩ := t
  cases ff <;> cases ft <;> cases tf <;> cases tt <;>
    simp only [emit,List.mem_cons,List.not_mem_nil,or_false] at hc <;>
    rcases hc with (rfl | rfl) <;> simp_all [unit,row] <;>
    rcases hl with (rfl | rfl) <;> simp

def point (e : Ends) (x y : Bool) (v : Nat) : Bool :=
  if v == e.1 then x else (v == e.2) && y

def table (p : Input) (e : Ends) : Table :=
  (OneBoundary.canExtend p (point e false false),OneBoundary.canExtend p (point e false true),
    OneBoundary.canExtend p (point e true false),OneBoundary.canExtend p (point e true true))

theorem read_table (p : Input) (e : Ends) (x y : Bool) :
    read (table p e) x y = OneBoundary.canExtend p (point e x y) := by
  cases x <;> cases y <;> rfl

def summaryOn (p : Input) (outer : List Nat) : Option (CNF Nat) :=
  match outer with
  | [u,v] => some (emit (u,v) (table p (u,v)))
  | _ => OneBoundary.summaryOn p outer

def summary (p : Input) : Option (CNF Nat) := summaryOn p (OneBoundary.boundary p)

theorem summary_exists (p : Input) (few : (OneBoundary.boundary p).length ≤ 2) :
    ∃ out,summary p = some out := by
  rcases h : OneBoundary.boundary p with _ | ⟨u,_ | ⟨v,_ | ⟨w,tail⟩⟩⟩
  · simpa [summary,summaryOn,OneBoundary.summary,h] using
      (OneBoundary.summary_exists p (by simp [h]))
  · simpa [summary,summaryOn,OneBoundary.summary,h] using
      (OneBoundary.summary_exists p (by simp [h]))
  · exact ⟨emit (u,v) (table p (u,v)),by simp [summary,summaryOn,h]⟩
  · simp [h] at few

private theorem cases_summary {p : Input} {out : CNF Nat} (h : summary p = some out) :
    OneBoundary.summary p = some out ∨
    ∃ e : Ends,OneBoundary.boundary p = [e.1,e.2] ∧ out = emit e (table p e) := by
  rcases hb : OneBoundary.boundary p with _ | ⟨u,_ | ⟨v,_ | ⟨w,tail⟩⟩⟩
  · exact .inl (by simpa [summary,summaryOn,OneBoundary.summary,hb] using h)
  · exact .inl (by simpa [summary,summaryOn,OneBoundary.summary,hb] using h)
  · exact .inr ⟨(u,v),rfl,(by simpa [summary,summaryOn,hb] using h.symm)⟩
  · simp [summary,summaryOn,OneBoundary.summaryOn,hb] at h

theorem summary_eval {p : Input} {out : CNF Nat} (hit : summary p = some out) (a : Nat → Bool) :
    out.eval a = OneBoundary.canExtend p a := by
  rcases cases_summary hit with h | ⟨⟨u,v⟩,ends,rfl⟩
  · exact OneBoundary.summary_eval h a
  · have distinct : u ≠ v := by
      have hd : (OneBoundary.boundary p).Nodup :=
        (CNF.nodup_distinctVars (localRows p)).filter _
      simpa [ends] using hd
    rw [emit_eval,read_table]
    apply OneBoundary.canExtend_agrees p
    intro w hw
    simp only [ends,List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl | rfl
    · simp [point]
    · simp [point,Ne.symm distinct]

theorem summary_row_width {p : Input} {out : CNF Nat} {c : Clause Nat}
    (hit : summary p = some out) (hc : c ∈ out) : c.length ≤ 2 := by
  rcases cases_summary hit with old | ⟨_,_,rfl⟩
  · rcases OneBoundary.summary_shape old with rfl | rfl | ⟨_,_,_,rfl⟩ <;> simp_all
  · exact emit_width hc

theorem summary_names {p : Input} {out : CNF Nat} (hit : summary p = some out) :
    out.vars ⊆ OneBoundary.boundary p := by
  intro v hv
  rcases cases_summary hit with old | ⟨⟨u,w⟩,ends,rfl⟩
  · rcases OneBoundary.summary_shape old with rfl | rfl | ⟨j,hj,b,rfl⟩
    · simp [CNF.vars] at hv
    · simp [CNF.vars] at hv
    · have same : v = j := by simpa [CNF.vars] using hv
      simpa [same] using hj
  · obtain ⟨c,hc,b,hb⟩ := CNF.mem_vars.mp hv
    have side : v = u ∨ v = w := emit_scope hc hb
    simp [ends,side]

def contract (p : Input) : Option (CNF Nat) :=
  (summary p).map (fun out => outsideRows p ++ out)

theorem contract_projection {p : Input} {out : CNF Nat} (found : contract p = some out)
    (a : Nat → Bool) : out.eval a = true ↔ ∃ b : Nat → Bool,
      (∀ v, v ≠ p.2.1 → v ≠ p.2.2 → b v = a v) ∧ p.1.eval b = true := by
  obtain ⟨reduced,checked,rfl⟩ := Option.map_eq_some_iff.mp found
  rw [CNF.eval_append,Bool.and_eq_true,summary_eval checked,OneBoundary.canExtend_exact,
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

theorem contract_scope {p : Input} {out : CNF Nat} (found : contract p = some out) :
    ∀ v ∈ out.vars,v ∈ p.1.vars ∧ v ≠ p.2.1 ∧ v ≠ p.2.2 := by
  obtain ⟨tableRows,checked,rfl⟩ := Option.map_eq_some_iff.mp found
  intro v used
  obtain ⟨c,hc,b,hb⟩ := CNF.mem_vars.mp used
  rcases List.mem_append.mp hc with ho | hn
  · obtain ⟨old,h⟩ := List.mem_filter.mp ho
    refine ⟨CNF.mem_vars.mpr ⟨c,old,b,hb⟩,?_⟩
    have avoid : touches p.2 c = false := by cases ht : touches p.2 c <;> simp_all
    have each := List.any_eq_false.mp avoid (v,b) hb
    simpa [Bool.or_eq_false_iff] using each
  · obtain ⟨hv,first,second⟩ := OneBoundary.mem_boundary.mp
      (summary_names checked (CNF.mem_vars.mpr ⟨c,hn,b,hb⟩))
    obtain ⟨r,hr,s,hs⟩ := CNF.mem_vars.mp hv
    exact ⟨CNF.mem_vars.mpr ⟨r,(List.mem_filter.mp hr).1,s,hs⟩,first,second⟩

theorem contract_width {p : Input} {out : CNF Nat} (found : contract p = some out)
    (width : ∀ c ∈ p.1,c.length ≤ 3) : ∀ c ∈ out,c.length ≤ 3 := by
  obtain ⟨tableRows,checked,rfl⟩ := Option.map_eq_some_iff.mp found
  intro c hc
  rcases List.mem_append.mp hc with old | new
  · exact width c (List.mem_filter.mp old).1
  · exact (summary_row_width checked new).trans (by decide)

end CanonicalResidual.PairProjection.TwoBoundary
