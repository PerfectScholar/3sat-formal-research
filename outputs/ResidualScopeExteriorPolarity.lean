import ResidualPureSweep
import ResidualScopeExteriorBranch
import CslibFrontier.Computability.Complexity.Problems.TwoSAT.PolyTime

/-! Universal exterior choices admit adverse substitutions before the inside search. -/
namespace CanonicalResidual.PinSummary.ExteriorScope.Polarity

open Cslib.Logic.PL Cslib.Complexity
open PureSweep (occurs occurs_iff)

attribute [local irreducible] TwoSAT.solve

abbrev Query := CNF Nat × List Nat
abbrev Prepared := Query × List Nat

def bipolar (f : CNF Nat) (s : List Nat) : List Nat :=
  f.distinctVars.filter (fun v => !s.contains v && (occurs f (v,false) && occurs f (v,true)))

theorem bipolar_iff (f : CNF Nat) (s : List Nat) (v : Nat) :
    v ∈ bipolar f s ↔ v ∉ s ∧ occurs f (v,false) = true ∧ occurs f (v,true) = true := by
  have live (yes : occurs f (v,false) = true) : v ∈ f.distinctVars := by
    obtain ⟨r,hr,hl⟩ := (occurs_iff f (v,false)).mp yes
    exact CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨r,hr,false,hl⟩)
  by_cases h : v ∈ s
  · simp [bipolar,h]
  · simp [bipolar,h]
    exact fun yes _ => live yes

def trim (f : CNF Nat) (s b : List Nat) : CNF Nat :=
  f.map (fun r => r.filter (fun l => s.contains l.1 || b.contains l.1))

def adverse (f : CNF Nat) (b : List Nat) (a : Nat → Bool) (v : Nat) : Bool :=
  if b.contains v then a v else occurs f (v,false)

def prepare (q : Query) : Prepared :=
  let b := bipolar q.1 q.2
  ((trim q.1 q.2 b,q.2),b)

@[simp] theorem prepare_scope (q : Query) : (prepare q).1.2 = q.2 := rfl

@[simp] theorem prepare_bipolar (q : Query) : (prepare q).2 = bipolar q.1 q.2 := rfl

theorem trim_model {f : CNF Nat} {s b : List Nat} {a : Nat → Bool}
    (yes : (trim f s b).eval a = true) : f.eval a = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r used
  have known : r.filter (fun l => s.contains l.1 || b.contains l.1) ∈ trim f s b :=
    List.mem_map.mpr ⟨r,used,rfl⟩
  obtain ⟨l,marked,hit⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp yes _ known)
  exact (Clause.eval_eq_true_iff ..).mpr ⟨l,(List.mem_filter.mp marked).1,hit⟩

theorem trim_eval (f : CNF Nat) (s : List Nat) (x a : Nat → Bool) :
    let b := bipolar f s
    (trim f s b).eval (blend s x a) = f.eval (blend s x (adverse f b a)) := by
  let b := bipolar f s
  let u := blend s x a
  let w := blend s x (adverse f b a)
  change (trim f s b).eval u = f.eval w
  have same {l : Literal Nat} (kept : l.1 ∈ s ∨ l.1 ∈ b) : u l.1 = w l.1 := by
    rcases kept with h | h
    · simp [u,w,blend,h]
    · simp [u,w,blend,adverse,h]
  have kept_of_hit {r : Clause Nat} (used : r ∈ f) {l : Literal Nat} (hl : l ∈ r)
      (hit : w l.1 = l.2) : l.1 ∈ s ∨ l.1 ∈ b := by
    rcases l with ⟨v,t⟩
    by_cases hs : v ∈ s
    · exact Or.inl hs
    by_cases hb : v ∈ b
    · exact Or.inr hb
    have sign : occurs f (v,t) = true := (occurs_iff ..).mpr ⟨r,used,hl⟩
    change w v = t at hit
    simp [w,blend,adverse,hs,hb] at hit
    cases t
    · rw [sign] at hit
      contradiction
    · exact (hb ((bipolar_iff f s v).mpr ⟨hs,hit,sign⟩)).elim
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro sat
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r used
    have mark : r.filter (fun l => s.contains l.1 || b.contains l.1) ∈ trim f s b :=
      List.mem_map.mpr ⟨r,used,rfl⟩
    obtain ⟨l,hl,good⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp sat _ mark)
    have keep : l.1 ∈ s ∨ l.1 ∈ b := by simpa using (List.mem_filter.mp hl).2
    exact (Clause.eval_eq_true_iff ..).mpr ⟨l,(List.mem_filter.mp hl).1,(same keep).symm.trans good⟩
  · intro sat
    apply (CNF.eval_eq_true_iff ..).mpr
    intro y hy
    obtain ⟨r,used,rfl⟩ := List.mem_map.mp hy
    obtain ⟨l,hl,good⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp sat _ used)
    have keep := kept_of_hit used hl good
    exact (Clause.eval_eq_true_iff ..).mpr
      ⟨l,List.mem_filter.mpr ⟨hl,by simpa using keep⟩,(same keep).trans good⟩

theorem universal_trim (f : CNF Nat) (s : List Nat) :
    Universal (trim f s (bipolar f s)) s ↔ Universal f s := by
  constructor
  · intro cover a
    obtain ⟨x,yes⟩ := cover a
    exact ⟨x,trim_model yes⟩
  · intro cover a
    obtain ⟨x,yes⟩ := cover (adverse f (bipolar f s) a)
    exact ⟨x,(trim_eval f s x a).trans yes⟩

theorem trim_support {f : CNF Nat} {s b : List Nat} {v : Nat} (live : v ∈ (trim f s b).vars) :
    v ∈ s ∨ v ∈ b := by
  obtain ⟨y,used,t,lit⟩ := CNF.mem_vars.mp live
  obtain ⟨r,_,rfl⟩ := List.mem_map.mp used
  simpa using (List.mem_filter.mp lit).2

theorem trim_exterior_congr (f : CNF Nat) (s b : List Nat) (x a c : Nat → Bool)
    (agrees : ∀ v ∈ b, a v = c v) :
    (trim f s b).eval (blend s x a) = (trim f s b).eval (blend s x c) := by
  apply CNF.eval_congr
  intro v live
  by_cases h : v ∈ s
  · simp [blend,h]
  · have hb := (trim_support live).resolve_left h
    simp [blend,h,agrees v hb]

def fiber (f : CNF Nat) (s : List Nat) (a : Nat → Bool) : CNF Nat :=
  (f.filter (fun r => !((outer s r).eval a))).map (inner s)

theorem fiber_eval (f : CNF Nat) (s : List Nat) (a x : Nat → Bool) :
    (fiber f s a).eval x = f.eval (blend s x a) := by
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro sat
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r used
    rw [eval_blend]
    cases h : (outer s r).eval a
    · have got : inner s r ∈ fiber f s a := List.mem_map.mpr
        ⟨r,List.mem_filter.mpr ⟨used,by simp [h]⟩,rfl⟩
      simpa [h] using (CNF.eval_eq_true_iff ..).mp sat _ got
    · simp
  · intro sat
    apply (CNF.eval_eq_true_iff ..).mpr
    intro y used
    obtain ⟨r,had,rfl⟩ := List.mem_map.mp used
    have h : (outer s r).eval a = false := by simpa using (List.mem_filter.mp had).2
    have yes := (CNF.eval_eq_true_iff ..).mp sat r (List.mem_filter.mp had).1
    simpa [eval_blend,h] using yes

def binaryInside (f : CNF Nat) (s : List Nat) : Bool :=
  f.all (fun r => decide ((inner s r).length ≤ 2))

theorem binaryInside_exact (f : CNF Nat) (s : List Nat) :
    binaryInside f s = true ↔ ∀ r ∈ f, (inner s r).length ≤ 2 := by
  simp [binaryInside,List.all_eq_true]

theorem fiber_binary {f : CNF Nat} {s : List Nat} (narrow : binaryInside f s = true) (a : Nat → Bool) :
    ∀ r ∈ fiber f s a, (r : Clause Nat).length ≤ 2 := by
  intro r used
  obtain ⟨y,seen,rfl⟩ := List.mem_map.mp used
  exact (binaryInside_exact f s).mp narrow y (List.mem_filter.mp seen).1

theorem fiber_check {f : CNF Nat} {s : List Nat} (narrow : binaryInside f s = true) (a : Nat → Bool) :
    TwoSAT.solve (fiber f s a) = true ↔ ∃ x, f.eval (blend s x a) = true := by
  rw [TwoSAT.solve_eq_true_iff_mem,mem_TwoSAT,and_iff_right (fiber_binary narrow a)]
  exact exists_congr (fun x => by rw [fiber_eval])

def findBad (cap : Nat) (p : Prepared) : Option (List Nat) :=
  (interior cap p.2).find? (fun a => !TwoSAT.solve (fiber p.1.1 p.1.2 a.contains))

def enough (cap : Nat) (b : List Nat) : Bool := decide (2^b.length ≤ cap)

def checkPrepared (cap : Nat) (p : Prepared) : Option Bool :=
  if enough cap p.2 && binaryInside p.1.1 p.1.2 then some (findBad cap p).isNone else none

def check (cap : Nat) (q : Query) : Option Bool := checkPrepared cap (prepare q)

theorem findBad_witness {cap : Nat} {q : Query} {a : List Nat}
    (narrow : binaryInside (prepare q).1.1 q.2 = true) (found : findBad cap (prepare q) = some a) :
      Fails q.1 q.2 (adverse q.1 (bipolar q.1 q.2) a.contains) := by
  unfold findBad at found
  have rejected := List.find?_some found
  rw [prepare_scope] at rejected
  intro x
  rw [← trim_eval q.1 q.2 x a.contains]
  apply Bool.eq_false_of_not_eq_true
  intro yes
  have sat := (fiber_check narrow a.contains).mpr ⟨x,yes⟩
  simp [sat] at rejected

theorem findBad_none_iff {cap : Nat} {q : Query} (room : 2^(bipolar q.1 q.2).length ≤ cap)
    (narrow : binaryInside (prepare q).1.1 q.2 = true) :
    findBad cap (prepare q) = none ↔ Universal q.1 q.2 := by
  constructor
  · intro no
    apply (universal_trim q.1 q.2).mp
    intro a
    let b := bipolar q.1 q.2
    have listed := interior_exact room a
    have sat : TwoSAT.solve (fiber (prepare q).1.1 q.2 (b.filter a).contains) = true := by
      unfold findBad at no
      have h := (List.find?_eq_none.mp no) (b.filter a) listed
      simpa using h
    obtain ⟨x,yes⟩ := (fiber_check narrow (b.filter a).contains).mp sat
    have agrees (v : Nat) (seen : v ∈ b) : (b.filter a).contains v = a v := by
      cases h : a v <;> simp [List.mem_filter,seen,h]
    exact ⟨x,(trim_exterior_congr q.1 q.2 b x _ a agrees).symm.trans yes⟩
  · intro all
    cases answer : findBad cap (prepare q) with
    | none => rfl
    | some xs =>
      have bad := findBad_witness narrow answer
      obtain ⟨x,yes⟩ := all _
      rw [bad x] at yes
      contradiction

theorem check_ready (cap : Nat) (q : Query) :
    (check cap q).isSome = true ↔
      2^(bipolar q.1 q.2).length ≤ cap ∧ binaryInside (prepare q).1.1 q.2 = true := by
  by_cases room : 2^(bipolar q.1 q.2).length ≤ cap <;>
    by_cases h : binaryInside (prepare q).1.1 q.2 = true <;>
    simp [check,checkPrepared,room,h,enough]

theorem check_exact {cap : Nat} {q : Query} {answer : Bool} (got : check cap q = some answer) :
    answer = true ↔ Universal q.1 q.2 := by
  have ready : (check cap q).isSome = true := by rw [got]; rfl
  obtain ⟨room,narrow⟩ := (check_ready cap q).mp ready
  have selected : (findBad cap (prepare q)).isNone = answer := by
    simpa [check,checkPrepared,enough,room,narrow] using got
  rw [← selected,Option.isNone_iff_eq_none]
  exact findBad_none_iff room narrow

theorem probes_count {cap : Nat} {q : Query} (returned : (check cap q).isSome = true) :
    (interior cap (prepare q).2).length = 2^(bipolar q.1 q.2).length := by
  have room := ((check_ready cap q).mp returned).1
  simp [interior_count,interiorWidth,room]

theorem probes_unate {cap : Nat} {q : Query} (returned : (check cap q).isSome = true)
    (no : bipolar q.1 q.2 = []) : (interior cap (prepare q).2).length = 1 := by
  rw [probes_count returned,no,List.length_nil,Nat.pow_zero]

end CanonicalResidual.PinSummary.ExteriorScope.Polarity
