import ResidualPhaseHullSplitNative
import ResidualTwoTerminalNative

/-! Close a two-name region using complete answers from the component
solver, and store the four answers before constructing its summary. -/
namespace CanonicalResidual.ProjectionWidth.HullRegion

open Cslib.Logic.PL Cslib.Complexity
open TwoTerminal (Region Allowed bits specification forbidden localRows outsideRows)

abbrev Answers := List ((Bool × Bool) × Option Bool)

def phaseAnswers (f : CNF Nat) (q : Region) : Answers :=
  bits.map fun b => (b,HullSplit.solve (specification f q.1 q.2 b.1 b.2))

def read (q : Region) (answers : Answers) : Option (CNF Nat) :=
  if answers.all (fun item => item.2.isSome) then
    some ((answers.filter fun item => item.2 == some false).map fun item => forbidden q.1 item.1)
  else none

def summarize (f : CNF Nat) (q : Region) : Option (CNF Nat) := read q (phaseAnswers f q)

def reject (f : CNF Nat) : Bool := HullSplit.solve f == some false

theorem phase_answer_count (f : CNF Nat) (q : Region) : (phaseAnswers f q).length = 4 := rfl

theorem summarize_ready (f : CNF Nat) (q : Region) :
    (summarize f q).isSome = true ↔
      ∀ b : Bool × Bool, (HullSplit.solve (specification f q.1 q.2 b.1 b.2)).isSome = true := by
  unfold summarize read
  split
  · rename_i all
    simp only [Option.isSome_some,true_iff]
    exact fun b =>
      List.all_eq_true.mp all _ (List.mem_map_of_mem (TwoTerminal.bits_complete b.1 b.2))
  · rename_i failed
    simp only [Option.isSome_none,Bool.false_eq_true,false_iff]
    intro ok
    apply failed
    apply List.all_eq_true.mpr
    intro item hi
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp hi
    exact ok b

private theorem summarize_formula {f : CNF Nat} {q : Region} {g : CNF Nat}
    (hit : summarize f q = some g) :
    g = TwoTerminal.summarizeWith reject f q.1 q.2 := by
  unfold summarize read at hit
  split at hit
  · have eq := (Option.some.inj hit).symm
    rw [eq]
    simp only [phaseAnswers,TwoTerminal.summarizeWith,reject,List.filter_map,List.map_map]
    rfl
  · contradiction

private theorem reject_exact {f : CNF Nat} (complete : (HullSplit.solve f).isSome = true) :
    reject f = false ↔ f.Satisfiable := by
  obtain ⟨b,result⟩ := Option.isSome_iff_exists.mp complete
  have answer := HullSplit.solve_exact result
  cases b
  · simp [reject,result] at answer ⊢
    exact answer
  · simp [reject,result] at answer ⊢
    exact answer

theorem summarize_exact {f : CNF Nat} {q : Region} {g : CNF Nat}
    (layout : Allowed f q.2.length q.1 q.2) (hit : summarize f q = some g) (a : Nat → Bool) :
    g.eval a = true ↔ ∃ b : Nat → Bool, (∀ v ∉ q.2, b v = a v) ∧ (localRows f q.2).eval b = true := by
  have all := (summarize_ready f q).mp (by simp [hit])
  rw [summarize_formula hit]
  exact (TwoTerminal.summarizeWith_eval reject f q.1 q.2 a).trans
    ((reject_exact (all (a q.1.1,a q.1.2))).trans
      (TwoTerminal.specification_extends layout.1 layout.2.1 layout.2.2.1 layout.2.2.2.2.2.2 a))

theorem summarize_rows {f : CNF Nat} {q : Region} {g : CNF Nat} (hit : summarize f q = some g)
    {r : Clause Nat} (hr : r ∈ g) : ∃ b, r = forbidden q.1 b := by
  rw [summarize_formula hit] at hr
  obtain ⟨b,_,rfl⟩ := List.mem_map.mp hr
  exact ⟨b,rfl⟩

theorem summarize_count {f : CNF Nat} {q : Region} {g : CNF Nat} (hit : summarize f q = some g) :
    g.length ≤ 4 := by
  rw [summarize_formula hit,TwoTerminal.summarizeWith,List.length_map]
  exact List.length_filter_le _ _

def eligible (f : CNF Nat) (q : Region) : Bool :=
  TwoTerminal.checkLayout true f q && f.distinctVars.contains q.1.1 && f.distinctVars.contains q.1.2

theorem eligible_iff (f : CNF Nat) (q : Region) :
    eligible f q = true ↔ Allowed f q.2.length q.1 q.2 ∧
      q.1.1 ∈ f.distinctVars ∧ q.1.2 ∈ f.distinctVars := by
  simp only [eligible,Bool.and_eq_true,TwoTerminal.checkLayout_iff,List.contains_iff_mem,and_assoc]

def cap (f : CNF Nat) (q : Region) (g : CNF Nat) : Option (CNF Nat) :=
  let out := outsideRows f q.2 ++ g
  if (encCNF out).length ≤ (encCNF f).length then some out else none

theorem cap_exact {f g out : CNF Nat} {q : Region} : cap f q g = some out ↔
    out = outsideRows f q.2 ++ g ∧ (encCNF (outsideRows f q.2 ++ g)).length ≤ (encCNF f).length := by
  unfold cap
  dsimp only
  split
  · simp_all [eq_comm]
  · simp_all

theorem cap_local (f : CNF Nat) (q : Region) (g : CNF Nat) :
    (cap f q g).isSome = true ↔ (encCNF g).length ≤ (encCNF (localRows f q.2)).length := by
  have perm := List.filter_append_perm (TwoTerminal.touches q.2) f
  have same := (perm.flatMap_right (Turing.MultiTapeTM.frame ∘ BatchBinary.encRow)).length_eq
  change (encCNF (localRows f q.2 ++ outsideRows f q.2)).length = (encCNF f).length at same
  have parts := PrimeBasis.append_bits (localRows f q.2) (outsideRows f q.2)
  have out := PrimeBasis.append_bits (outsideRows f q.2) g
  change (encCNF (localRows f q.2 ++ outsideRows f q.2)).length =
    (encCNF (localRows f q.2)).length + (encCNF (outsideRows f q.2)).length at parts
  change (encCNF (outsideRows f q.2 ++ g)).length =
    (encCNF (outsideRows f q.2)).length + (encCNF g).length at out
  unfold cap
  dsimp only
  rw [out,← same,parts]
  split <;> simp <;> omega

def attempt (f : CNF Nat) (q : Region) : Option (CNF Nat) :=
  if eligible f q then (summarize f q).bind (cap f q) else none

theorem attempt_read {f out : CNF Nat} {q : Region} (hit : attempt f q = some out) :
    (Allowed f q.2.length q.1 q.2 ∧ q.1.1 ∈ f.distinctVars ∧ q.1.2 ∈ f.distinctVars) ∧
    ∃ g, summarize f q = some g ∧ cap f q g = some out := by
  unfold attempt at hit
  split at hit
  · rename_i pass
    refine ⟨(eligible_iff f q).mp pass,?_⟩
    cases h : summarize f q with
    | none => simp [h] at hit
    | some g => exact ⟨g,rfl,by simpa [h] using hit⟩
  · contradiction

theorem attempt_eval {f out : CNF Nat} {q : Region} (hit : attempt f q = some out) (a : Nat → Bool) :
    out.eval a = true ↔ ∃ b : Nat → Bool, (∀ v ∉ q.2, b v = a v) ∧ f.eval b = true := by
  obtain ⟨⟨ok,_,_⟩,g,table,paid⟩ := attempt_read hit
  obtain ⟨rfl,_⟩ := cap_exact.mp paid
  exact TwoTerminal.combine_exact a (summarize_exact ok table a)

theorem attempt_sat {f out : CNF Nat} {q : Region} (hit : attempt f q = some out) :
    out.Satisfiable ↔ f.Satisfiable := by
  constructor
  · rintro ⟨a,ha⟩
    obtain ⟨b,_,yes⟩ := (attempt_eval hit a).mp ha
    exact ⟨b,yes⟩
  · rintro ⟨a,yes⟩
    exact ⟨a,(attempt_eval hit a).mpr ⟨a,fun _ _ => rfl,yes⟩⟩

theorem attempt_bits {f out : CNF Nat} {q : Region} (hit : attempt f q = some out) :
    (encCNF out).length ≤ (encCNF f).length := by
  obtain ⟨_,g,_,paid⟩ := attempt_read hit
  obtain ⟨rfl,size⟩ := cap_exact.mp paid
  exact size

theorem attempt_rows {f out : CNF Nat} {q : Region} (hit : attempt f q = some out) :
    ∀ r ∈ out, r ∈ f ∨ r.length ≤ 2 := by
  obtain ⟨_,g,table,paid⟩ := attempt_read hit
  obtain ⟨rfl,_⟩ := cap_exact.mp paid
  intro r hr
  rcases List.mem_append.mp hr with old | fresh
  · exact Or.inl (TwoTerminal.mem_outside.mp old).1
  · obtain ⟨_,rfl⟩ := summarize_rows table fresh
    exact Or.inr (Nat.le_refl 2)

theorem attempt_vars {f out : CNF Nat} {q : Region} (hit : attempt f q = some out) :
    ∀ v ∈ out.distinctVars, v ∈ f.distinctVars ∧ v ∉ q.2 := by
  obtain ⟨⟨ok,left,right⟩,g,table,paid⟩ := attempt_read hit
  obtain ⟨rfl,_⟩ := cap_exact.mp paid
  intro v hv
  obtain ⟨r,hr,b,lit⟩ := CNF.mem_vars.mp (CNF.mem_distinctVars.mp hv)
  rcases List.mem_append.mp hr with outer | localRow
  · obtain ⟨original,absent⟩ := TwoTerminal.mem_outside.mp outer
    exact ⟨CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨r,original,b,lit⟩),absent (v,b) lit⟩
  · obtain ⟨p,rfl⟩ := summarize_rows table localRow
    simp only [forbidden,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at lit
    rcases lit with ⟨rfl,_⟩ | ⟨rfl,_⟩
    · exact ⟨left,ok.2.1⟩
    · exact ⟨right,ok.2.2.1⟩

theorem attempt_descent {f out : CNF Nat} {q : Region} (hit : attempt f q = some out) :
    out.numVars < f.numVars := by
  obtain ⟨⟨ok,_,_⟩,_⟩ := attempt_read hit
  obtain ⟨seed,inInterior⟩ := List.exists_mem_of_ne_nil q.2 ok.2.2.2.1
  have sub : out.distinctVars.toFinset ⊆ f.distinctVars.toFinset := fun v hv =>
    List.mem_toFinset.mpr ((attempt_vars hit v (List.mem_toFinset.mp hv)).1)
  have original := List.mem_toFinset.mpr (ok.2.2.2.2.1 inInterior)
  have absent : seed ∉ out.distinctVars.toFinset := fun hv =>
    (attempt_vars hit seed (List.mem_toFinset.mp hv)).2 inInterior
  have proper := Finset.ssubset_iff_subset_ne.mpr ⟨sub,fun same => absent (same.symm ▸ original)⟩
  simpa only [List.toFinset_card_of_nodup (CNF.nodup_distinctVars _),CNF.length_distinctVars] using
    Finset.card_lt_card proper

theorem other_local_unchanged {f out : CNF Nat} {q other : Region} (hit : attempt f q = some out)
    (different : ∀ v ∈ q.2, v ∉ other.2) (left : q.1.1 ∉ other.2) (right : q.1.2 ∉ other.2) :
    localRows out other.2 = localRows f other.2 := by
  obtain ⟨⟨ok,_,_⟩,g,table,paid⟩ := attempt_read hit
  obtain ⟨rfl,_⟩ := cap_exact.mp paid
  have closed := ok.2.2.2.2.2.2
  have noOverlap (r : Clause Nat) (hr : r ∈ f) (used : TwoTerminal.touches other.2 r = true) :
      TwoTerminal.touches q.2 r = false := by
    apply Bool.eq_false_of_not_eq_true
    intro both
    obtain ⟨l,hl,within⟩ := (TwoTerminal.touches_iff _ _).mp used
    have row := List.mem_filter.mpr ⟨hr,both⟩
    exact (closed r row l hl).elim (fun present => different _ present within)
      (fun endPt => endPt.elim (fun eq => left (eq ▸ within)) (fun eq => right (eq ▸ within)))
  have untouched : localRows g other.2 = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro r hr
    obtain ⟨old,l,hl,inside⟩ := TwoTerminal.mem_local.mp hr
    obtain ⟨phase,rfl⟩ := summarize_rows table old
    simp only [forbidden,List.mem_cons,List.not_mem_nil,or_false] at hl
    rcases hl with rfl | rfl
    · exact left inside
    · exact right inside
  change (outsideRows f q.2 ++ g).filter (TwoTerminal.touches other.2) = _
  rw [List.filter_append,show g.filter (TwoTerminal.touches other.2) = [] from untouched,List.append_nil]
  rw [TwoTerminal.outsideRows,List.filter_filter]
  apply List.filter_congr
  intro r hr
  by_cases h : TwoTerminal.touches other.2 r = true
  · simp [h,noOverlap r hr h]
  · have nope : TwoTerminal.touches other.2 r = false := Bool.eq_false_of_not_eq_true h
    simp [nope]

theorem other_table_unchanged {f out : CNF Nat} {q other : Region} (hit : attempt f q = some out)
    (different : ∀ v ∈ q.2, v ∉ other.2) (left : q.1.1 ∉ other.2) (right : q.1.2 ∉ other.2) :
    phaseAnswers out other = phaseAnswers f other := by
  simp only [phaseAnswers,specification,other_local_unchanged hit different left right]

theorem other_cap_unchanged {f out g : CNF Nat} {q other : Region} (hit : attempt f q = some out)
    (different : ∀ v ∈ q.2, v ∉ other.2) (left : q.1.1 ∉ other.2) (right : q.1.2 ∉ other.2) :
    (cap out other g).isSome = (cap f other g).isSome := by
  rw [Bool.eq_iff_iff,cap_local,cap_local,other_local_unchanged hit different left right]

end CanonicalResidual.ProjectionWidth.HullRegion
