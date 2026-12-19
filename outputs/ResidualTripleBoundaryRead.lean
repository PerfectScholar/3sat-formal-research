import ResidualTripleBoundaryProject
import ResidualComplementaryTripleProject

/-! Read mixed-width demands on a private complementary triple from ordinary clauses. -/
namespace CanonicalResidual.ComplementaryTriple.Boundary

open Cslib.Logic.PL

def clausePart (k : Anchor) (r : Clause Nat) : Piece := ((innerLits k r).map (normalize k),outerLits k r)

def skipPair (k : Anchor) (r : Clause Nat) : Bool := !(isAnchor k r || isOpposite k r)

def read (k : Anchor) (f : CNF Nat) : List Piece := (f.filter fun r => touches k r && skipPair k r).map (clausePart k)

def goodTest (xs : List Piece) : Bool :=
  let ls := slots xs
  (ls.dedup.length == ls.length) && ls.all (fun l => decide (l.1 < 3)) &&
    xs.all (fun p => decide (0 < p.1.length) && decide (p.1.length + p.2.length ≤ 3))

theorem goodTest_exact {xs : List Piece} : goodTest xs = true ↔ Good xs := by
  simp only [goodTest,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨same,within⟩,sizes⟩
    have eq := (List.dedup_sublist (slots xs)).eq_of_length same
    exact ⟨List.dedup_eq_self.mp eq,fun r used l lit => within l (List.mem_flatMap.mpr ⟨r,used,lit⟩),
      fun r used => (sizes r used).1,fun r used => (sizes r used).2⟩
  · intro good
    have size : (slots xs).dedup.length = (slots xs).length := congrArg List.length (List.dedup_eq_self.mpr good.unique)
    refine ⟨⟨size,?_⟩,fun r used => ⟨good.nonempty r used,good.width r used⟩⟩
    intro l located
    obtain ⟨r,seen,inside⟩ := List.mem_flatMap.mp located
    exact good.bounded r seen l inside

def check (k : Anchor) (f : CNF Nat) : Bool :=
  distinct k && f.any (isAnchor k) && f.any (isOpposite k) && goodTest (read k f)

def compile (k : Anchor) (f : CNF Nat) : CNF Nat := remainder k f ++ project (read k f)

def find (f : CNF Nat) : Option (Clause Nat) :=
  (f.filter (fun r => r.length == 3)).find? (fun r => check (anchorOf r) f)

def tryProject (f : CNF Nat) : Option (CNF Nat) := (find f).map (fun r => compile (anchorOf r) f)

private theorem inner_eval {k : Anchor} {r : Clause Nat} (b : Nat → Bool) :
    holds (readPhase k b) (clausePart k r) = Clause.eval b (innerLits k r) := by
  change ((innerLits k r).map (normalize k)).any _ = _
  apply Bool.eq_iff_iff.mpr
  rw [List.any_eq_true,Clause.eval_eq_true_iff]
  constructor
  · rintro ⟨l,used,on⟩
    obtain ⟨x,seen,rfl⟩ := List.mem_map.mp used
    have inside := (List.mem_filter.mp seen).2
    exact ⟨x,seen,by simpa only [Literal.eval_eq_true_iff] using ((normal_eval k b x inside).symm.trans on)⟩
  · rintro ⟨l,seen,on⟩
    have inside := (List.mem_filter.mp seen).2
    exact ⟨normalize k l,List.mem_map_of_mem seen,(normal_eval k b l inside).trans (by simpa only [Literal.eval_eq_true_iff] using on)⟩

theorem part_eval (k : Anchor) (r : Clause Nat) (a : Nat → Bool) : Clause.eval a r = true ↔
    holds (readPhase k a) (clausePart k r) = true ∨ Clause.eval a (clausePart k r).2 = true := by
  rw [inner_eval]
  change Clause.eval a r = true ↔ Clause.eval a (innerLits k r) = true ∨ Clause.eval a (outerLits k r) = true
  simp only [Clause.eval_eq_true_iff,innerLits,outerLits,List.mem_filter]
  constructor
  · rintro ⟨l,seen,yes⟩
    cases together : privateName k l.1
    · exact Or.inr ⟨l,⟨seen,by simp [together]⟩,yes⟩
    · exact Or.inl ⟨l,⟨seen,together⟩,yes⟩
  · rintro (⟨l,⟨seen,_⟩,yes⟩ | ⟨l,⟨seen,_⟩,yes⟩) <;> exact ⟨l,seen,yes⟩

private theorem phase_core (k : Anchor) (a : Nat → Bool) : readPhase k a ∈ phases ↔
    Clause.eval a (headRow k) = true ∧ Clause.eval a ((headRow k).map flip) = true := by
  rw [anchor_eval,opposite_eval]
  exact phase_mem ..

private theorem split_matches {k : Anchor} {f : CNF Nat}
    (pos : f.any (isAnchor k) = true) (neg : f.any (isOpposite k) = true) (b : Nat → Bool) :
    f.eval b = true ↔ (remainder k f).eval b = true ∧ readPhase k b ∈ phases ∧
      ∀ p ∈ read k f, holds (readPhase k b) p = true ∨ Clause.eval b p.2 = true := by
  rw [CNF.eval_eq_true_iff]
  constructor
  · intro model
    obtain ⟨r,used,ready⟩ := List.any_eq_true.mp pos
    obtain ⟨s,seen,flipped⟩ := List.any_eq_true.mp neg
    have a := (sameRow_eval ready b).symm.trans (model r used)
    have c := (sameRow_eval flipped b).symm.trans (model s seen)
    refine ⟨(CNF.eval_eq_true_iff ..).mpr (fun q h => model q (List.mem_filter.mp h).1), (phase_core ..).mpr ⟨a,c⟩,?_⟩
    intro p origin
    obtain ⟨raw,inF,rfl⟩ := List.mem_map.mp origin
    exact (part_eval ..).mp (model raw (List.mem_filter.mp inF).1)
  · rintro ⟨rest,chosen,links⟩ r used
    by_cases side : touches k r = true
    · by_cases either : (isAnchor k r || isOpposite k r) = true
      · obtain ⟨a,c⟩ := (phase_core ..).mp chosen
        rcases Bool.or_eq_true_iff.mp either with p | q
        · exact (sameRow_eval p b).trans a
        · exact (sameRow_eval q b).trans c
      · have piece : clausePart k r ∈ read k f := List.mem_map_of_mem (List.mem_filter.mpr ⟨used,by simp [side,skipPair,either]⟩)
        exact (part_eval ..).mpr (links _ piece)
    · exact (CNF.eval_eq_true_iff ..).mp rest r (List.mem_filter.mpr ⟨used,by simp [side]⟩)

private theorem outside_agrees {k : Anchor} {a b : Nat → Bool} (agree : Agree k b a) {r : Clause Nat}
    (free : ∀ l ∈ r, privateName k l.1 = false) : Clause.eval b r = true ↔ Clause.eval a r = true := by
  rw [Clause.eval_eq_true_iff,Clause.eval_eq_true_iff]
  constructor
  · rintro ⟨l,seen,yes⟩
    exact ⟨l,seen,(agree _ (free l seen)).symm.trans yes⟩
  · rintro ⟨l,seen,yes⟩
    exact ⟨l,seen,(agree _ (free l seen)).trans yes⟩

private theorem part_agrees {k : Anchor} {a b : Nat → Bool} (agree : Agree k b a) {f : CNF Nat} {p : Piece}
    (used : p ∈ read k f) : Clause.eval b p.2 = true ↔ Clause.eval a p.2 = true := by
  obtain ⟨r,_,rfl⟩ := List.mem_map.mp used
  apply outside_agrees agree
  intro l used
  simpa only [Bool.not_eq_true'] using (List.mem_filter.mp used).2

private theorem remainder_agrees {k : Anchor} {a b : Nat → Bool} (agree : Agree k b a) (f : CNF Nat) :
    (remainder k f).eval b = true ↔ (remainder k f).eval a = true := by
  have same (r : Clause Nat) (used : r ∈ remainder k f) : Clause.eval b r = true ↔ Clause.eval a r = true := by
    apply outside_agrees agree
    intro l inside
    have absent : touches k r = false := by simpa only [Bool.not_eq_true'] using (List.mem_filter.mp used).2
    have notOn : ¬ privateName k l.1 = true := fun h => by
      have bad : touches k r = true := List.any_eq_true.mpr ⟨l,inside,h⟩
      simp [absent] at bad
    exact Bool.eq_false_iff.mpr notOn
  simp only [CNF.eval_eq_true_iff]
  exact ⟨fun h r hr => (same r hr).mp (h r hr),fun h r hr => (same r hr).mpr (h r hr)⟩

theorem compile_exact {k : Anchor} {f : CNF Nat} (verified : check k f = true) (a : Nat → Bool) :
    (compile k f).eval a = true ↔ ∃ b : Nat → Bool, Agree k b a ∧ f.eval b = true := by
  simp only [check,Bool.and_eq_true] at verified
  obtain ⟨⟨⟨apart,pos⟩,neg⟩,good⟩ := verified
  rw [compile,CNF.eval_append,Bool.and_eq_true,project_exact (goodTest_exact.mp good)]
  constructor
  · rintro ⟨rest,s,within,all⟩
    let b := setPhase k s a
    have agree : Agree k b a := fun _ off => setPhase_external off
    have restored : readPhase k b = s := setPhase_read apart s a
    refine ⟨b,agree,(split_matches pos neg b).mpr ⟨(remainder_agrees agree f).mpr rest,restored ▸ within,?_⟩⟩
    intro p used
    rw [restored,part_agrees agree used]
    exact all p used
  · rintro ⟨b,agree,model⟩
    obtain ⟨rest,inside,all⟩ := (split_matches pos neg b).mp model
    refine ⟨(remainder_agrees agree f).mp rest,readPhase k b,inside,?_⟩
    intro p used
    rw [← part_agrees agree used]
    exact all p used

theorem tryProject_cert {f g : CNF Nat} (result : tryProject f = some g) :
    ∃ k, check k f = true ∧ compile k f = g := by
  cases h : find f with
  | none => simp [tryProject,h] at result
  | some r =>
    have cert : check (anchorOf r) f = true := List.find?_some (p := fun q => check (anchorOf q) f) h
    exact ⟨anchorOf r,cert,by simpa [tryProject,h] using result⟩

theorem tryProject_exact {f g : CNF Nat} (result : tryProject f = some g) : g.Satisfiable ↔ f.Satisfiable := by
  obtain ⟨k,cert,rfl⟩ := tryProject_cert result
  constructor
  · rintro ⟨a,well⟩
    obtain ⟨b,_,sat⟩ := (compile_exact cert a).mp well
    exact ⟨b,sat⟩
  · rintro ⟨b,sat⟩
    exact ⟨b,(compile_exact cert b).mpr ⟨b,fun _ _ => rfl,sat⟩⟩

theorem tryProject_bounds {f g : CNF Nat} (result : tryProject f = some g)
    (width : ∀ r ∈ f, r.length ≤ 3) : g.length ≤ f.length + 64 ∧ ∀ r ∈ g, r.length ≤ 6 := by
  obtain ⟨k,_,rfl⟩ := tryProject_cert result
  constructor
  · rw [compile,List.length_append]
    exact Nat.add_le_add (List.length_filter_le _ _) (project_clause_count _)
  · intro r used
    rcases List.mem_append.mp used with keep | new
    · exact (width r (List.mem_filter.mp keep).1).trans (by decide)
    · exact project_width _ r new

def wideRaw : CNF Nat := [[(0,true),(1,true),(2,true)],[(0,false),(1,false),(2,false)],
  [(0,true),(3,true),(4,true)],[(1,true),(5,true),(6,true)],[(2,true),(7,true),(8,true)]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem wideRaw_projects : tryProject wideRaw = some [wideClause] := by decide

theorem wideRaw_signedCap (l : Literal Nat) : wideRaw.flatten.count l ≤ 2 := by
  by_cases used : l ∈ wideRaw.flatten
  · exact (show ∀ l ∈ wideRaw.flatten, wideRaw.flatten.count l ≤ 2 from by decide) l used
  · rw [List.count_eq_zero_of_not_mem used]
    decide

theorem wideRaw_requires_width_six (summary : Key) (exact : ∀ a : Nat → Bool, Holds a summary ↔
    ∃ b : Nat → Bool, Agree ((0,true),(1,true),(2,true)) b a ∧ wideRaw.eval b = true) :
    ∃ r ∈ summary, 6 ≤ r.card := by
  let k : Anchor := ((0,true),(1,true),(2,true))
  have verified : check k wideRaw = true := by decide
  have same : compile k wideRaw = project wide := by
    have remaining : remainder k wideRaw = [] := by decide
    have parts : read k wideRaw = wide := by decide
    simp [compile,remaining,parts]
  apply width_six_required summary
  intro a
  exact (exact a).trans ((compile_exact verified a).symm.trans (by rw [same,project_exact good_wide]))

end CanonicalResidual.ComplementaryTriple.Boundary

#print axioms CanonicalResidual.ComplementaryTriple.Boundary.compile_exact
#print axioms CanonicalResidual.ComplementaryTriple.Boundary.tryProject_exact
#print axioms CanonicalResidual.ComplementaryTriple.Boundary.wideRaw_requires_width_six
