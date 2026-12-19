import EffectiveHandoff
import BoundaryPeel

/-! A uniform two-branch handoff for a supplied row partition whose blocks
share at most one variable. The core bound is per restricted block, not on their union. -/
namespace CanonicalResidual.Coverage.PivotHandoff

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open ConflictTransversal ConflictTransversal.ClassRelaxation
open ChoiceCapacity.Transversal.Deficit EffectiveHandoff

abbrev Blocks := List (CNF Nat)
abbrev Plan := Nat × Blocks
abbrev P := encPair encNat (encList C)
abbrev Queries := List Input × List Input
abbrev E := encPair (encList Q) (encList Q)
abbrev Answers := List (Option Bool) × List (Option Bool)
abbrev D := encPair A A

def separated (v : Nat) : Blocks → Prop
  | [] => True
  | f::fs => (∀ x ∈ f.vars, x ∈ (fs.flatten : CNF Nat).vars → x = v) ∧ separated v fs

def independent : Blocks → Prop
  | [] => True
  | f::fs => (∀ x ∈ f.vars, x ∉ (fs.flatten : CNF Nat).vars) ∧ independent fs

private theorem independent_exact {fs : Blocks} (h : independent fs) :
    (fs.flatten : CNF Nat).Satisfiable ↔ ∀ f ∈ fs, f.Satisfiable := by
  induction fs with
  | nil =>
    constructor
    · simp
    · intro _
      exact ⟨fun _ => false,rfl⟩
  | cons f fs ih =>
    rcases h with ⟨apart, tail⟩
    have gluing := BoundaryPeel.append_on_boundary (f := f) (g := fs.flatten)
      (B := []) (a := fun _ => false) (fun x hx hg => (apart x hx hg).elim)
    change (f ++ fs.flatten : CNF Nat).Satisfiable ↔ _
    simpa only [BoundaryPeel.OnBoundary, List.not_mem_nil, false_implies, implies_true,
      true_and, CNF.Satisfiable, List.forall_mem_cons, ← ih tail] using gluing

def restricted (p : Plan) (b : Bool) : Blocks :=
  p.2.map (fun f => f.restrict p.1 b)

private theorem restrict_concat (fs : Blocks) (v : Nat) (b : Bool) :
    (fs.flatten : CNF Nat).restrict v b = ((restricted (v,fs) b).flatten : CNF Nat) := by
  induction fs with
  | nil => rfl
  | cons f fs ih => simp only [restricted,List.map_cons,List.flatten_cons] at *
                     rw [CNF.restrict_append,ih]

private theorem restrict_independent {v : Nat} {fs : Blocks} (h : separated v fs) (b : Bool) :
    independent (restricted (v,fs) b) := by
  induction fs with
  | nil => trivial
  | cons f fs ih =>
    rcases h with ⟨share,tail⟩
    refine ⟨?_,ih tail⟩
    intro x hx htail
    have first := Finset.mem_erase.mp (CNF.vars_restrict_subset (List.mem_toFinset.mpr hx))
    change x ∈ ((restricted (v,fs) b).flatten : CNF Nat).vars at htail
    rw [← restrict_concat] at htail
    have second := Finset.mem_erase.mp (CNF.vars_restrict_subset (List.mem_toFinset.mpr htail))
    exact first.1 (share x (List.mem_toFinset.mp first.2) (List.mem_toFinset.mp second.2))

theorem branch_exact {p : Plan} (sep : separated p.1 p.2) (b : Bool) :
    (∃ a : Nat → Bool, a p.1 = b ∧ (p.2.flatten : CNF Nat).eval a = true) ↔
      ∀ f ∈ restricted p b, f.Satisfiable := by
  rcases p with ⟨v,fs⟩
  rw [← independent_exact (restrict_independent sep b),← restrict_concat]
  constructor
  · rintro ⟨a,pin,hit⟩
    exact ⟨a,(CNF.eval_restrict_of_eq pin).trans hit⟩
  · rintro ⟨a,hit⟩
    exact ⟨Function.update a v b,Function.update_self ..,(CNF.eval_restrict ..).symm.trans hit⟩

def produce (compile : CNF Nat → Input) (p : Plan) : Queries :=
  ((restricted p false).map compile,(restricted p true).map compile)

def every (as : List (Option Bool)) : Bool := as.all (· == some true)

def merge (as : Answers) : Bool := every as.1 || every as.2

def answer {cap : Nat} (compile : CNF Nat → Input) (p : Plan) : Bool :=
  let qs := produce compile p
  merge (qs.1.map (HallProbe.Induced.solveTrim cap),qs.2.map (HallProbe.Induced.solveTrim cap))

theorem query_count (compile : CNF Nat → Input) (p : Plan) :
    (produce compile p).1.length + (produce compile p).2.length = 2 * p.2.length := by
  simp only [produce,restricted,List.length_map]
  omega

theorem answer_exact {cap : Nat} (compile : CNF Nat → Input) (p : Plan)
    (sep : separated p.1 p.2)
    (good : ∀ b f, f ∈ restricted p b →
      (Shape (compile f) ∧ within (compile f) cap = true) ∧
        (HasTransversal (compile f).1 ↔ f.Satisfiable)) :
    answer (cap := cap) compile p = true ↔ (p.2.flatten : CNF Nat).Satisfiable := by
  have one (b : Bool) :
      every (((restricted p b).map compile).map (HallProbe.Induced.solveTrim cap)) = true ↔
        ∀ f ∈ restricted p b, f.Satisfiable := by
    simp only [every,List.all_eq_true,List.forall_mem_map,beq_iff_eq]
    apply forall_congr'
    intro f
    apply forall_congr'
    intro hf
    obtain ⟨t,hit,cert⟩ := core_certified (good b f hf).1
    simpa [hit] using cert.trans (good b f hf).2
  simp only [answer,produce,merge,Bool.or_eq_true,one,← branch_exact sep]
  constructor
  · rintro (⟨a,_,ha⟩ | ⟨a,_,ha⟩) <;> exact ⟨a,ha⟩
  · rintro ⟨a,ha⟩
    cases pin : a p.1
    · exact Or.inl ⟨a,pin,ha⟩
    · exact Or.inr ⟨a,pin,ha⟩

theorem produce_poly (compile : CNF Nat → Input) (poly : ComputableInPolyTime compile C Q) :
    ComputableInPolyTime (produce compile) P E := by
  have run (b : Bool) : ComputableInPolyTime (fun p : Plan => (restricted p b).map compile) P (encList Q) := by
    have args := (snd P C).prod (((fst P C).fst').prod (const b))
    have one := poly.comp (TwoTerminal.restrict_poly.comp args)
    have m := mapWithInput
      (f := fun (p : Plan) (f : CNF Nat) => compile (f.restrict p.1 b)) (snd encNat (encList C)) one
    exact m.of_enc_eq (fun p => by simp [restricted,List.map_map,Function.comp_def])
  exact (run false).prod (run true)

theorem merge_poly : ComputableInPolyTime merge D encBool := by
  have yes := allWithInput (id' (encIn := A))
    (beq (snd A O) (const (encOut := O) (some true)))
  exact bool_or' (yes.comp (fst A A)) (yes.comp (snd A A))

/-- Writes both complete batches, runs the actual core, and combines them.
All three costs are in one polynomial for each fixed `cap`. -/
theorem answer_poly {cap : Nat} (compile : CNF Nat → Input) (poly : ComputableInPolyTime compile C Q) :
    ComputableInPolyTime (answer (cap := cap) compile) P encBool := by
  have asks := ComputableInPolyTime.map (HallProbe.Induced.solveTrim_poly cap)
  have both := (asks.comp (fst (encList Q) (encList Q))).prod
    (asks.comp (snd (encList Q) (encList Q)))
  exact merge_poly.comp (both.comp (produce_poly compile poly))

end CanonicalResidual.Coverage.PivotHandoff

#print axioms CanonicalResidual.Coverage.PivotHandoff.branch_exact
#print axioms CanonicalResidual.Coverage.PivotHandoff.answer_exact
#print axioms CanonicalResidual.Coverage.PivotHandoff.answer_poly
