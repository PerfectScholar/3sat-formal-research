import ResidualHornMinimumSamples

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples

open Cslib.Logic.PL Cslib.Complexity
open AffineRows (Eqn Equations)
open Cofactor (Assignment)
open Cofactor.HornBlock.Orientation (checks checks_width checks_exact oriented_horn solve_checks Renamable)
open PositiveDefects.OrientedHorn (prepare prepare_exact extract extractFrom extract_exact extractFrom_exact)
open CanonicalResidual.PinSummary.MomentBall (selections selections_exact selections_count)

set_option maxHeartbeats 1800000
set_option maxRecDepth 17000

abbrev MixedHolds := PositiveDefects.OrientedHorn.Holds

def missing (F : Equations) (present : Names) : Names :=
  (XORSAT.labels F).filter fun v => !present.contains v

def marks (f : CNF Nat) : Names := HornSAT.forced f (f.numVars + 1)

theorem board_read (F : Equations) (present : Names) :
    PositiveDefects.satisfied (F,[]) (PositiveDefects.assignment (missing F present)) ↔
      F.Holds (TernaryTable.assignment present) := by
  have read (e : Eqn) (he : e ∈ F) (v : Nat) (hv : v ∈ e.vars) :
      PositiveDefects.assignment (missing F present) v = TernaryTable.assignment present v := by
    have live := XORSAT.mem_labels.mpr ⟨e,he,hv⟩
    simp [PositiveDefects.assignment,missing,TernaryTable.assignment,live]
  simp only [PositiveDefects.satisfied,List.not_mem_nil,false_implies,implies_true,and_true]
  apply forall₂_congr
  intro e he
  unfold AffineEquation.Holds
  rw [List.map_congr_left (read e he)]

def candidate (q : Mixed) (t : Names) : Bool :=
  let f := branch q.2 t
  let names := marks f
  f.eval (TernaryTable.assignment names) && PositiveDefects.check (q.1,[]) (missing q.1 names)

theorem candidate_exact (p : Mixed) (t : Names) :
    candidate p t = true ↔ (branch p.2 t).eval (least p.2 t) = true ∧
      p.1.Holds (least p.2 t) := by
  simp only [candidate,Bool.and_eq_true,PositiveDefects.check_exact,board_read]
  rfl

def search (cap : Nat) (p : Mixed) : Bool :=
  (selections cap (XORSAT.labels p.1)).any (candidate p)

theorem search_exact {cap : Nat} {p : Mixed} (horn : p.2.IsHorn) (within : p.1.length ≤ cap) :
    search cap p = true ↔ ∃ a, MixedHolds p a := by
  rw [search,List.any_eq_true]
  constructor
  · rintro ⟨t,_,yes⟩
    obtain ⟨extended,board⟩ := (candidate_exact ..).mp yes
    exact ⟨_,board,((branch_exact ..).mp extended).1⟩
  · intro yes
    obtain ⟨t,len,scope,consistent,board⟩ := seed_bound horn yes
    exact ⟨t,(selections_exact ..).mpr ⟨len.trans within,scope⟩,
      (candidate_exact ..).mpr ⟨consistent,board⟩⟩

theorem search_candidates (cap : Nat) (p : Mixed) :
    (selections cap (XORSAT.labels p.1)).length = ((XORSAT.labels p.1).length+1)^cap :=
  selections_count ..

def shifted (mask : Assignment) (e : Eqn) : Eqn :=
  PositiveDefects.OrientedHorn.shift (fun v => !mask v) e

theorem shifted_exact (mask a : Assignment) (e : Eqn) :
    (shifted mask e).Holds a ↔ e.Holds (PolarityChange.assignment mask a) := by
  have invert : PolarityChange.assignment (fun v => !mask v) (fun v => !a v) =
      PolarityChange.assignment mask a := by
    funext v
    cases h : mask v <;> cases g : a v <;>
      simp [PolarityChange.assignment,SignedPropagationSubstitution.signedValue,h,g]
  simpa only [Bool.not_not,invert,shifted] using
    (PositiveDefects.OrientedHorn.shift_exact (fun v => !mask v) (fun v => !a v) e)

def paint (p : Mixed) (mask : Assignment) : Mixed :=
  (p.1.map (shifted mask),PolarityChange.formula mask p.2)

theorem paint_exact (p : Mixed) (mask : Assignment) :
    (∃ a, MixedHolds (paint p mask) a) ↔ ∃ a, MixedHolds p a := by
  have one (a : Assignment) : MixedHolds (paint p mask) a ↔ MixedHolds p (PolarityChange.assignment mask a) := by
    simp only [MixedHolds,PositiveDefects.OrientedHorn.Holds,paint,AffineSystem.Holds,List.forall_mem_map,shifted_exact,PolarityChange.formula_eval]
  exact ⟨fun ⟨a,ha⟩ => ⟨_,(one a).mp ha⟩,fun ⟨a,ha⟩ =>
    ⟨_,(one _).mpr (by rwa [PolarityChange.assignment_inverse])⟩⟩

def process (cap : Nat) (q : Mixed) : Option Bool :=
  if q.1.length ≤ cap then
    let test := checks q.2
    if TwoSAT.solve test then some (search cap (paint q (TwoSAT.assignment test))) else none
  else none

theorem process_exact {cap : Nat} {q : Mixed} {b : Bool} (hit : process cap q = some b) :
    b = true ↔ ∃ a,MixedHolds q a := by
  by_cases within : q.1.length ≤ cap
  · by_cases valid : TwoSAT.solve (checks q.2) = true
    · have val : search cap (paint q (TwoSAT.assignment (checks q.2))) = b := by
        simpa [process,within,valid] using hit
      rw [← val]
      exact (search_exact (oriented_horn valid) (by simpa [paint] using within)).trans (paint_exact ..)
    · simp [process,within,valid] at hit
  · simp [process,within] at hit

theorem process_total {cap : Nat} {q : Mixed}
    (within : q.1.length ≤ cap) (renamable : Renamable q.2) :
    ∃ b, process cap q = some b :=
  ⟨search cap (paint q (TwoSAT.assignment (checks q.2))),by simp [process,within,(solve_checks _).mpr renamable]⟩

def runMixed (cap : Nat) (q : Mixed) : Option Bool :=
  if XORSAT.solve q.1 then process cap (prepare q) else some false

theorem runMixed_exact {cap : Nat} {q : Mixed} {b : Bool} (hit : runMixed cap q = some b) :
    b = true ↔ ∃ a,MixedHolds q a := by
  by_cases valid : XORSAT.solve q.1 = true
  · have value : process cap (prepare q) = some b := by simpa [runMixed,valid] using hit
    exact (process_exact value).trans (prepare_exact q)
  · have value : b = false := by simpa [runMixed,valid,eq_comm] using hit
    subst b
    simp only [Bool.false_eq_true,false_iff]
    rintro ⟨a,ha,_⟩
    exact valid ((XORSAT.solve_eq_true_iff _).mpr ⟨a,ha⟩)

def runCNF (cap : Nat) (f : CNF Nat) : Option Bool :=
  let first := runMixed cap (extract f)
  if first.isSome then first else runMixed cap (extractFrom f f)

theorem runCNF_exact {cap : Nat} {f : CNF Nat} {b : Bool} (hit : runCNF cap f = some b) :
    b = true ↔ f.Satisfiable := by
  by_cases first : (runMixed cap (extract f)).isSome = true
  · have value : runMixed cap (extract f) = some b := by simpa [runCNF,first] using hit
    exact (runMixed_exact value).trans (exists_congr (extract_exact f))
  · have value : runMixed cap (extractFrom f f) = some b := by simpa [runCNF,first] using hit
    exact (runMixed_exact value).trans (exists_congr (extractFrom_exact (List.Sublist.refl f).subset))

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples
