import ResidualAffineBoundaryCoverNative

/-! Solve a conjunction of checked local unions over one shared public alphabet. -/
namespace CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded.Boundary.Cover.Batch

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Cofactor (Assignment)
open AffineRows (Equations encSystem)

set_option maxHeartbeats 1150000

abbrev Input := List Four × List Nat

def ready (p : Four × List Nat) : Bool := (phases p.1).all fun f =>
  f.vars.all p.2.contains && f.all (fun r => Decidable.decide (r.length ≤ 2))

theorem ready_exact (p : Four × List Nat) : ready p = true ↔ ScopedBinary p.2 (phases p.1) := by
  simp only [ready,ScopedBinary,List.all_eq_true,Bool.and_eq_true,List.contains_iff_mem,decide_eq_true_eq]
  rfl

def accepted (p : Four × List Nat) : Option Equations := if ready p then check p else none

theorem accepted_exact {p : Four × List Nat} {H : Equations} (hit : accepted p = some H) :
    Represents p.2 (phases p.1) H := by
  unfold accepted at hit
  split at hit
  · exact check_exact ((ready_exact p).mp (by assumption)) hit
  · contradiction

theorem accepted_complete (p : Four × List Nat) : (accepted p).isSome = true ↔
    ScopedBinary p.2 (phases p.1) ∧ ∃ H, Represents p.2 (phases p.1) H := by
  by_cases shape : ready p = true
  · have sc := (ready_exact p).mp shape
    simpa [accepted,shape,sc] using (check_complete sc)
  · have no := (ready_exact p).not.mp shape
    simp [accepted,shape,no]

def reports (p : Input) : List (Option Equations) := p.1.map fun f => accepted (f,p.2)

def assemble (bs : List (Option Equations)) : Option Equations :=
  if bs.all Option.isSome then some (bs.flatMap (·.getD [])) else none

def compile (p : Input) : Option Equations := assemble (reports p)

def Models (p : Input) (a : Assignment) : Prop := ∀ f ∈ p.1, Members (phases f) a

theorem compile_exact {p : Input} {H : Equations} (hit : compile p = some H) (a : Assignment) :
    H.Holds a ↔ Models p a := by
  unfold compile assemble at hit
  split at hit
  · rename_i all
    obtain rfl := Option.some.inj hit
    have known (f : Four) (used : f ∈ p.1) : ∃ G, accepted (f,p.2) = some G := by
      have existsReport := List.all_eq_true.mp all _ (List.mem_map_of_mem used)
      cases h : accepted (f,p.2) with
      | none => simp [h] at existsReport
      | some G => exact ⟨G,rfl⟩
    simp only [AffineSystem.Holds,List.forall_mem_flatMap,Models]
    constructor
    · intro combined f used
      obtain ⟨G,h⟩ := known f used
      have fit := combined (accepted (f,p.2)) (List.mem_map_of_mem used)
      rw [h,Option.getD_some] at fit
      exact ((accepted_exact h).2 a).mp fit
    · intro localModel o used
      obtain ⟨f,mem,rfl⟩ := List.mem_map.mp used
      obtain ⟨G,h⟩ := known f mem
      rw [h,Option.getD_some]
      exact ((accepted_exact h).2 a).mpr (localModel f mem)
  · contradiction

theorem compile_complete (p : Input) : (compile p).isSome = true ↔
    ∀ f ∈ p.1, ScopedBinary p.2 (phases f) ∧ ∃ H, Represents p.2 (phases f) H := by
  have all : (reports p).all Option.isSome = true ↔
      ∀ f ∈ p.1, ScopedBinary p.2 (phases f) ∧ ∃ H, Represents p.2 (phases f) H := by
    simp only [reports,List.all_eq_true,List.forall_mem_map,accepted_complete]
  rw [← all]
  unfold compile assemble
  by_cases ok : (reports p).all Option.isSome = true <;> simp [ok]

def solve (p : Input) : Option Bool := (compile p).map XORSAT.solve

theorem solve_exact {p : Input} {b : Bool} (hit : solve p = some b) : b = true ↔ ∃ a, Models p a := by
  cases h : compile p with
  | none => simp [solve,h] at hit
  | some H =>
    have answer : XORSAT.solve H = b := by simpa [solve,h] using hit
    rw [← answer]
    exact (XORSAT.solve_eq_true_iff H).trans (exists_congr (compile_exact h))

private abbrev C := encCNF
private abbrev F := encPair (encPair C C) (encPair C C)
private abbrev Fs := encList F
private abbrev N := encNat
private abbrev V := encList N
private abbrev B := encBool
private abbrev G := encSystem
private abbrev O := encOption G
private abbrev Os := encList O
private abbrev FV := encPair F V
private abbrev I := encPair Fs V

theorem ready_poly : ComputableInPolyTime ready FV B := by
  let sub := encPair FV C
  let formula := snd FV C
  let names := (CNF.computableInPolyTime_vars N).comp formula
  let member := contains ((fst sub N).fst'.snd') (snd sub N)
  let scope := allWithInput (test := fun (p : (Four × List Nat) × CNF Nat) v => p.1.2.contains v) names member
  exact allWithInput (phases_poly.comp (fst F V))
    (bool_and' scope ((computableInPolyTime_all_length_le 2).comp formula))

attribute [local irreducible] ready check in
theorem accepted_poly : ComputableInPolyTime accepted FV O :=
  ready_poly.ite check_poly (const none)

theorem reports_poly : ComputableInPolyTime reports I Os := by
  exact mapWithInput (f := fun (p : Input) f => accepted (f,p.2)) (fst Fs V)
    (accepted_poly.comp ((snd I F).prod ((fst I F).snd')))

theorem assemble_poly : ComputableInPolyTime assemble Os O := by
  let item := snd Os O
  have summary := flatMapWithInput (f := fun (_ : List (Option Equations)) o => o.getD [])
    (id' (encIn := Os)) (optionGetDWithInput item (const ([] : Equations)))
  let all := allWithInput (test := fun (_ : List (Option Equations)) o => o.isSome)
    (id' (encIn := Os)) (optionIsSome item)
  exact all.ite ((optionSome G).comp summary) (const none)

theorem compile_poly : ComputableInPolyTime compile I O := assemble_poly.comp reports_poly

attribute [local irreducible] compile in
theorem solve_poly : ComputableInPolyTime solve I (encOption B) := by
  have output := (optionSome B).comp (XORSAT.computableInPolyTime_solve.comp (snd I G))
  apply (optionElimWithInput (body := fun (_ : Input) H => some (XORSAT.solve H)) compile_poly (const none) output).of_enc_eq
  intro p
  cases h : compile p <;> simp [solve,h]

end CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded.Boundary.Cover.Batch
