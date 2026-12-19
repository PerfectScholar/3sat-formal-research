import ResidualCyclicWindowWireInterfaceNative
import ResidualScopeGuardWitnessPropagationPrivateSplitJointComponentCutsNative
import ResidualBinaryTorsoPathActual

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.ProjectionWidth.HullSplit (meet)
open BinaryTorsoPath.Mixed (meet_exact_for meet_total_for meet_poly orElse_sound orElse_later orElse_poly)
open CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.CoverageAnchors.SharedPhases.DoublePhases.SharedTorso.SeedOverlay.CoveringPhases.Components
  (pieces pieces_poly)
open CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.Frontier
  (width decideWithPolyBudget decideWithPolyBudget_poly decideWithPolyBudget_exact decideWithPolyBudget_of_width)
open CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.WitnessBatch.Propagation.PrivateSplit.Joint.ComponentCuts
  (cut cut_exact branchAnswer choose alternatives alternatives_poly)

private abbrev C := encCNF
private abbrev O := encOption encBool

def factoredFrontier (d : Nat) (f : CNF Nat) : Option Bool :=
  if Probe.emptyRow f then some false
  else meet ((pieces f).map fun p => decideWithPolyBudget d p.2)

theorem factoredFrontier_exact {d : Nat} {f : CNF Nat} {b : Bool}
    (got : factoredFrontier d f = some b) : b = true ↔ f.Satisfiable := by
  unfold factoredFrontier at got
  split at got
  · rename_i empty
    obtain rfl := Option.some.inj got
    have no : ¬ f.Satisfiable := by
      rintro ⟨a,ha⟩
      have bad := (CNF.eval_eq_true_iff a f).mp ha [] ((Probe.emptyRow_iff f).mp empty)
      cases bad
    simp [no]
  · rename_i no
    exact meet_exact_for _ decideWithPolyBudget_exact
      (fun hit => no ((Probe.emptyRow_iff f).mpr hit)) got

theorem factoredFrontier_total {d : Nat} {f : CNF Nat}
    (ternary : ∀ r ∈ f, r.length ≤ 3)
    (fits : ∀ p ∈ pieces f, 2^(width [] p.2) ≤ ((C p.2).length+1)^d) :
    ∃ b, factoredFrontier d f = some b := by
  unfold factoredFrontier
  split
  · exact ⟨false,rfl⟩
  · apply meet_total_for
    intro p hp
    have partWide : ∀ r ∈ p.2, r.length ≤ 3 := by
      obtain ⟨names,_,rfl⟩ := List.mem_map.mp hp
      exact fun r hr => ternary r (TwoTerminal.mem_local.mp hr).1
    exact ⟨_,decideWithPolyBudget_of_width partWide (fits p hp)⟩

attribute [local irreducible] ComputableInPolyTime in
theorem factoredFrontier_poly (d : Nat) : ComputableInPolyTime (factoredFrontier d) C O := by
  let localTest := (decideWithPolyBudget_poly d).comp (snd (encList encNat) C)
  exact Probe.emptyRow_poly.ite (const (some false)) (meet_poly.comp ((map localTest).comp pieces_poly))

def hubFrontier (d : Nat) (f : CNF Nat) : Option Bool :=
  (factoredFrontier d f).orElse (fun _ => choose (alternatives (factoredFrontier d) f))

private theorem choose_result {rs : List (Option Bool)} {b : Bool}
    (got : choose rs = some b) : some b ∈ rs := by
  cases reply : rs.find? Option.isSome with
  | none => simp [choose,reply] at got
  | some r =>
    have eq : r = some b := by simpa [choose,reply] using got
    exact eq ▸ List.mem_of_find?_eq_some reply

private theorem choose_total {rs : List (Option Bool)} {b : Bool} (hit : some b ∈ rs) :
    ∃ c, choose rs = some c := by
  cases reply : rs.find? Option.isSome with
  | none => exact ((List.find?_eq_none.mp reply) _ hit rfl).elim
  | some r =>
    have live : r.isSome = true := List.find?_some reply
    cases r with
    | none => simp at live
    | some c => exact ⟨c,by simp [choose,reply]⟩

theorem hubFrontier_exact {d : Nat} {f : CNF Nat} {b : Bool}
    (got : hubFrontier d f = some b) : b = true ↔ f.Satisfiable := by
  apply orElse_sound (fun _ => factoredFrontier_exact) _ got
  intro c ok
  obtain ⟨v,_,tested⟩ := List.mem_map.mp (choose_result ok)
  exact cut_exact factoredFrontier_exact (f := f) (v := v) tested

theorem hubFrontier_of_hub {d v : Nat} {f : CNF Nat} (live : v ∈ f.distinctVars)
    (ternary : ∀ r ∈ f, r.length ≤ 3)
    (fits : ∀ b : Bool, ∀ p ∈ pieces (f.restrict v b), 2^(width [] p.2) ≤ ((C p.2).length+1)^d) :
    ∃ b, hubFrontier d f = some b := by
  have after (b : Bool) : ∃ c, factoredFrontier d (f.restrict v b) = some c :=
    factoredFrontier_total (fun r hr => by
      obtain ⟨c,hc,_,_,len⟩ := CNF.exists_clause_subset_of_mem_restrict hr
      exact len.trans (ternary c hc)) (fits b)
  obtain ⟨lo,left⟩ := after false
  obtain ⟨hi,right⟩ := after true
  have ready : ∃ c, cut (factoredFrontier d) f v = some c := by
    cases lo <;> cases hi <;> simp [cut,left,right,branchAnswer]
  obtain ⟨b,hit⟩ := ready
  exact orElse_later (choose_total (List.mem_map.mpr ⟨v,live,hit⟩))

attribute [local irreducible] ComputableInPolyTime in
theorem hubFrontier_poly (d : Nat) : ComputableInPolyTime (hubFrontier d) C O := by
  let T := encList O
  have found := findWithInput (test := fun (_ : List (Option Bool)) v => v.isSome)
    (id' (encIn := T)) (optionIsSome (snd T O))
  have first : ComputableInPolyTime choose T O :=
    (optionElimWithInput (body := fun (_ : List (Option Bool)) a => a)
      found (const none) (snd T O)).of_enc_eq (fun xs => by
        change O ((xs.find? Option.isSome).join) = O ((xs.find? Option.isSome).elim none id)
        cases xs.find? Option.isSome <;> rfl)
  exact orElse_poly (factoredFrontier_poly d) (first.comp (alternatives_poly (factoredFrontier_poly d)))

def wireHubFrontier (d : Nat) (q : CopyQuery) : Option Bool :=
  if wireDistinct q then
    let f := wireQuotient q
    (hubFrontier d f).orElse (fun _ => decideWithPolyBudget d f)
  else none

theorem wireHubFrontier_exact {d : Nat} {q : CopyQuery} {b : Bool}
    (got : wireHubFrontier d q = some b) : b = true ↔ (wiredFormula q).Satisfiable := by
  unfold wireHubFrontier at got
  split at got
  · rename_i distinct
    exact (orElse_sound (fun _ => hubFrontier_exact) (fun _ => decideWithPolyBudget_exact) got).trans
      (wireQuotient_exact ((wireDistinct_exact q).mp distinct))
  · contradiction

theorem wireHubFrontier_retains {d : Nat} {q : CopyQuery} {b : Bool} (old : wireFrontier d q = some b) :
    wireHubFrontier d q = some b := by
  by_cases distinct : wireDistinct q = true
  · have fallback : decideWithPolyBudget d (wireQuotient q) = some b := by
      simpa only [wireFrontier,distinct,ite_true] using old
    cases fast : hubFrontier d (wireQuotient q) with
    | none => simp [wireHubFrontier,distinct,fast,fallback]
    | some c =>
      have same : c = b := Bool.eq_iff_iff.mpr ((hubFrontier_exact fast).trans (decideWithPolyBudget_exact fallback).symm)
      simp [wireHubFrontier,distinct,fast,same]
  · simp [wireFrontier,distinct] at old

theorem wireHubFrontier_of_hub {d v : Nat} {q : CopyQuery} (distinct : q.2.2.flatten.Nodup)
    (wide : ∀ r ∈ q.1, r.length ≤ 3) (live : v ∈ (wireQuotient q).distinctVars)
    (fits : ∀ b : Bool, ∀ p ∈ pieces ((wireQuotient q).restrict v b),
      2^(width [] p.2) ≤ ((C p.2).length+1)^d) :
    ∃ b, wireHubFrontier d q = some b := by
  obtain ⟨b,known⟩ := hubFrontier_of_hub live (wireQuotient_ternary wide) fits
  exact ⟨b,by simp [wireHubFrontier,(wireDistinct_exact q).mpr distinct,known]⟩

/-- Account for every piece of every tested cofactor, the initial pieces, and one global fallback. -/
theorem wireHubFrontier_piece_budget (f : CNF Nat) :
    (pieces f).length + (f.distinctVars.map fun v =>
      (pieces (f.restrict v false)).length + (pieces (f.restrict v true)).length).sum + 1 ≤
      f.numVars + (f.numVars * (f.numVars + f.numVars)) + 1 := by
  have partCount (g : CNF Nat) : (pieces g).length ≤ g.numVars := by
    simp only [pieces,List.length_map]
    exact (ClosedComponentSqueeze.components_count g).2
  let calls (v : Nat) := (pieces (f.restrict v false)).length + (pieces (f.restrict v true)).length
  have one (v : Nat) : calls v ≤ f.numVars + f.numVars :=
    Nat.add_le_add ((partCount _).trans (CNF.numVars_restrict_le f v false))
      ((partCount _).trans (CNF.numVars_restrict_le f v true))
  have total (xs : List Nat) : (xs.map calls).sum ≤ xs.length * (f.numVars + f.numVars) := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
      exact (Nat.add_le_add (one x) ih).trans_eq (Nat.add_comm _ _)
  have budget := total f.distinctVars
  rw [CNF.length_distinctVars] at budget
  exact Nat.add_le_add_right (Nat.add_le_add (partCount f) budget) 1

attribute [local irreducible] ComputableInPolyTime in
theorem wireHubFrontier_poly (d : Nat) : ComputableInPolyTime (wireHubFrontier d) encCopyQuery O :=
  wireDistinct_poly.ite ((orElse_poly (hubFrontier_poly d) (decideWithPolyBudget_poly d)).comp wireQuotient_poly)
    (const none)

#print axioms factoredFrontier_exact
#print axioms factoredFrontier_total
#print axioms factoredFrontier_poly
#print axioms hubFrontier_exact
#print axioms hubFrontier_of_hub
#print axioms hubFrontier_poly
#print axioms wireHubFrontier_exact
#print axioms wireHubFrontier_retains
#print axioms wireHubFrontier_of_hub
#print axioms wireHubFrontier_piece_budget
#print axioms wireHubFrontier_poly

end CanonicalResidual.SettledCutBarriers.CyclicWindow
