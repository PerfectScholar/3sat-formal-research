import ResidualWidePairCapacityColourHardness
import ResidualWidePairConditionalCapacity
import ResidualWidePairSupportReplay

namespace CanonicalResidual.WidePairSupport.ConditionalCapacity.Replay

open Cslib.Logic.PL
open CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.BinaryDomain.TwoClauseConsequences
  (candidates candidates_exact denial)
open CachedDenials (key keys)

private def firstConflict : Clause Nat := [(0,false),(3,false)]
private def secondConflict : Clause Nat := [(7,false),(10,false)]

private def eitherOrder (r c : Clause Nat) : Bool := r == c || r == c.reverse

def twoGuards : CNF Nat :=
  WidePairSupport.Replay.fourChoices.map fun r =>
    if eitherOrder r firstConflict then (12,true) :: r
    else if eitherOrder r secondConflict then (13,true) :: r else r

def clause : Clause Nat := [(12,true),(13,true)]

def repair : CNF Nat := twoGuards.filter fun r => !eitherOrder r.tail firstConflict

theorem denied_eq : twoGuards.restrictList (denial clause) = WidePairSupport.Replay.fourChoices := by decide +kernel

theorem prepared_eq : residual twoGuards (key clause) = WidePairSupport.Replay.fourChoices := by
  rw [residual,CachedDenials.restrict_key,denied_eq]
  have noUnits : sourceUnits WidePairSupport.Replay.fourChoices = [] := by decide +kernel
  simp [unitPrep,noUnits]

theorem offered : clause ∈ candidates twoGuards := by
  refine candidates_exact.mpr ⟨by decide,?_⟩
  intro l hl
  rcases List.mem_pair.mp hl with rfl | rfl
  · exact CNF.mem_vars.mpr ⟨[(12,true),(0,false),(3,false)],by decide +kernel,true,by simp⟩
  · exact CNF.mem_vars.mpr ⟨[(13,true),(7,false),(10,false)],by decide +kernel,true,by simp⟩

theorem repair_sat : (residual repair (key clause)).Satisfiable := by
  refine ⟨fun i => [0,3,7,11].contains i,?_⟩
  decide +kernel

theorem raw_guard_relation (y z : Bool) :
    (∃ a,twoGuards.eval a = true ∧ a 12 = y ∧ a 13 = z) ↔ (y || z) = true := by
  cases y <;> cases z
  · simp only [Bool.false_or,Bool.false_eq_true,iff_false]
    rintro ⟨a,model,hy,hz⟩
    have restricted : (twoGuards.restrictList (denial clause)).eval a = true := by
      rw [CNF.eval_restrictList]
      change twoGuards.eval (Function.update (Function.update a 13 false) 12 false) = true
      have upd13 : Function.update a 13 false = a := by rw [← hz,Function.update_eq_self]
      have upd12 : Function.update a 12 false = a := by rw [← hy,Function.update_eq_self]
      rw [upd13,upd12]
      exact model
    exact WidePairSupport.Replay.fourChoices_unsat ⟨a,denied_eq ▸ restricted⟩
  · refine ⟨fun _ => rfl,fun _ => ⟨fun i => [0,5,7,10,13].contains i,?_⟩⟩
    decide +kernel
  · refine ⟨fun _ => rfl,fun _ => ⟨fun i => [0,3,7,11,12].contains i,?_⟩⟩
    decide +kernel
  · refine ⟨fun _ => rfl,fun _ => ⟨fun i => [0,3,7,11,12,13].contains i,?_⟩⟩
    decide +kernel

open CanonicalResidual.PhaseJoin.GuardPathProjection.ChoiceColourFrame (raw rows)
open CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.BinaryDomain.TwoClauseConsequences (wideRows)
open WidePairSupport.Capacity.ColourImages
  (seed seed_alive closed_eq_seed misses_false rows_survive binary_parts MissingWedge exact_declines_iff)

set_option maxHeartbeats 1900000
set_option maxRecDepth 19000

private def clique : ColourApexFold.Graph :=
  (List.range 4,(List.range 4).flatMap fun i => ((List.range 4).filter fun j => i != j).map (i,·))

private theorem clique_raw : raw clique = WidePairSupport.Replay.fourChoices := by decide +kernel

private theorem clique_loopless : ColourApexFold.SquareParityPadding.Loopless clique := by
  have checked : clique.2.all (fun e => e.1 != e.2) = true := by decide +kernel
  exact fun e he => bne_iff_ne.mp (List.all_eq_true.mp checked e he)

private theorem clique_adjacent {i j : Nat} (hi : i ∈ clique.1) (hj : j ∈ clique.1) (different : i ≠ j) :
    ColourApexFold.adjacent clique i j = true := by
  apply ColourApexFold.adjacent_iff.mpr
  exact .inl (List.mem_flatMap.mpr ⟨i,hi,List.mem_map_of_mem (List.mem_filter.mpr ⟨hj,bne_iff_ne.mpr different⟩)⟩)

private theorem clique_noWedge : ¬ MissingWedge clique := by
  rintro ⟨i,hi,_,_,j,hj,apart,_,_,no⟩
  exact Bool.false_ne_true (no.symm.trans (clique_adjacent hi hj apart))

private theorem clique_path_open : rejects (raw clique) = false := by
  change ((prepare (raw clique)).1 ||
    misses (wideRows (raw clique)) (close (prepare (raw clique)).2.1 (seed clique))) = false
  simp [seed_alive,closed_eq_seed clique_loopless,(binary_parts clique).2,misses_false clique_loopless]

private theorem clique_capacity : Capacity.inspect (raw clique) = some false := by
  have received : Capacity.allocation (Capacity.compat (seed clique)) (rows clique) ≠ none :=
    fun no => clique_noWedge ((exact_declines_iff clique_loopless).mp no)
  have finished : Capacity.inspect (raw clique) ≠ none := by
    change (if (prepare (raw clique)).1 then some false else
      if misses (wideRows (raw clique)) (close (prepare (raw clique)).2.1 (seed clique)) then some false else
        Capacity.tryAlloc (wideRows (raw clique)) (close (prepare (raw clique)).2.1 (seed clique))) ≠ none
    rw [seed_alive,closed_eq_seed clique_loopless,(binary_parts clique).2,misses_false clique_loopless]
    simp only [Bool.false_eq_true,ite_false,Capacity.tryAlloc,rows_survive clique_loopless]
    cases reply : Capacity.allocation (Capacity.compat (seed clique)) (rows clique) with
    | none => exact (received reply).elim
    | some b => simp
  cases h : Capacity.inspect (raw clique) with
  | none => exact (finished h).elim
  | some b =>
    have sat : ¬ (raw clique).Satisfiable := clique_raw.symm ▸ WidePairSupport.Replay.fourChoices_unsat
    have no : b = false := Bool.eq_false_iff.mpr (fun yes => sat ((Capacity.inspect_exact h).mp yes))
    simp [no]

theorem twoGuard_clause_learned : clause ∈ learned twoGuards := by
  apply learned_exact.mpr
  refine ⟨offered,.inr ?_⟩
  rw [refutes,prepared_eq,← clique_raw,clique_capacity]
  rfl

theorem twoGuard_clause_old_missed : clause ∉ CachedDenials.learned twoGuards := by
  intro seen
  rw [CachedDenials.learned_eq] at seen
  have old := (List.mem_filter.mp seen).2
  rw [← CachedDenials.learns_key twoGuards clause] at old
  change rejects (residual twoGuards (CachedDenials.key clause)) = true at old
  rw [prepared_eq,← clique_raw,clique_path_open] at old
  exact Bool.false_ne_true old

end CanonicalResidual.WidePairSupport.ConditionalCapacity.Replay

