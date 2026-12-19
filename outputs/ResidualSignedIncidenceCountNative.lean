import ResidualSignedIncidenceComponentCount
import ResidualSignedIncidenceSaturation

namespace CanonicalResidual.TwoTerminal.SignedIncidence.ComponentCount

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open PhaseJoin.Cofactor
open CanonicalResidual.TwoTerminal.SignedIncidence.Components (query catalogue discover discover_mem block_owners block_connected)

set_option maxRecDepth 7900
set_option maxHeartbeats 5500000

theorem block_both {f : CNF Nat} {b : Names} (seen : b ∈ catalogue (query f)) : BothOwners (localRows f b) b := by
  intro x used sign
  have scope : x ∈ inside f := (Blocks.mem_active.mp (Blocks.block_scope seen used)).2
  let hits := f.filter (fun r => r.contains (x,sign))
  have exactOne : hits.length = 1 := inside_eligible scope sign
  obtain ⟨r,shape⟩ := List.length_eq_one_iff.mp exactOne
  have occurs : r ∈ hits := shape.symm ▸ List.mem_singleton_self _
  obtain ⟨inF,h⟩ := List.mem_filter.mp occurs
  have hit : (x,sign) ∈ r := List.contains_iff_mem.mp h
  exact ⟨r,mem_local.mpr ⟨inF,(x,sign),hit,used⟩,hit⟩

def pieces (q : Trim.Query) : CNF Nat :=
  (discover q).flatMap fun b => project (localRows q.1 b) b

def compile (f : CNF Nat) : CNF Nat := Trim.header (query f) ++ pieces (query f)

theorem compile_eq (f : CNF Nat) : compile f = Components.compile f := by
  have each (b : Names) (used : b ∈ discover (query f)) :
      project (localRows f b) b = Component.project (localRows f b) b := by
    have seen := discover_mem.mp used
    exact project_eq (block_owners seen) (block_both seen) (block_connected seen)
  have all : pieces (query f) = Components.pieces (query f) := by
    simp only [pieces,Components.pieces,List.flatMap_def]
    exact congrArg List.flatten (List.map_congr_left each)
  simp [compile,Components.compile,all]

def stabilize (f : CNF Nat) : CNF Nat := compile^[f.numVars] f

theorem stabilize_eq (f : CNF Nat) : stabilize f = Components.stabilize f := by
  have same : compile = Components.compile := funext compile_eq
  rw [stabilize,Components.stabilize,Components.rounds,same]

theorem stabilize_exact (f : CNF Nat) (a : Nat → Bool) :
    (stabilize f).eval a = true ↔ ∃ b : Nat → Bool,(∀ x ∈ (stabilize f).distinctVars,b x = a x) ∧ f.eval b = true := by
  simpa only [stabilize_eq] using Components.stabilize_exact f a

theorem stabilize_sat (f : CNF Nat) : (stabilize f).Satisfiable ↔ f.Satisfiable := by
  rw [stabilize_eq]
  exact Components.stabilize_sat f

theorem compile_bits (f : CNF Nat) : (encCNF (compile f)).length ≤ (encCNF f).length := by
  rw [compile_eq]
  exact Components.compile_bits f

theorem stabilize_bits (f : CNF Nat) : (encCNF (stabilize f)).length ≤ (encCNF f).length := by
  have bound (fuel : Nat) (g : CNF Nat) : (encCNF (compile^[fuel] g)).length ≤ (encCNF g).length := by
    induction fuel generalizing g with
    | zero => exact le_rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply]
      exact (ih (compile g)).trans (compile_bits g)
  exact bound f.numVars f

private abbrev N := encNat
private abbrev K := encList N
private abbrev C := encCNF
private abbrev R := BatchBinary.encRow
private abbrev Q := encPair C K

theorem project_poly : ComputableInPolyTime (fun p : CNF Nat × Names => project p.1 p.2) Q C := by
  let clauses := (length_list R).comp ((AutarkyProfile.dedup_poly R).comp (fst C K))
  let names := (length_list N).comp ((AutarkyProfile.dedup_poly N).comp (snd C K))
  let spill : ComputableInPolyTime (fun p : CNF Nat × Names => [Component.exteriorClause p.1 p.2]) Q C :=
    cons' Component.exteriorClause_poly (const [])
  exact ((unary_le' clauses names).ite (const []) spill).of_enc_eq
    (fun p => by by_cases enough : p.1.dedup.length ≤ p.2.dedup.length <;>
      simp only [project,enough,ite_true,ite_false,Function.comp_apply,decide_true,decide_false,Bool.false_eq_true])

theorem pieces_poly : ComputableInPolyTime pieces Q C := by
  let q := fst Q K
  let b := snd Q K
  let rows := localRows_poly.comp (q.fst'.prod b)
  exact flatMapWithInput (f := fun (q : Trim.Query) b => project (localRows q.1 b) b)
    Components.discover_poly (project_poly.comp (rows.prod b))

theorem compile_poly : ComputableInPolyTime compile C C :=
  (listAppend' Trim.header_poly pieces_poly).comp (id'.prod inside_poly)

theorem stabilize_poly : ComputableInPolyTime stabilize C C := by
  have count : ComputableInPolyTime CNF.numVars C encUnary :=
    ((length_list N).comp (CNF.computableInPolyTime_distinctVars N)).of_enc_eq
      (fun f => congrArg encUnary (CNF.length_distinctVars f).symm)
  exact (iterate_spec count id' compile_poly
    (fun (f : CNF Nat) _ g => (C g).length ≤ (C f).length)
    (fun _ => le_rfl) (fun _ _ g _ h => (compile_bits g).trans h)
    (size := fun f => (C f).length) PolyBounded.self (fun _ _ _ _ h => h)).1

end CanonicalResidual.TwoTerminal.SignedIncidence.ComponentCount
