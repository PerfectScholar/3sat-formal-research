import ResidualNAEQuadraticCliqueResidualHardness

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.Residual

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Iteration (evalInteger Feasible)
open Recover Recover.FiveBoundary
open CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass.ColourObstruction.StarHorn.Probe.Joint.EdgeClosure.Saturation.NeighbourhoodBoundary.Join.NAEBarrier.GraphImage.Recovery
  (paired)

set_option maxHeartbeats 4200000

private theorem pair_flip (l r : Literal Nat) : pair (flipLiteral l) (flipLiteral r) = pair l r := by
  obtain ⟨x,a⟩ := l
  obtain ⟨y,b⟩ := r
  cases a <;> cases b <;> rfl

private theorem row_pairs_flip (r : Clause Nat) : rowPairs (r.map flipLiteral) = rowPairs r := by
  obtain _ | ⟨a,_ | ⟨b,_ | ⟨c,_ | ⟨d,rest⟩⟩⟩⟩ := r <;> simp [rowPairs,pair_flip]

theorem paired_occurrences (f : CNF Nat) : occurrences (paired f) = occurrences f ++ occurrences f := by
  simp [paired,occurrences,List.flatMap_append,List.flatMap_map,row_pairs_flip]

theorem uniform_of_even {es : List Coupling} (even : ∀ r ∈ es, ∃ k : Int, r.2 = 2*k) : UniformModFour es := by
  intro a b
  induction es with
  | nil => rfl
  | cons r rest ih =>
    obtain ⟨k,hk⟩ := even r List.mem_cons_self
    have smaller := ih (fun s h => even s (List.mem_cons_of_mem _ h))
    have spin (x y : Bool) (a b k : Int) (same : a % 4 = b % 4) :
        (intSpin x (2*k)+a) % 4 = (intSpin y (2*k)+b) % 4 := by
      cases x <;> cases y <;> simp only [intSpin,ite_true,ite_false,Bool.false_eq_true] <;> omega
    change (intSpin (a r.1.1 == a r.1.2) r.2 + evalInteger rest a) % 4 =
      (intSpin (b r.1.1 == b r.1.2) r.2 + evalInteger rest b) % 4
    rw [hk]
    exact spin _ _ _ _ _ smaller

theorem compiled_paired_uniform {f : CNF Nat} {e : Energy} (data : compile (paired f) = some e) :
    UniformModFour e.2 := by
  have edgeList : e.2 = coalesce (occurrences (paired f)) := by
    unfold compile at data
    split at data
    · exact congrArg Prod.snd (Option.some.inj data).symm
    · contradiction
  rw [edgeList,paired_occurrences]
  generalize ts : occurrences f = es
  apply uniform_of_even
  intro r found
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp (List.mem_filter.mp found).1
  refine ⟨weight es k,?_⟩
  simp only [weight,count,List.filter_append,List.length_append,Int.natCast_add]
  ring

theorem source_uniform (f : CNF Nat) : UniformModFour (source f).2.2 := by
  by_cases valid : EUThreeSAT.syntaxCheck f = true
  · obtain ⟨e,compiled⟩ := Fixed.paired_compile f ((EUThreeSAT.syntaxCheck_iff f).mp valid)
    simpa only [source,valid,ite_true,compiled,Option.getD_some,Option.map_some] using compiled_paired_uniform compiled
  · have empty : (source f).2.2 = [] := by simp [source,valid]; rfl
    rw [empty]
    exact fun _ _ => rfl

theorem source_tight_fixed (f : CNF Nat) :
    UniformModFour (reduce (source f)).2.2 ∧ Budget.mass (reduce (source f)).2 ≤ 4*(source f).1 := by
  have h := (Closure.close_properties (source f).1 (source f).2).from_uniform (source_uniform f)
  exact ⟨h.1,h.2.trans (source_budget f)⟩

theorem source_pending_tight {f : CNF Nat} (pending : run (source f) = none) :
    UniformModFour (prepare (source f)).2.2.2 ∧ Budget.mass (prepare (source f)).2.2 ≤ 4*(source f).1 := by
  cases h : initial (source f) with
  | none => simpa only [prepare,h] using source_tight_fixed f
  | some b => simp [run,prepare,h] at pending

def TightClosedFeasible : Set Query := {q | closed q ∧ Budget.mass q.2 ≤ 4*q.1 ∧ Feasible q.2}

theorem tight_closed_npComplete : NPComplete encQuery TightClosedFeasible := by
  constructor
  · refine mem_NP_of_guard (bool_and' closed_check_poly (mass_check_poly 4)) feasible_mem_NP (fun q => ?_)
    change (closed q ∧ Budget.mass q.2 ≤ 4*q.1 ∧ Feasible q.2) ↔
      (closedCheck q && decide (Budget.mass q.2 ≤ 4*q.1)) = true ∧ Feasible q.2
    simp only [Bool.and_eq_true_iff,closed_check_exact,decide_eq_true_eq,and_assoc]
  · apply NAEEUThreeSAT_npHard.trans
    refine ⟨reduce ∘ source,reduce_poly.comp source_poly,fun f => ?_⟩
    have stable := reduce_closed (source_budget f)
    change f ∈ NAEEUThreeSAT ↔
      closed (reduce (source f)) ∧ Budget.mass (reduce (source f)).2 ≤ 4*(reduce (source f)).1 ∧
        Feasible (reduce (source f)).2
    have small : Budget.mass (reduce (source f)).2 ≤ 4*(reduce (source f)).1 := (source_tight_fixed f).2
    rw [and_iff_right stable,and_iff_right small,reduce_exact,source_exact]

#print axioms paired_occurrences
#print axioms compiled_paired_uniform
#print axioms source_tight_fixed
#print axioms source_pending_tight
#print axioms tight_closed_npComplete

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.Residual
