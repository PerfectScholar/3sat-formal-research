import ResidualScopeAffineSamplesNative
import ResidualScopePairLiftExamples
import ResidualAffineParity

namespace CanonicalResidual.ScopeAffineSamples

open Cslib.Logic.PL Cslib.Complexity
open SameScopeTrim (Table value)
open ScopeConsistency (Tables parityRows)

private def freeBit (v : Nat) : Table := ([v],[[false],[true]])

theorem samples_do_not_replace_relation :
    [true,true] ∈ (ScopePairLift.fuse (freeBit 0) (freeBit 1)).2 ∧
      [true,true] ∉ (sample (freeBit 0) (freeBit 1)).2 := by decide +kernel

def cube (charge : Bool) : CNF Nat :=
  ScopeInterface.graph 0 12 1 (· && ·) ++
  ScopeInterface.graph 0 12 2 (fun x selector => (x && !selector) ^^ charge) ++
  parityRows 0 3 4 false ++ parityRows 1 5 6 false ++ parityRows 3 5 7 false ++
  parityRows 2 8 9 false ++ parityRows 4 8 10 false ++ parityRows 6 9 11 false ++
  parityRows 7 10 11 false

private def cubeTable (b : Bool) (i : Nat) : Table := ((ScopeConsistency.tables (cube b))[i]?).getD ([],[])

private def ordinarySources : List (Nat × AffineEquation Nat) :=
  [(2,⟨[0,3,4],false⟩),(3,⟨[1,5,6],false⟩),(4,⟨[3,5,7],false⟩),
    (5,⟨[2,8,9],false⟩),(6,⟨[4,8,10],false⟩),(7,⟨[6,9,11],false⟩),(8,⟨[7,10,11],false⟩)]

private def cubeSources (b : Bool) : List (Table × AffineEquation Nat) :=
  (ScopePairLift.fuse (cubeTable b 0) (cubeTable b 1),⟨[0,1,2],b⟩) ::
    ordinarySources.map (fun p => (cubeTable b p.1,p.2))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 4000000 in
private theorem cubeSources_available (b : Bool) :
    ∀ p ∈ cubeSources b, p.1 ∈ ScopePairLift.lift (ScopeConsistency.tables (cube b)) := by
  cases b <;> decide +kernel

set_option maxRecDepth 16000 in
private theorem cubeSources_valid (b : Bool) :
    ∀ p ∈ cubeSources b, p.2.vars ⊆ p.1.1 ∧ ∀ w ∈ p.1.2, p.2.Holds (value p.1.1 w) := by
  cases b <;> decide +kernel

private def cubeLaws (b : Bool) : XORSAT.System := (cubeSources b).map Prod.snd

private theorem cubeLaws_hold (a : Nat → Bool) (b : Bool)
    (all : ∀ t ∈ ScopePairLift.lift (ScopeConsistency.tables (cube b)), AffineReads t a) : (cubeLaws b).Holds a := by
  intro e used
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp used
  have facts := cubeSources_valid b p hp
  exact equation_transfer (all _ (cubeSources_available b p hp)) _ facts.1 facts.2

private theorem cubeLaws_odd : ¬ XORSAT.Satisfiable (cubeLaws true) := by
  apply AffineCertificate.odd_balanced_unsat
  · apply AffineCertificate.balanced_of_pairs (es := List.range 12)
    decide +kernel
  · decide +kernel

theorem cube_refuted : run (cube true) = some false := by
  let ts := ScopeConsistency.tables (cube true)
  have dead : XORSAT.solve (board (pairSamples ts)) = false := by
    apply Bool.eq_false_iff.mpr
    intro yes
    obtain ⟨b,holds⟩ := (XORSAT.solve_eq_true_iff _).mp yes
    have view := (board_joint_hull ts (b ∘ visible)).mp ⟨b,holds,fun _ => rfl⟩
    exact cubeLaws_odd ⟨_,cubeLaws_hold _ true view⟩
  have reject : refutes (ScopeConsistency.tables (cube true)) = true := by
    simp [refutes,show XORSAT.solve (board (pairSamples (ScopeConsistency.tables (cube true)))) = false from dead]
  have width : NAE.SharedSelectors.widthCheck (cube true) = true := by decide +kernel
  simp only [run,attempt,width,reject,Bool.and_self,ite_true,Option.orElse_some]

theorem cube_even_satisfiable : (cube false).Satisfiable := ⟨fun _ => false,by decide +kernel⟩

theorem cube_even_not_refuted : attempt (cube false) = none := by
  cases ans : attempt (cube false) with
  | none => rfl
  | some b =>
    have yes := (attempt_exact ans).mpr cube_even_satisfiable
    subst b
    simp [attempt] at ans

private def ZeroCertificate (t : Table) : Prop :=
  (∃ w ∈ t.2, ∀ v ∈ t.1, value t.1 w v = false) ∨
  (∃ w ∈ t.2, ∃ z ∈ t.2, ∃ k ∈ t.2,
    ∀ v ∈ t.1, xorTriple (value t.1 w) (value t.1 z) (value t.1 k) v = false)

private instance (t : Table) : Decidable (ZeroCertificate t) := by
  unfold ZeroCertificate
  infer_instance

private theorem zero_affine {t : Table} (cert : ZeroCertificate t) : AffineReads t (fun _ => false) := by
  rcases cert with ⟨w,used,zero⟩ | ⟨w,hw,z,hz,k,hk,zero⟩
  · exact (affineReads_congr zero).mp (row_affine used)
  · exact (affineReads_congr (t := t) zero).mp (affineReads_triple t _ _ _
      (row_affine hw) (row_affine hz) (row_affine hk))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 5000000 in
theorem cube_single_scopes_consistent : XORSAT.Satisfiable (board (ScopeConsistency.tables (cube true))) := by
  have certificates : ∀ t ∈ ScopeConsistency.tables (cube true), ZeroCertificate t := by decide +kernel
  obtain ⟨b,h,_⟩ := (board_exact (ScopeConsistency.tables (cube true)) (fun _ => false)).mpr
    (fun t ht => zero_affine (certificates t ht))
  exact ⟨b,h⟩

set_option maxRecDepth 26000 in
set_option maxHeartbeats 10000000 in
theorem fano_affine_branch_declines : attempt NAE.fano = none := by
  let ts := ScopeConsistency.tables NAE.fano
  have cert : ∀ t ∈ ScopePairLift.lift ts, ZeroCertificate t := by decide +kernel
  obtain ⟨b,holds,_⟩ := (board_joint_hull ts (fun _ => false)).mpr
    (fun t ht => zero_affine (cert t ht))
  have yes : XORSAT.solve (board (pairSamples (ScopeConsistency.tables NAE.fano))) = true :=
    (XORSAT.solve_eq_true_iff _).mpr ⟨b,holds⟩
  simp only [attempt,refutes,yes,Bool.not_true,Bool.and_false,Bool.false_eq_true,ite_false]

theorem fano_fallback_refutes : run NAE.fano = some false := by
  simp only [run,fano_affine_branch_declines,Option.orElse_none,ScopePairLift.fano_refuted]

theorem fixed_subtables_prevent_refutation {ts stable : Tables}
    (below : ScopeConsistency.Below stable (ScopePairLift.lift ts)) (fixed : ScopeConsistency.step stable = stable)
    (alive : ScopeConsistency.emptyTable stable = false) : ScopePairLift.reject ts = false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  have covered := (ScopeConsistency.close_greatest fixed).mpr below
  obtain ⟨t,ht,tr⟩ := List.any_eq_true.mp yes
  obtain ⟨u,hu,_,subset⟩ := ScopeConsistency.aligned_left covered ht
  have empty : t.2 = [] := List.isEmpty_iff.mp tr
  have dead : u.2 = [] := List.eq_nil_iff_forall_not_mem.mpr fun w hw => by
    have wIn := subset hw
    simp [empty] at wIn
  have misses : ScopeConsistency.emptyTable stable = true := List.any_eq_true.mpr ⟨u,hu,by simp [dead]⟩
  exact Bool.false_ne_true (alive.symm.trans misses)

private def cubeFirstPass : Tables := ScopePairLift.pass (ScopePairLift.lift (ScopeConsistency.tables (cube true)))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 14000000 in
theorem cube_lifted_tables_stall : ScopePairLift.reject (ScopeConsistency.tables (cube true)) = false := by
  have fixed : ScopePairLift.pass cubeFirstPass = cubeFirstPass := by decide +kernel
  have live : ScopeConsistency.emptyTable cubeFirstPass = false := by decide +kernel
  have descended : ScopeConsistency.Below cubeFirstPass (ScopePairLift.lift (ScopeConsistency.tables (cube true))) := by
    rw [cubeFirstPass,ScopePairLift.pass_eq]
    exact ScopeConsistency.step_below _
  exact fixed_subtables_prevent_refutation descended ((ScopePairLift.pass_eq _).symm.trans fixed) live

end CanonicalResidual.ScopeAffineSamples
