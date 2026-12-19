import ResidualNAEQuadraticSignedBalancePrivateSpectrumTallyAffine

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.TallyAffine

open Cslib.Logic.PL Cslib.Complexity
open Direction (TallyRow TallyRows TallyState)
open Gram (Vector Weight)
open TallyBank.Closure (rank)
open CanonicalResidual.PhaseJoin.AffineRows (Eqn)
set_option maxHeartbeats 1800000

theorem equation_names (v : Vector) (b : Bool) : (equation v b).vars⊆TallyProject.names v := by
  intro x xm
  change x∈(parityCore v).map Prod.fst at xm
  obtain ⟨l,lm,rfl⟩ := List.mem_map.mp xm
  obtain ⟨p,pm,rfl⟩ := List.mem_map.mp lm
  exact List.mem_map_of_mem (List.mem_filter.mp pm).1

theorem equation_width (v : Vector) (b : Bool) : (equation v b).vars.length≤v.length := by
  change ((parityCore v).map Prod.fst).length≤v.length
  simp only [parityCore,List.length_map]
  exact List.length_filter_le _ _

theorem classified_names (cap : Nat) (r : TallyRow) (e : Eqn) (hit : classify cap r=some e) :
    e.vars⊆TallyProject.names r.1 ∧ e.vars.length≤r.1.length := by
  by_cases first : matchParity cap r false=true
  · have eq := Option.some.inj (show some (equation r.1 false)=some e from by simpa [classify,first] using hit)
    rw [←eq]
    exact ⟨equation_names _ _,equation_width _ _⟩
  · by_cases second : matchParity cap r true=true
    · have eq := Option.some.inj (show some (equation r.1 true)=some e from by simpa [classify,first,second] using hit)
      rw [←eq]
      exact ⟨equation_names _ _,equation_width _ _⟩
    · simp [classify,first,second] at hit

theorem rank_partition (cap : Nat) (rs : TallyRows) :
    rank (kept cap rs)+rank (rs.filter fun r=> !(classify cap r).isNone)=rank rs := by
  have perm : (kept cap rs++rs.filter (fun r=> !(classify cap r).isNone)).Perm rs := List.filter_append_perm _ _
  have eq := (perm.map (fun r : TallyRow=>r.1.length+1)).sum_eq
  simpa [rank] using eq

theorem reduce_rank (cap : Nat) (s : TallyState) : rank (reduce cap s).2≤rank s.2 := by
  have h := rank_partition cap s.2
  change rank (kept cap s.2)≤rank s.2
  omega

theorem recognized_decreases (cap : Nat) (s : TallyState) (r : TallyRow) (rm : r∈s.2) (e : Eqn) (hit : classify cap r=some e) :
    rank (reduce cap s).2<rank s.2 := by
  have present : r∈s.2.filter (fun r=> !(classify cap r).isNone) := List.mem_filter.mpr ⟨rm,by simp [hit]⟩
  have positive : r.1.length+1≤rank (s.2.filter fun r=> !(classify cap r).isNone) :=
    List.single_le_sum (fun _ _=>Nat.zero_le _) _ (List.mem_map_of_mem present)
  have h := rank_partition cap s.2
  change rank (kept cap s.2)<rank s.2
  omega

def allNames (s : TallyState) : List Nat := XORSAT.labels s.1++TallyBank.Closure.labels s

theorem reduce_scope (cap : Nat) (s : TallyState) : allNames (reduce cap s)⊆allNames s := by
  intro x xm
  rcases List.mem_append.mp xm with linear|nonlinear
  · obtain ⟨e,em,xv⟩ := XORSAT.mem_labels.mp linear
    rcases List.mem_append.mp em with old|new
    · exact List.mem_append_left _ (XORSAT.mem_labels.mpr ⟨e,old,xv⟩)
    · obtain ⟨r,rm,hit⟩ := List.mem_filterMap.mp new
      exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨r,rm,(classified_names cap r e hit).1 xv⟩)
  · obtain ⟨r,rm,xv⟩ := List.mem_flatMap.mp nonlinear
    exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨r,(List.mem_filter.mp rm).1,xv⟩)

#print axioms classified_names
#print axioms recognized_decreases
#print axioms reduce_scope

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.TallyAffine
