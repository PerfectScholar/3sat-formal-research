import ResidualNAEQuadraticSignedBalancePrivateSpectrumCombined

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.Combined

open Cslib.Logic.PL Cslib.Complexity
open Direction (TallyRow TallyRows TallyState)
open TallyBank (ValidState)
open TallyBank.Closure (rank)
open TallyAffine (allNames)
open CanonicalResidual.PhaseJoin.AffineRows (Eqn Equations)
set_option maxHeartbeats 1800000

def affineRank (es : Equations) : Nat := (es.map fun e=>e.vars.length+1).sum
def totalRank (s : TallyState) : Nat := affineRank s.1+rank s.2

theorem affine_rank_append (a b : Equations) : affineRank (a++b)=affineRank a+affineRank b := by
  simp [affineRank,List.sum_append]

theorem known_rank (cap : Nat) (rs : TallyRows) :
    affineRank (TallyAffine.known cap rs)≤rank (rs.filter fun r=> !(TallyAffine.classify cap r).isNone) := by
  induction rs with
  | nil => simp [TallyAffine.known,rank,affineRank]
  | cons r rs ih =>
    cases h : TallyAffine.classify cap r with
    | none => simpa [TallyAffine.known,List.filterMap_cons,h] using ih
    | some e =>
      have width := (TallyAffine.classified_names cap r e h).2
      simp only [TallyAffine.known,List.filterMap_cons,h,List.filter_cons,Option.isNone_some,
        Bool.not_false,ite_true,affineRank,rank,List.map_cons,List.sum_cons] at ih ⊢
      omega

theorem affine_total (cap : Nat) (s : TallyState) : totalRank (TallyAffine.reduce cap s)≤totalRank s := by
  have h := known_rank cap s.2
  have p := TallyAffine.rank_partition cap s.2
  change affineRank (s.1++TallyAffine.known cap s.2)+rank (TallyAffine.kept cap s.2)≤_
  rw [affine_rank_append]
  unfold totalRank
  omega

theorem step_total (cap : Nat) (s : TallyState) : totalRank (step cap s)≤totalRank s := by
  have small := step_rank cap s
  rcases step_cases cap s with h|h|h|h
  · rw [h]; exact affine_total cap s
  · have linear : (step cap s).1=s.1 := by rw [h]; exact TallyBank.Closure.tick_affine cap s
    unfold totalRank; rw [linear]; omega
  · have linear := (Bundle.Pair.choose_scope cap s _ h).2.1
    unfold totalRank; rw [linear]; omega
  · rw [h]

theorem step_scope (cap : Nat) (s : TallyState) : allNames (step cap s)⊆allNames s := by
  rcases step_cases cap s with h|h|h|h
  · rw [h]; exact TallyAffine.reduce_scope cap s
  · rw [h]
    intro x xm
    rcases List.mem_append.mp xm with lin|nonlin
    · rw [TallyBank.Closure.tick_affine cap s] at lin
      exact List.mem_append_left _ lin
    · exact List.mem_append_right _ (TallyBank.Closure.tick_scope cap s nonlin)
  · have both := Bundle.Pair.choose_scope cap s _ h
    intro x xm
    rcases List.mem_append.mp xm with lin|nonlin
    · rw [both.2.1] at lin
      exact List.mem_append_left _ lin
    · exact List.mem_append_right _ (both.1 nonlin)
  · rw [h]

def DomainBound (cap : Nat) (r : TallyRow) : Prop := r.2.length≤2*cap+1 ∧ ∀ z∈r.2,|z|≤(cap:Int)

theorem local_domain (cap : Nat) (s : TallyState) (valid : ValidState cap s) (r : TallyRow)
    (rm : r∈(TallyBank.Closure.tick cap s).2) : r∈s.2 ∨ DomainBound cap r := by
  simp only [TallyBank.Closure.tick] at rm
  split at rm
  · have bound := TallyBank.Closure.step_domain_bound cap s valid r rm
    have length := bound.1
    exact Or.inr ⟨by omega,bound.2⟩
  · exact Or.inl rm

theorem step_domain (cap : Nat) (s : TallyState) (valid : ValidState cap s) (r : TallyRow)
    (rm : r∈(step cap s).2) : r∈s.2 ∨ DomainBound cap r := by
  rcases step_cases cap s with h|h|h|h
  · rw [h] at rm
    exact Or.inl (List.mem_filter.mp rm).1
  · rw [h] at rm
    exact local_domain cap s valid r rm
  · exact (Bundle.Pair.choose_scope cap s _ h).2.2 r rm
  · rw [h] at rm
    exact Or.inl rm

theorem iterate_invariants (cap n : Nat) (s : TallyState) (valid : ValidState cap s) :
    let out := (step cap)^[n] s
    allNames out⊆allNames s ∧ totalRank out≤totalRank s ∧ rank out.2≤rank s.2 ∧
      (∀ r∈out.2,r∈s.2 ∨ DomainBound cap r) := by
  induction n with
  | zero => exact ⟨fun _ h=>h,le_rfl,le_rfl,fun _ rm=>Or.inl rm⟩
  | succ n ih =>
    simp only [Function.iterate_succ_apply']
    let p := (step cap)^[n] s
    obtain ⟨scope,total,size,domain⟩ := ih
    refine ⟨fun _ h=>scope (step_scope cap p h),(step_total cap p).trans total,(step_rank cap p).trans size,?_⟩
    intro r rm
    rcases step_domain cap p (iterate_valid cap n s valid) r rm with old|new
    · exact domain r old
    · exact Or.inr new

theorem affine_count (es : Equations) : es.length≤affineRank es := by
  induction es with
  | nil => simp [affineRank]
  | cons e es ih => simpa [affineRank] using (show es.length+1≤e.vars.length+1+affineRank es by omega)

theorem affine_width (es : Equations) (e : Eqn) (em : e∈es) : e.vars.length≤affineRank es := by
  have h : e.vars.length+1≤affineRank es := List.single_le_sum (fun _ _=>Nat.zero_le _) _ (List.mem_map_of_mem em)
  omega

#print axioms step_total
#print axioms step_scope
#print axioms iterate_invariants

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.Combined
