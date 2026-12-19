import ResidualNAEQuadraticCliqueSymmetricPairSupport

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair

open DensePairs.SoftLock.PairBand (endpoints)

structure Switchable (es : List Coupling) (ps : List Key) (s : Key → Int) : Prop where
  signs : ∀ p ∈ ps, s p = -1 ∨ s p = 1
  edges : ∀ pq ∈ pairs ps, bias es pq.1 pq.2 * s pq.1 * s pq.2 = -(bias es pq.1 pq.2).natAbs

private def signedRows (ps : List Key) (b : Nat → Bool) (s : Key → Int) : List (Nat × Bool) :=
  ps.flatMap (fun p => [(p.1,b p.1 && (s p == 1)),(p.2,b p.1 && (s p == -1))])

private def signedAssignment (ps : List Key) (b : Nat → Bool) (s : Key → Int) (x : Nat) : Bool :=
  ((signedRows ps b s).find? (fun r => r.1 == x)).map Prod.snd |>.getD false

private theorem signed_read {ps : List Key} (nd : (endpoints ps).Nodup) (b : Nat → Bool)
    (s : Key → Int) {x : Nat} {v : Bool} (seen : (x,v) ∈ signedRows ps b s) :
    signedAssignment ps b s x = v := by
  have keys : ((signedRows ps b s).map Prod.fst).Nodup := by
    simpa only [signedRows,List.map_flatMap,List.map_cons,List.map_nil,endpoints] using nd
  have found := Recover.find_key (key := Prod.fst) keys seen
  simp only [signedAssignment, found,Option.map_some,Option.getD_some]

private theorem signed_difference {ps : List Key} (nd : (endpoints ps).Nodup) (b : Nat → Bool)
    (s : Key → Int) {p : Key} (hp : p ∈ ps) (sign : s p = -1 ∨ s p = 1) :
    difference (signedAssignment ps b s) p = if b p.1 then s p else 0 := by
  have left : (p.1,b p.1 && (s p == 1)) ∈ signedRows ps b s :=
    List.mem_flatMap.mpr ⟨p,hp,by simp⟩
  have right : (p.2,b p.1 && (s p == -1)) ∈ signedRows ps b s :=
    List.mem_flatMap.mpr ⟨p,hp,by simp⟩
  unfold difference
  rw [signed_read nd b s left,signed_read nd b s right]
  cases h : b p.1 <;> rcases sign with sign | sign <;> norm_num [h,sign]

theorem support_energy_attained (es : List Coupling) {ps : List Key} (nd : (endpoints ps).Nodup)
    {s : Key → Int} (frame : Switchable es ps s) (b : Nat → Bool) :
    ∃ a : Nat → Bool, defectEnergy es ps a = supportEnergy es ps b := by
  let a := signedAssignment ps b s
  have d {p : Key} (hp : p ∈ ps) : difference a p = if b p.1 then s p else 0 :=
    signed_difference nd b s hp (frame.signs p hp)
  have unary : (ps.map (fun p => -2*lock es p*(difference a p)^2)) = ps.map (activePenalty es b) := by
    apply List.map_congr_left
    intro p hp
    rw [d hp]
    rcases frame.signs p hp with h | h <;> cases j : b p.1 <;>
      norm_num [h,j,activePenalty,penalty]
  have cross : ((pairs ps).map (fun pq => 2*bias es pq.1 pq.2*difference a pq.1*difference a pq.2)) =
      (pairs ps).map (activeBond es b) := by
    apply List.map_congr_left
    intro pq hp
    have left := (pair_members hp).1
    have right := (pair_members hp).2
    rw [d left,d right]
    by_cases both : b pq.1.1 && b pq.2.1
    · obtain ⟨h,j⟩ := Bool.and_eq_true_iff.mp both
      simp only [h,j,ite_true,activeBond,Bool.and_self,bond,Int.natCast_mul]
      calc
        2*bias es pq.1 pq.2*s pq.1*s pq.2 = 2*(bias es pq.1 pq.2*s pq.1*s pq.2) := by ring
        _ = -(2*(bias es pq.1 pq.2).natAbs : Int) := by rw [frame.edges pq hp]; ring
    · cases h : b pq.1.1 <;> cases j : b pq.2.1 <;> simp [activeBond,h,j] at both ⊢
  exact ⟨a,by simp only [defectEnergy,supportEnergy,unary,cross]⟩

theorem support_check_complete_of_switchable (es : List Coupling) {ps : List Key}
    (nd : (endpoints ps).Nodup) {s : Key → Int} (frame : Switchable es ps s) :
    supportCheck es ps = true ↔ ∀ a : Nat → Bool, 0 ≤ defectEnergy es ps a := by
  constructor
  · exact support_check_sound es nd
  · intro safe
    apply (support_check_iff es ps).mpr
    intro b
    obtain ⟨a,ha⟩ := support_energy_attained es nd frame b
    rw [← ha]
    exact safe a

#print axioms support_energy_attained
#print axioms support_check_complete_of_switchable

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair
