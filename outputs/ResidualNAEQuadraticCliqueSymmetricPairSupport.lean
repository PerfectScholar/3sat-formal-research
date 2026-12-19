import ResidualNAEQuadraticCliqueSymmetricPairModel
import ResidualProbeSharedSeedPairCoverSignedInteractionPrices

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair

open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover
open TwoPortPrices (atMask)
open DensePairs.SoftLock.PairBand (endpoints)

set_option maxHeartbeats 2300000

def penalty (es : List Coupling) (p : Key) : Int := -2*lock es p

def bond (es : List Coupling) (pq : Key × Key) : Nat := 2*(bias es pq.1 pq.2).natAbs

def unaryTerm (es : List Coupling) (p : Key) : SignedInteraction.Term :=
  ((p.1,p.1),((-penalty es p).toNat,0,0,(penalty es p).toNat))

def bondTerm (es : List Coupling) (pq : Key × Key) : SignedInteraction.Term :=
  let w := bond es pq
  ((pq.1.1,pq.2.1),(w,w,w,0))

def supportTerms (es : List Coupling) (ps : List Key) : List SignedInteraction.Term :=
  ps.map (unaryTerm es) ++ (pairs ps).map (bondTerm es)

def baseline (rows : List SignedInteraction.Term) : Nat :=
  (rows.map (fun r => r.2.empty)).sum

def supportCheck (es : List Coupling) (ps : List Key) : Bool :=
  let rows := supportTerms es ps
  decide (baseline rows ≤ SignedInteraction.preparedPrice rows)

def activePenalty (es : List Coupling) (b : Nat → Bool) (p : Key) : Int :=
  if b p.1 then penalty es p else 0

def activeBond (es : List Coupling) (b : Nat → Bool) (pq : Key × Key) : Int :=
  if b pq.1.1 && b pq.2.1 then -(bond es pq : Int) else 0

def supportEnergy (es : List Coupling) (ps : List Key) (b : Nat → Bool) : Int :=
  (ps.map (activePenalty es b)).sum + ((pairs ps).map (activeBond es b)).sum

theorem rows_submodular (es : List Coupling) (ps : List Key) :
    ∀ r ∈ supportTerms es ps, r.1.1 = r.1.2 ∨ SignedInteraction.Submodular r.2 := by
  intro r hr
  rcases List.mem_append.mp hr with h | h
  · obtain ⟨p,_,rfl⟩ := List.mem_map.mp h
    exact .inl rfl
  · obtain ⟨pq,_,rfl⟩ := List.mem_map.mp h
    apply Or.inr
    change bond es pq + 0 ≤ bond es pq + bond es pq
    omega

private theorem unary_term_score (es : List Coupling) (b : Nat → Bool) (p : Key) :
    (atMask (unaryTerm es p).2 (b p.1) (b p.1) : Int) =
      ((unaryTerm es p).2.empty : Int) + activePenalty es b p := by
  cases h : b p.1
  · simp [atMask,activePenalty,h]
  · simp only [h,atMask,ite_true,unaryTerm,activePenalty,TwoPortPrices.Prices.empty,
      TwoPortPrices.Prices.both]
    omega

private theorem bond_term_score (es : List Coupling) (b : Nat → Bool) (pq : Key × Key) :
    (atMask (bondTerm es pq).2 (b pq.1.1) (b pq.2.1) : Int) =
      ((bondTerm es pq).2.empty : Int) + activeBond es b pq := by
  cases h : b pq.1.1 <;> cases j : b pq.2.1 <;> simp [atMask,bondTerm,activeBond,h,j]

theorem support_score (es : List Coupling) (ps : List Key) (b : Nat → Bool) :
    (SignedInteraction.score (supportTerms es ps) b : Int) =
      baseline (supportTerms es ps) + supportEnergy es ps b := by
  simp only [SignedInteraction.score,supportTerms,baseline,supportEnergy,List.map_append,
    List.sum_append,Nat.cast_add,Nat.cast_list_sum,List.map_map,Function.comp_def]
  change (ps.map (fun p => (atMask (unaryTerm es p).2 (b p.1) (b p.1) : Int))).sum +
    ((pairs ps).map (fun pq => (atMask (bondTerm es pq).2 (b pq.1.1) (b pq.2.1) : Int))).sum = _
  simp only [unary_term_score,bond_term_score,List.sum_map_add]
  ring

theorem support_check_iff (es : List Coupling) (ps : List Key) :
    supportCheck es ps = true ↔ ∀ b, 0 ≤ supportEnergy es ps b := by
  let rows := supportTerms es ps
  have least := SignedInteraction.prepared_price_exact rows (rows_submodular es ps)
  change decide (baseline rows ≤ SignedInteraction.preparedPrice rows) = true ↔ _
  rw [decide_eq_true_eq]
  constructor
  · intro ok b
    have low : (baseline rows : Int) ≤ (SignedInteraction.score rows b : Int) := by
      exact_mod_cast ok.trans (least.2 b)
    dsimp only [rows] at low
    rw [support_score es ps b] at low
    omega
  · intro safe
    obtain ⟨b,eq⟩ := least.1
    have low := safe b
    have value := support_score es ps b
    change (SignedInteraction.score rows b : Int) = (baseline rows : Int) + supportEnergy es ps b at value
    rw [eq] at value
    exact_mod_cast (show (baseline rows : Int) ≤ (SignedInteraction.preparedPrice rows : Int) by omega)

theorem difference_values (a : Nat → Bool) (p : Key) :
    difference a p = -1 ∨ difference a p = 0 ∨ difference a p = 1 := by
  cases h : a p.1 <;> cases j : a p.2 <;> norm_num [difference,h,j]

theorem signed_bond_bound (w x y : Int) (hx : x = -1 ∨ x = 0 ∨ x = 1)
    (hy : y = -1 ∨ y = 0 ∨ y = 1) :
    (if x != 0 && y != 0 then -((2*w.natAbs : Nat) : Int) else 0) ≤ 2*w*x*y := by
  have upper : w ≤ |w| := le_abs_self w
  have lower : -|w| ≤ w := neg_abs_le w
  rcases hx with hx | hx | hx <;> rcases hy with hy | hy | hy <;>
    rw [hx,hy] <;> norm_num <;> omega

theorem sum_pointwise (xs : List α) {f g : α → Int} (h : ∀ v ∈ xs, f v ≤ g v) :
    (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons v vs ih =>
    exact add_le_add (h v List.mem_cons_self) (ih (fun x hx => h x (List.mem_cons_of_mem v hx)))

def supportOf (ps : List Key) (a : Nat → Bool) (x : Nat) : Bool :=
  ps.any (fun p => p.1 == x && difference a p != 0)

theorem support_of_mem {ps : List Key} (nd : (endpoints ps).Nodup) (a : Nat → Bool)
    {p : Key} (hp : p ∈ ps) : supportOf ps a p.1 = (difference a p != 0) := by
  cases bit : (difference a p != 0)
  · apply Bool.eq_false_iff.mpr
    intro yes
    obtain ⟨q,hq,found⟩ := List.any_eq_true.mp yes
    obtain ⟨same,mark⟩ := Bool.and_eq_true_iff.mp found
    have eq := List.inj_on_of_nodup_map (firsts_nodup nd) hq hp (beq_iff_eq.mp same)
    cases eq
    rw [bit] at mark
    cases mark
  · exact List.any_eq_true.mpr ⟨p,hp,by simp [bit]⟩

theorem support_lower_bound (es : List Coupling) {ps : List Key} (nd : (endpoints ps).Nodup)
    (a : Nat → Bool) : supportEnergy es ps (supportOf ps a) ≤ defectEnergy es ps a := by
  let on := supportOf ps a
  have hit {p : Key} (hp : p ∈ ps) : on p.1 = (difference a p != 0) := support_of_mem nd a hp
  have unary : ps.map (activePenalty es on) =
      ps.map (fun p => -2*lock es p*(difference a p)^2) := by
    apply List.map_congr_left
    intro p hp
    unfold activePenalty penalty
    rw [hit hp]
    rcases difference_values a p with h | h | h <;> norm_num [h]
  have cross : ((pairs ps).map (activeBond es on)).sum ≤
      ((pairs ps).map (fun pq => 2*bias es pq.1 pq.2*difference a pq.1*difference a pq.2)).sum := by
    apply sum_pointwise
    intro pq hp
    obtain ⟨left,right⟩ := pair_members hp
    unfold activeBond
    rw [hit left,hit right]
    exact signed_bond_bound _ _ _ (difference_values a pq.1) (difference_values a pq.2)
  change supportEnergy es ps on ≤ _
  unfold supportEnergy defectEnergy
  rw [unary]
  exact add_le_add_right cross _

theorem support_check_sound (es : List Coupling) {ps : List Key} (nd : (endpoints ps).Nodup)
    (safe : supportCheck es ps = true) (a : Nat → Bool) : 0 ≤ defectEnergy es ps a :=
  ((support_check_iff es ps).mp safe _).trans (support_lower_bound es nd a)

#print axioms support_check_iff
#print axioms support_lower_bound
#print axioms support_check_sound

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair
