import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmDerivativeChain

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

open OneSidedObjective

set_option maxHeartbeats 3500000

abbrev PackedPair := Int × Int

def scoreLimits (rs : Ramps) (d : Nat × Int) (bs : Charges) : Nat × Nat :=
  (baseRadius bs,baseRadius (derivativeRows rs d bs))

def scoreRadix (limits : Nat × Nat) : Nat := 2*limits.2+1

def packScore (limits : Nat × Nat) (x : PackedPair) : Int :=
  (scoreRadix limits:Int)*x.1+x.2

def decodeScore (limits : Nat × Nat) (z : Int) : PackedPair :=
  let radix := scoreRadix limits
  let shifted := (z+(radix:Int)*(limits.1:Int)+(limits.2:Int)).natAbs
  (((shifted/radix : Nat):Int)-(limits.1:Int),((shifted%radix : Nat):Int)-(limits.2:Int))

theorem decode_pack_score (limits : Nat × Nat) (x : PackedPair)
    (h : x.1.natAbs ≤ limits.1) (t : x.2.natAbs ≤ limits.2) :
    decodeScore limits (packScore limits x)=x := by
  rcases limits with ⟨H,L⟩
  rcases x with ⟨v,s⟩
  change v.natAbs ≤ H at h
  change s.natAbs ≤ L at t
  have hv : |v| ≤ (H:Int) := by rw [← Int.natCast_natAbs]; exact_mod_cast h
  have hs : |s| ≤ (L:Int) := by rw [← Int.natCast_natAbs]; exact_mod_cast t
  rw [abs_le] at hv hs
  let a := (v+(H:Int)).natAbs
  let b := (s+(L:Int)).natAbs
  have aa : (a:Int)=v+(H:Int) := Int.ofNat_natAbs_of_nonneg (by omega)
  have bb : (b:Int)=s+(L:Int) := Int.ofNat_natAbs_of_nonneg (by omega)
  have lt : b < scoreRadix (H,L) := by unfold scoreRadix; omega
  have pos : 0 < scoreRadix (H,L) := by simp [scoreRadix]
  have shift : packScore (H,L) (v,s)+(scoreRadix (H,L):Int)*(H:Int)+(L:Int) =
      ((scoreRadix (H,L)*a+b : Nat):Int) := by
    unfold packScore
    push_cast
    rw [aa,bb]
    ring
  dsimp only [decodeScore]
  rw [shift,Int.natAbs_natCast,Nat.mul_add_div pos,Nat.div_eq_of_lt lt,Nat.add_zero,
    Nat.mul_add_mod,Nat.mod_eq_of_lt lt,aa,bb]
  simp

def packedRows (rs : Ramps) (d : Nat × Int) (bs : Charges) : Charges :=
  let limits := scoreLimits rs d bs
  bs.map fun e => (e.1,packScore limits (e.2,patchPairValue rs d.2 e.2))

theorem packed_rows_names (rs : Ramps) (d : Nat × Int) (bs : Charges) :
    (packedRows rs d bs).map Prod.fst=bs.map Prod.fst := by
  simp [packedRows,List.map_map,Function.comp_def]

theorem pack_field_rows (rs : Ramps) (d : Nat × Int) (bs : Charges) (s : Nat → Int) :
    fieldRows (packedRows rs d bs) s =
      packScore (scoreLimits rs d bs) (fieldRows bs s,derivativeField rs d bs s) := by
  let limits := scoreLimits rs d bs
  have sum (ys : Charges) :
      fieldRows (ys.map fun e => (e.1,packScore limits (e.2,patchPairValue rs d.2 e.2))) s =
        packScore limits (fieldRows ys s,derivativeField rs d ys s) := by
    induction ys with
    | nil => simp [fieldRows,derivativeField,derivativeRows,packScore]
    | cons e ys ih =>
      simp only [fieldRows,derivativeField,derivativeRows,List.map_cons,List.sum_cons,List.map_map,
        Function.comp_def,packScore] at ih ⊢
      linarith only [ih]
  exact sum bs

theorem decode_field_rows (rs : Ramps) (d : Nat × Int) (bs : Charges) (s : Nat → Int) (valid : Ternary s) :
    decodeScore (scoreLimits rs d bs) (fieldRows (packedRows rs d bs) s) =
      (fieldRows bs s,derivativeField rs d bs s) := by
  rw [pack_field_rows]
  exact decode_pack_score _ _ (field_radius bs s valid) (field_radius (derivativeRows rs d bs) s valid)

def packedScoreCheck (rs : Ramps) (d : Nat × Int) (bs : Charges) (z : Int) : Bool :=
  let x := decodeScore (scoreLimits rs d bs) z
  signedProfile rs (d.2+x.1) == signedProfile rs x.1+signedProfile rs d.2+x.2

def packedWeights (rs : Ramps) (d : Nat × Int) (bs : Charges) : List Int :=
  (packedRows rs d bs).map Prod.snd

theorem head_fit_packed {rs : Ramps} {d : Nat × Int} {bs : Charges} (unique : (bs.map Prod.fst).Nodup) :
    HeadFits rs d bs ↔ ∀ z ∈ fieldValues (packedWeights rs d bs), packedScoreCheck rs d bs z=true := by
  constructor
  · intro fit z hz
    have nd : ((packedRows rs d bs).map Prod.fst).Nodup := by rwa [packed_rows_names]
    obtain ⟨s,hs,read⟩ := values_realized (packedRows rs d bs) nd hz
    unfold packedScoreCheck
    rw [← read,decode_field_rows rs d bs s hs]
    exact beq_iff_eq.mpr (fit s hs)
  · intro check s hs
    have mem := actual_field_values (packedRows rs d bs) s hs
    have good := check _ mem
    unfold packedScoreCheck at good
    rw [decode_field_rows rs d bs s hs] at good
    exact beq_iff_eq.mp good

theorem packed_score_count {rs : Ramps} {d : Nat × Int} {bs : Charges} (unique : (bs.map Prod.fst).Nodup)
    (fit : HeadFits rs d bs) :
    (fieldValues (packedWeights rs d bs)).length ≤ (fieldValues (bs.map Prod.snd)).length := by
  let vs := fieldValues (packedWeights rs d bs)
  let hs := fieldValues (bs.map Prod.snd)
  let decode := fun z : Int => (decodeScore (scoreLimits rs d bs) z).1
  have nd : ((packedRows rs d bs).map Prod.fst).Nodup := by rwa [packed_rows_names]
  have into : ∀ z ∈ vs.toFinset, decode z ∈ hs.toFinset := by
    intro z hz
    obtain ⟨s,valid,read⟩ := values_realized (packedRows rs d bs) nd (List.mem_toFinset.mp hz)
    change (decodeScore (scoreLimits rs d bs) z).1 ∈ hs.toFinset
    rw [← read,decode_field_rows rs d bs s valid]
    exact List.mem_toFinset.mpr (actual_field_values bs s valid)
  have inj : Set.InjOn decode (vs.toFinset : Set Int) := by
    intro a ha b hb same
    obtain ⟨s,sv,readS⟩ := values_realized (packedRows rs d bs) nd (List.mem_toFinset.mp ha)
    obtain ⟨t,tv,readT⟩ := values_realized (packedRows rs d bs) nd (List.mem_toFinset.mp hb)
    change (decodeScore _ a).1=(decodeScore _ b).1 at same
    rw [← readS,← readT,decode_field_rows rs d bs s sv,decode_field_rows rs d bs t tv] at same
    have f := fit s sv
    have g := fit t tv
    change fieldRows bs s=fieldRows bs t at same
    rw [same] at f
    have deriv : derivativeField rs d bs s=derivativeField rs d bs t := by omega
    rw [← readS,← readT,pack_field_rows,pack_field_rows,same,deriv]
  have le := Finset.card_le_card_of_injOn decode into inj
  rwa [List.toFinset_card_of_nodup (values_nodup _),List.toFinset_card_of_nodup (values_nodup _)] at le

def packedHeadCheck (rs : Ramps) (cap : Nat) (d : Nat × Int) (bs : Charges) : Bool :=
  (cappedValues cap (packedWeights rs d bs)).elim false (fun xs => xs.all (packedScoreCheck rs d bs))

def packedChainCheck (rs : Ramps) (cap : Nat) : Charges → Bool
  | [] => true
  | d::bs => packedHeadCheck rs cap d bs && packedChainCheck rs cap bs

theorem packed_head_sound {rs : Ramps} {cap : Nat} {d : Nat × Int} {bs : Charges}
    (unique : (bs.map Prod.fst).Nodup) (passed : packedHeadCheck rs cap d bs=true) :
    HeadFits rs d bs := by
  rw [head_fit_packed unique]
  unfold packedHeadCheck at passed
  rw [capped_values_exact] at passed
  split at passed
  · simpa [List.all_eq_true] using passed
  · simp at passed

theorem packed_head_complete {rs : Ramps} {cap : Nat} {d : Nat × Int} {bs : Charges}
    (unique : (bs.map Prod.fst).Nodup) (bound : (fieldValues (bs.map Prod.snd)).length ≤ cap)
    (fit : HeadFits rs d bs) : packedHeadCheck rs cap d bs=true := by
  have limit := (packed_score_count unique fit).trans bound
  rw [packedHeadCheck,capped_values_exact,ite_eq_left limit]
  simpa [List.all_eq_true] using (head_fit_packed unique).mp fit

theorem packed_chain_sound {rs : Ramps} {cap : Nat} {bs : Charges}
    (unique : (bs.map Prod.fst).Nodup) (passed : packedChainCheck rs cap bs=true) :
    SampleFits rs bs := by
  apply (chain_fit_exact rs bs unique).mp
  induction bs with
  | nil => trivial
  | cons d bs ih =>
    have nd := (List.nodup_cons.mp unique).2
    simp only [packedChainCheck,Bool.and_eq_true] at passed
    exact ⟨packed_head_sound nd passed.1,ih nd passed.2⟩

theorem packed_chain_complete {rs : Ramps} {cap : Nat} {bs : Charges}
    (unique : (bs.map Prod.fst).Nodup) (bound : (fieldValues (bs.map Prod.snd)).length ≤ cap)
    (fit : SampleFits rs bs) : packedChainCheck rs cap bs=true := by
  have chain := (chain_fit_exact rs bs unique).mpr fit
  clear fit
  induction bs with
  | nil => rfl
  | cons d bs ih =>
    have nd := (List.nodup_cons.mp unique).2
    have tail : (fieldValues (bs.map Prod.snd)).length ≤ cap :=
      (extend_length d.2 (values_nodup _)).trans bound
    simp only [packedChainCheck,Bool.and_eq_true]
    exact ⟨packed_head_complete nd tail chain.1,ih nd tail chain.2⟩

theorem packed_bounded_general {rs : Ramps} {cap : Nat} {bs : Charges}
    (unique : (bs.map Prod.fst).Nodup) (bound : (fieldValues (bs.map Prod.snd)).length ≤ cap) :
    packedChainCheck rs cap bs=true ↔ SampleFits rs bs :=
  ⟨packed_chain_sound unique,packed_chain_complete unique bound⟩

#print axioms decode_pack_score
#print axioms head_fit_packed
#print axioms packed_score_count
#print axioms packed_bounded_general

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

