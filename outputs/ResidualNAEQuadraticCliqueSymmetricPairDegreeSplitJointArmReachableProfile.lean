import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmReachableValues

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

set_option maxHeartbeats 3500000

abbrev ReachRequest := Ramps × List Int

def reachCap (rs : Ramps) : Nat := 4*(rs.length+1)

def squareDen (ws : List Int) : Int := (fieldLimit ws:Int)^2

def squareNum (rs : Ramps) (ws : List Int) : Int := -profile rs (fieldLimit ws)

def pointCheck (rs : Ramps) (ws : List Int) (x : Int) : Bool :=
  (squareDen ws*profile rs x.natAbs) == (-squareNum rs ws*(x.natAbs:Int)^2)

def reachableCheck (p : ReachRequest) : Bool :=
  if squareNum p.1 p.2=0 then true
  else (cappedValues (reachCap p.1) p.2).elim false (fun xs => xs.all (pointCheck p.1 p.2))

def ReachableSquare (rs : Ramps) (ws : List Int) : Prop :=
  ∀ x ∈ fieldValues ws, FitsSquare rs (squareDen ws) (squareNum rs ws) x.natAbs

theorem reachable_check_exact (p : ReachRequest) :
    reachableCheck p=true ↔ ReachableSquare p.1 p.2 := by
  rcases p with ⟨rs,ws⟩
  have nonneg : 0 ≤ squareNum rs ws := by unfold squareNum; have h := profile_nonpositive rs (fieldLimit ws); omega
  by_cases zero : squareNum rs ws=0
  · simp only [reachableCheck,zero,ite_true,true_iff,ReachableSquare,FitsSquare,neg_zero,zero_mul]
    intro x hx
    have lower := profile_antitone rs (values_bound ws hx)
    have upper := profile_nonpositive rs x.natAbs
    unfold squareNum at zero
    have eq : profile rs x.natAbs=0 := by omega
    simp [eq]
  · simp only [reachableCheck,zero,ite_false]
    have pos : 0 < squareNum rs ws := by omega
    rw [capped_values_exact]
    by_cases small : (fieldValues ws).length ≤ reachCap rs
    · simp [small,ReachableSquare,FitsSquare,pointCheck]
    · simp only [small,ite_false,Option.elim_none,Bool.false_eq_true,false_iff]
      intro fits
      have count : ((fieldValues ws).toFinset).card ≤ 4*(rs.length+1) :=
        signed_root_count pos (fun k hk => fits k (List.mem_toFinset.mp hk))
      rw [List.toFinset_card_of_nodup (values_nodup ws)] at count
      exact small count

theorem canonical_reachable_square (rs : Ramps) (ws : List Int) :
    (∃ den num : Int, den ≠ 0 ∧ ∀ x ∈ fieldValues ws, FitsSquare rs den num x.natAbs) ↔
      ReachableSquare rs ws := by
  constructor
  · rintro ⟨den,num,nz,fits⟩ x hx
    have endpoint := fits (fieldLimit ws:Int) (limit_in_values ws)
    norm_num at endpoint
    have point := fits x hx
    unfold FitsSquare at endpoint point ⊢
    simp only [squareDen,squareNum,neg_neg] at endpoint ⊢
    have same : den*((fieldLimit ws:Int)^2*profile rs x.natAbs) =
        den*(profile rs (fieldLimit ws)*(x.natAbs:Int)^2) := by
      linear_combination (fieldLimit ws:Int)^2*point-(x.natAbs:Int)^2*endpoint
    exact mul_left_cancel₀ nz same
  · intro fits
    by_cases zero : fieldLimit ws=0
    · refine ⟨1,0,by decide,?_⟩
      intro x hx
      have bound := values_bound ws hx
      have absZero : x.natAbs=0 := by omega
      simp [FitsSquare,absZero,profile_zero]
    · exact ⟨squareDen ws,squareNum rs ws,by unfold squareDen; exact pow_ne_zero _ (by exact_mod_cast zero),fits⟩

theorem reachable_controls :
    reachableCheck ([(1,4),(2,2)], [2,2]) = true ∧
    reachableCheck ([(1,4),(2,3)], [2,2]) = false ∧
    reachableCheck ([(1,4),(2,2)], [1,3]) = false ∧
    squareCheck ([(1,4),(2,2)],4) = false ∧
    reachableCheck ([(500000000000,4),(1000000000000,2)], [1000000000000,1000000000000]) = true := by decide

#print axioms reachable_check_exact
#print axioms canonical_reachable_square
#print axioms reachable_controls

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

