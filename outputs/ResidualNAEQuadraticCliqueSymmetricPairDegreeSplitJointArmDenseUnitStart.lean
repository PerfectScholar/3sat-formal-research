import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmDenseZeroKey

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

set_option maxHeartbeats 3500000

def unitFiberStartRadius (keys : List Int) (radius : Nat) : UnitFiberTable :=
  unitFiberTable keys fun q=>if q=0 then [(-(radius:Int),(radius:Int)+1)] else []

def unitFiberRunRadius (keys : List Int) (radius : Nat) : List JointPoint→UnitFiberTable
  | [] => unitFiberStartRadius keys radius
  | v::vs => unitFiberUpdate keys v (unitFiberRunRadius keys radius vs)

theorem unit_fiber_radius_exact (keys : List Int) (radius : Nat) (vs : List JointPoint)
    (cover : ∀ q∈fieldValues (vs.map Prod.fst),q∈keys) (q x : Int) :
    unitIntervalUnion (unitFiberLookup (unitFiberRunRadius keys radius vs) q) x↔
      ∃ y,pointScore vs q y ∧ (x-y).natAbs≤radius := by
  induction vs generalizing q x with
  | nil =>
    rw [unitFiberRunRadius,unitFiberStartRadius,unit_fiber_lookup_table]
    by_cases zero : q=0
    · subst q
      have mem := cover 0 (by simp [fieldValues])
      simp [mem,unitIntervalUnion,unitIntervalContains,pointScore,jointPoints,Prod.mk.injEq]
      omega
    · by_cases mem : q∈keys <;> simp [mem,zero,unitIntervalUnion,pointScore,jointPoints,Prod.mk.injEq]
  | cons v vs ih =>
    have sub : ∀ q∈fieldValues (vs.map Prod.fst),q∈keys := by
      intro q h
      exact cover q ((extend_values_mem v.1 _ q).mpr ⟨q,h,Or.inl rfl⟩)
    rw [unitFiberRunRadius,unitFiberUpdate,unit_fiber_lookup_table]
    by_cases mem : q∈keys
    · rw [ite_eq_left mem,unit_interval_normalize,unit_interval_append,unit_interval_append,
        unit_interval_shift,unit_interval_shift,ih sub,ih sub,ih sub]
      constructor
      · rintro ((⟨y,hy,h⟩ | ⟨y,hy,h⟩) | ⟨y,hy,h⟩)
        · exact ⟨y,(point_score_cons v vs _ _).mpr (Or.inl hy),h⟩
        · refine ⟨y+v.2,(point_score_cons v vs _ _).mpr (Or.inr (Or.inl (by simpa using hy))),?_⟩
          rwa [show x-(y+v.2)=x-v.2-y by ring]
        · refine ⟨y-v.2,(point_score_cons v vs _ _).mpr (Or.inr (Or.inr (by simpa using hy))),?_⟩
          rwa [show x-(y-v.2)=x-(-v.2)-y by ring]
      · rintro ⟨y,hy,h⟩
        rcases (point_score_cons v vs _ _).mp hy with a | b | c
        · exact Or.inl (Or.inl ⟨y,a,h⟩)
        · refine Or.inl (Or.inr ⟨y-v.2,b,?_⟩)
          rwa [show x-v.2-(y-v.2)=x-y by ring]
        · refine Or.inr ⟨y+v.2,c,?_⟩
          rwa [show x-(-v.2)-(y+v.2)=x-y by ring]
    · rw [ite_eq_right mem]
      exact ⟨fun h=>False.elim (by simp [unitIntervalUnion] at h),fun ⟨_,h,_⟩=>
        False.elim (mem (cover q (point_score_key _ h)))⟩

theorem dense_unit_radius_exact {vs rest : List JointPoint} {radius : Nat}
    (summary : denseZeroKeySummary vs=some (radius,rest)) (keys : List Int)
    (cover : ∀ q∈fieldValues (vs.map Prod.fst),q∈keys) (q x : Int) :
    unitIntervalUnion (unitFiberLookup (unitFiberRunRadius keys radius rest) q) x↔pointScore vs q x := by
  have sub : ∀ q∈fieldValues (rest.map Prod.fst),q∈keys := by
    intro k mem
    obtain ⟨y,actual⟩ := point_score_first_surjective rest mem
    have h := (dense_zero_key_summary_exact summary k y).mpr ⟨y,actual,by simp⟩
    exact cover k (point_score_key vs h)
  exact (unit_fiber_radius_exact keys radius rest sub q x).trans (dense_zero_key_summary_exact summary q x).symm

def boundedUnitFiberRunRadius (p : (UnitFiberBudget×Nat)×List JointPoint) : UnitFiberState :=
  p.2.foldr (fun v st=>boundedUnitFiberStep p.1.1 st v) (some (unitFiberStartRadius p.1.1.1.2 p.1.2))

theorem bounded_unit_radius_sound {ctx : UnitFiberBudget} {radius : Nat} {vs : List JointPoint} {table : UnitFiberTable}
    (hit : boundedUnitFiberRunRadius ((ctx,radius),vs)=some table) :
    table=unitFiberRunRadius ctx.1.2 radius vs := by
  induction vs generalizing table with
  | nil => exact (Option.some.inj hit).symm
  | cons v vs ih =>
    change boundedUnitFiberStep ctx (boundedUnitFiberRunRadius ((ctx,radius),vs)) v=some table at hit
    cases prev : boundedUnitFiberRunRadius ((ctx,radius),vs) with
    | none => simp [boundedUnitFiberStep,prev] at hit
    | some old =>
      have e := ih prev
      by_cases guard : (unitFiberUpdate ctx.1.2 v old).all (unitFiberGuard ctx.1.1 ctx.2)=true
      · have eq : unitFiberUpdate ctx.1.2 v old=table := by simpa [boundedUnitFiberStep,prev,guard] using hit
        rw [← eq,e]
        rfl
      · simp [boundedUnitFiberStep,prev,guard] at hit

theorem bounded_dense_unit_exact {vs rest : List JointPoint} {radius : Nat} {ctx : UnitFiberBudget}
    {table : UnitFiberTable}
    (summary : denseZeroKeySummary vs=some (radius,rest))
    (hit : boundedUnitFiberRunRadius ((ctx,radius),rest)=some table)
    (cover : ∀ q∈fieldValues (vs.map Prod.fst),q∈ctx.1.2) (q x : Int) :
    unitIntervalUnion (unitFiberLookup table q) x↔pointScore vs q x := by
  rw [bounded_unit_radius_sound hit]
  exact dense_unit_radius_exact summary ctx.1.2 cover q x

theorem dense_unit_radius_controls :
    boundedUnitFiberRunRadius ((((1,[0,1,-1]),100000),65535),[(1,3)])=
      some [(0,[(-65535,65536)]),(1,[(-65532,65539)]),(-1,[(-65538,65533)])] := by decide

#print axioms unit_fiber_radius_exact
#print axioms dense_unit_radius_exact
#print axioms bounded_dense_unit_exact
#print axioms dense_unit_radius_controls

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective
