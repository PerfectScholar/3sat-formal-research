import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmLatticePacking
import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmUnitFiberDyadic

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

set_option maxHeartbeats 3500000

def residueDyadicVectors (d n : Nat) : List JointPoint :=
  (0,1)::(dyadicValues n).map (fun w=>(0,(d:Int)*w))

def residueDyadicKeys : List Int := [-1,0,1]

theorem lattice_div_mod_multiple (d : Nat) (positive : 0<d) (x : Int) :
    ((d:Int)*x)/(d:Int)=x ∧ ((d:Int)*x)%(d:Int)=0 := by
  have pos : 0<(d:Int) := by omega
  have eq : ((d:Int)*x)/(d:Int)=x := (Int.ediv_eq_iff_of_pos pos).mpr
    ⟨by nlinarith,by nlinarith only [pos]⟩
  have bal := Int.emod_add_mul_ediv ((d:Int)*x) (d:Int)
  rw [eq] at bal
  exact ⟨eq,by omega⟩

theorem lattice_div_mod_one (d : Nat) (large : 1<d) :
    (1:Int)/(d:Int)=0 ∧ (1:Int)%(d:Int)=1 := by
  have pos : 0<(d:Int) := by omega
  have q : (1:Int)/(d:Int)=0 := (Int.ediv_eq_iff_of_pos pos).mpr (by
    simp
    omega)
  have bal := Int.emod_add_mul_ediv 1 (d:Int)
  rw [q] at bal
  exact ⟨q,by omega⟩

theorem residue_dyadic_radius (d n : Nat) (large : 1<d) :
    latticeRadius d (residueDyadicVectors d n)=1 := by
  unfold latticeRadius latticeResidues residueDyadicVectors fieldLimit
  simp [List.map_map,Function.comp_def,(lattice_div_mod_one d large).2,
    fun x=>(lattice_div_mod_multiple d (by omega) x).2]

theorem residue_dyadic_packed (d n : Nat) (large : 1<d) :
    latticePackedVectors d (latticeRadius d (residueDyadicVectors d n)) (residueDyadicVectors d n)=
      (1,0)::unitDyadicVectors n := by
  rw [residue_dyadic_radius d n large]
  unfold latticePackedVectors residueDyadicVectors unitDyadicVectors
  simp [List.map_map,Function.comp_def,latticePack,(lattice_div_mod_one d large).1,(lattice_div_mod_one d large).2,
    fun x=>(lattice_div_mod_multiple d (by omega) x).1,fun x=>(lattice_div_mod_multiple d (by omega) x).2]

theorem unit_dyadic_lookup_zero_eq (keys : List Int) (mem : (0:Int)∈keys) (n : Nat) :
    unitFiberLookup (unitFiberRun keys (unitDyadicVectors n)) 0=
      unitFiberLookup (unitFiberRun [0] (unitDyadicVectors n)) 0 := by
  induction n with
  | zero =>
    change unitFiberLookup (unitFiberStart keys) 0=unitFiberLookup (unitFiberStart [0]) 0
    rw [unitFiberStart,unitFiberStart,unit_fiber_lookup_table,unit_fiber_lookup_table]
    simp [mem]
  | succ n ih =>
    change unitFiberLookup (unitFiberUpdate keys (0,((2^n:Nat):Int)) (unitFiberRun keys (unitDyadicVectors n))) 0=
      unitFiberLookup (unitFiberUpdate [0] (0,((2^n:Nat):Int)) (unitFiberRun [0] (unitDyadicVectors n))) 0
    simp [unitFiberUpdate,unit_fiber_lookup_table,mem,ih]

theorem unit_dyadic_lookup_zero (keys : List Int) (mem : (0:Int)∈keys) (n : Nat) :
    unitFiberLookup (unitFiberRun keys (unitDyadicVectors n)) 0=
      [(1-((2^n:Nat):Int),((2^n:Nat):Int))] := by
  rw [unit_dyadic_lookup_zero_eq keys mem n,unit_fiber_dyadic]
  rfl

theorem unit_dyadic_lookup_nonzero (keys : List Int) (n : Nat) (q : Int) (ne : q≠0) :
    unitFiberLookup (unitFiberRun keys (unitDyadicVectors n)) q=[] := by
  induction n with
  | zero =>
    change unitFiberLookup (unitFiberStart keys) q=[]
    rw [unitFiberStart,unit_fiber_lookup_table]
    simp [ne]
  | succ n ih =>
    change unitFiberLookup (unitFiberUpdate keys (0,((2^n:Nat):Int)) (unitFiberRun keys (unitDyadicVectors n))) q=[]
    simp [unitFiberUpdate,unit_fiber_lookup_table,ih,shiftFieldIntervals,normalizeFieldIntervals]

theorem residue_dyadic_prefix_bound (n : Nat) : UnitFiberPrefixBound 1 residueDyadicKeys (unitDyadicVectors n) := by
  induction n with
  | zero => trivial
  | succ n ih =>
    change (∀ row∈unitFiberRun residueDyadicKeys (unitDyadicVectors (n+1)),row.2.length≤1) ∧
      UnitFiberPrefixBound 1 residueDyadicKeys (unitDyadicVectors n)
    refine ⟨?_,ih⟩
    intro row mem
    rw [← unit_fiber_run_row_lookup _ _ mem]
    by_cases zero : row.1=0
    · rw [zero,unit_dyadic_lookup_zero residueDyadicKeys (by decide)]
      simp
    · rw [unit_dyadic_lookup_nonzero _ _ _ zero]
      simp

theorem residue_dyadic_packed_table (n : Nat) :
    unitFiberRun residueDyadicKeys ((1,0)::unitDyadicVectors n)=
      residueDyadicKeys.map (fun q=>(q,[(1-((2^n:Nat):Int),((2^n:Nat):Int))])) := by
  change unitFiberUpdate residueDyadicKeys (1,0) (unitFiberRun residueDyadicKeys (unitDyadicVectors n))=_
  unfold unitFiberUpdate unitFiberTable
  apply List.map_congr_left
  intro q mem
  have qcases : q= -1 ∨ q=0 ∨ q=1 := by simpa [residueDyadicKeys] using mem
  have same := unit_dyadic_lookup_zero residueDyadicKeys (by decide) n
  have empty (q' : Int) (ne : q'≠0) := unit_dyadic_lookup_nonzero residueDyadicKeys n q' ne
  rcases qcases with rfl | rfl | rfl <;>
    simp [same,empty,shiftFieldIntervals,normalizeFieldIntervals,insertFieldInterval]

theorem residue_dyadic_packed_key_cover (n : Nat) :
    ∀ q∈fieldValues (((1,0)::unitDyadicVectors n : List JointPoint).map Prod.fst),q∈residueDyadicKeys := by
  have keys : (unitDyadicVectors n).map Prod.fst=(dyadicValues n).map (fun _=>0) := by
    simp [unitDyadicVectors,List.map_map,Function.comp_def]
  have rad : fieldLimit ((unitDyadicVectors n).map Prod.fst)=0 := by
    rw [keys]
    simp [fieldLimit]
  intro q h
  obtain ⟨x,hx,eq⟩ := (extend_values_mem 1 _ _).mp h
  have b := values_bound _ hx
  rw [rad] at b
  have z : x=0 := by omega
  rw [z] at eq
  rcases eq with rfl | rfl | rfl <;> simp [residueDyadicKeys]

theorem residue_dyadic_compressed (d n : Nat) (large : 1<d) :
    let packed := latticePackedVectors d (latticeRadius d (residueDyadicVectors d n)) (residueDyadicVectors d n)
    boundedUnitFiberRun (((1,residueDyadicKeys),jointRadius packed+1),packed)=
      some (residueDyadicKeys.map (fun q=>(q,[(1-((2^n:Nat):Int),((2^n:Nat):Int))]))) := by
  dsimp only
  rw [residue_dyadic_packed d n large,← residue_dyadic_packed_table n]
  apply bounded_unit_fiber_complete (residue_dyadic_packed_key_cover n) le_rfl
  refine ⟨?_,residue_dyadic_prefix_bound n⟩
  intro row mem
  rw [residue_dyadic_packed_table] at mem
  obtain ⟨q,_,rfl⟩ := List.mem_map.mp mem
  simp

theorem residue_dyadic_gap (d n : Nat) (large : 3<d) (t : Int) :
    ¬pointScore (residueDyadicVectors d n) 0 ((d:Int)*t+2) := by
  intro hit
  obtain ⟨r,x,residue,eq,actual⟩ := lattice_point_backward d (latticeRadius d (residueDyadicVectors d n)) _ hit
  rw [residue_dyadic_packed d n (by omega),residue_dyadic_radius d n (by omega)] at actual
  have key := residue_dyadic_packed_key_cover n _ (point_score_key _ actual)
  have keyeq : latticePack 1 0 r=r := by simp [latticePack]
  rw [keyeq] at key
  have rsmall : r= -1 ∨ r=0 ∨ r=1 := by simpa [residueDyadicKeys] using key
  have dvd : (d:Int) ∣ (r-2) := by
    refine ⟨t-x,?_⟩
    unfold latticeField at eq
    linear_combination -eq
  have small : 0<(r-2).natAbs ∧ (r-2).natAbs<d := by rcases rsmall with rfl | rfl | rfl <;> simp <;> omega
  have le := Nat.le_of_dvd small.1 (Int.natAbs_dvd_natAbs.mpr dvd)
  rw [Int.natAbs_natCast] at le
  omega

theorem residue_dyadic_center (d n k : Nat) (large : 1<d) (hk : k<2^n) :
    pointScore (residueDyadicVectors d n) 0 ((d:Int)*(k:Int)) := by
  let packed := latticePackedVectors d (latticeRadius d (residueDyadicVectors d n)) (residueDyadicVectors d n)
  let ctx : UnitFiberBudget := ((1,residueDyadicKeys),jointRadius packed+1)
  have hit : boundedUnitFiberRun (ctx,packed)=some (residueDyadicKeys.map
      (fun q=>(q,[(1-((2^n:Nat):Int),((2^n:Nat):Int))]))) := residue_dyadic_compressed d n large
  have cover : ∀ q∈fieldValues (packed.map Prod.fst),q∈ctx.1.2 := by
    unfold packed
    rw [residue_dyadic_packed d n large]
    exact residue_dyadic_packed_key_cover n
  have actual : pointScore packed 0 (k:Int) := by
    apply (bounded_unit_fiber_exact hit cover 0 (k:Int)).mp
    rw [show residueDyadicKeys.map (fun q=>(q,[(1-((2^n:Nat):Int),((2^n:Nat):Int))]))=
      unitFiberTable residueDyadicKeys (fun _=>[(1-((2^n:Nat):Int),((2^n:Nat):Int))]) by rfl,
      unit_fiber_lookup_table,ite_eq_left (by decide : (0:Int)∈residueDyadicKeys)]
    have pow : 0<(2:Nat)^n := by positivity
    refine ⟨_,List.mem_cons_self,?_⟩
    unfold unitIntervalContains
    omega
  have decoded := lattice_decoded_point d (residueDyadicVectors d n) actual
  have q : latticeKeyQuotient (latticeRadius d (residueDyadicVectors d n)) 0=0 := by
    rw [residue_dyadic_radius d n large]
    decide
  have r : latticeKeyResidue (latticeRadius d (residueDyadicVectors d n)) 0=0 := by
    rw [residue_dyadic_radius d n large]
    decide
  rw [q,r] at decoded
  simpa [latticeField] using decoded

theorem residue_dyadic_unit_count (d n : Nat) (large : 3<d) :
    2^n≤(unitFiberLookup (unitFiberRun [0] (residueDyadicVectors d n)) 0).length := by
  classical
  let ps := unitFiberLookup (unitFiberRun [0] (residueDyadicVectors d n)) 0
  have cover : ∀ q∈fieldValues ((residueDyadicVectors d n).map Prod.fst),q∈([0]:List Int) := by
    have key : ((residueDyadicVectors d n).map Prod.fst)=(0::(dyadicValues n).map (fun _=>0)) := by
      simp [residueDyadicVectors,List.map_map,Function.comp_def]
    have rad : fieldLimit ((residueDyadicVectors d n).map Prod.fst)=0 := by rw [key]; simp [fieldLimit]
    intro q h
    have b := values_bound _ h
    rw [rad] at b
    simp [show q=0 by omega]
  have exactSet (x : Int) : unitIntervalUnion ps x↔pointScore (residueDyadicVectors d n) 0 x :=
    unit_fiber_run_exact [0] _ cover 0 x
  have existsInterval (k : Nat) (hk : k∈Finset.range (2^n)) :
      ∃ p∈ps,unitIntervalContains p ((d:Int)*(k:Int)) :=
    (exactSet _).mpr (residue_dyadic_center d n k (by omega) (Finset.mem_range.mp hk))
  let choose (k : Nat) : FieldInterval :=
    if hk : k∈Finset.range (2^n) then Classical.choose (existsInterval k hk) else (0,0)
  have spec (k : Nat) (hk : k∈Finset.range (2^n)) :
      choose k∈ps ∧ unitIntervalContains (choose k) ((d:Int)*(k:Int)) := by
    unfold choose
    rw [dite_eq_left hk]
    exact Classical.choose_spec (existsInterval k hk)
  have into : ∀ k∈Finset.range (2^n),choose k∈ps.toFinset := fun k hk=>List.mem_toFinset.mpr (spec k hk).1
  have inj : Set.InjOn choose ((Finset.range (2^n)):Set Nat) := by
    intro k hk l hl same
    by_contra ne
    have gap (a b : Nat) (ha : a∈Finset.range (2^n)) (hb : b∈Finset.range (2^n)) (lt : a<b)
        (eq : choose a=choose b) : False := by
      have left := spec a ha
      have right := spec b hb
      rw [← eq] at right
      have le : (d:Int)*(a:Int)+2<(d:Int)*(b:Int) := by
        have step := mul_le_mul_of_nonneg_left (show (a:Int)+1≤(b:Int) by omega) (by omega : (0:Int)≤(d:Int))
        nlinarith only [step,show (3:Int)<(d:Int) by omega]
      have bnd : unitIntervalContains (choose a) ((d:Int)*(a:Int)+2) := by
        unfold unitIntervalContains at *
        omega
      exact residue_dyadic_gap d n large a ((exactSet _).mp ⟨choose a,left.1,bnd⟩)
    by_cases lt : k<l
    · exact gap k l hk hl lt same
    · exact gap l k hl hk (by omega) same.symm
  exact (Finset.card_range _ ▸ (Finset.card_le_card_of_injOn choose into inj)).trans (List.toFinset_card_le ps)

#print axioms residue_dyadic_compressed
#print axioms residue_dyadic_gap
#print axioms residue_dyadic_unit_count

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

