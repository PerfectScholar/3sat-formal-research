import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmConditionalSpinCountBound

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

open OneSidedObjective
set_option maxHeartbeats 3500000

abbrev ConditionalTerm := Int×SpinConditions
abbrev ConditionalPolynomial := List ConditionalTerm

def conditionalTermValue (s : Nat→Int) (t : ConditionalTerm) : Int :=
  if conditionsHold t.2 s then t.1 else 0

def conditionalPolynomialValue (s : Nat→Int) (ts : ConditionalPolynomial) : Int :=
  (ts.map (conditionalTermValue s)).sum

def conditionalProductTerm (a b : ConditionalTerm) : ConditionalTerm :=
  (a.1*b.1,a.2++b.2)

def conditionalProduct (as bs : ConditionalPolynomial) : ConditionalPolynomial :=
  as.flatMap fun a=>bs.map (conditionalProductTerm a)

theorem conditional_product_term_value (s : Nat→Int) (a b : ConditionalTerm) :
    conditionalTermValue s (conditionalProductTerm a b)=conditionalTermValue s a*conditionalTermValue s b := by
  have eq : conditionsHold (a.2++b.2) s=(conditionsHold a.2 s && conditionsHold b.2 s) := by
    simp [conditionsHold,List.all_append]
  change (if conditionsHold (a.2++b.2) s then a.1*b.1 else 0) =
    (if conditionsHold a.2 s then a.1 else 0)*(if conditionsHold b.2 s then b.1 else 0)
  rw [eq]
  cases ha : conditionsHold a.2 s <;> cases hb : conditionsHold b.2 s <;> simp

theorem conditional_value_append (s : Nat→Int) (as bs : ConditionalPolynomial) :
    conditionalPolynomialValue s (as++bs)=conditionalPolynomialValue s as+conditionalPolynomialValue s bs := by
  simp [conditionalPolynomialValue,List.map_append,List.sum_append]

theorem conditional_right_product_value (s : Nat→Int) (a : ConditionalTerm) (bs : ConditionalPolynomial) :
    conditionalPolynomialValue s (bs.map (conditionalProductTerm a))=
      conditionalTermValue s a*conditionalPolynomialValue s bs := by
  induction bs with
  | nil => simp [conditionalPolynomialValue]
  | cons b bs ih =>
    change conditionalTermValue s (conditionalProductTerm a b)+conditionalPolynomialValue s (bs.map (conditionalProductTerm a))=_
    rw [conditional_product_term_value,ih]
    simp [conditionalPolynomialValue,mul_add]

theorem conditional_product_value (s : Nat→Int) (as bs : ConditionalPolynomial) :
    conditionalPolynomialValue s (conditionalProduct as bs)=
      conditionalPolynomialValue s as*conditionalPolynomialValue s bs := by
  induction as with
  | nil => simp [conditionalProduct,conditionalPolynomialValue]
  | cons a as ih =>
    change conditionalPolynomialValue s (bs.map (conditionalProductTerm a)++conditionalProduct as bs)=_
    rw [conditional_value_append,ih,conditional_right_product_value]
    simp [conditionalPolynomialValue,add_mul]
def conditionalScale (k : Int) (ts : ConditionalPolynomial) : ConditionalPolynomial :=
  ts.map fun t=>(k*t.1,t.2)

theorem conditional_scale_value (s : Nat→Int) (k : Int) (ts : ConditionalPolynomial) :
    conditionalPolynomialValue s (conditionalScale k ts)=k*conditionalPolynomialValue s ts := by
  induction ts with
  | nil => simp [conditionalScale,conditionalPolynomialValue]
  | cons t ts ih =>
    have term : conditionalTermValue s (k*t.1,t.2)=k*conditionalTermValue s t := by
      unfold conditionalTermValue
      split <;> simp
    change conditionalTermValue s (k*t.1,t.2)+conditionalPolynomialValue s (conditionalScale k ts)=_
    rw [term,ih]
    simp [conditionalPolynomialValue,mul_add]

def unaryConditionTerms (d : Nat×Int) : ConditionalPolynomial :=
  [(d.2,[(d.1,-1)]),(d.2,[(d.1,1)])]

def bondConditionTerms (e : Coupling) : ConditionalPolynomial :=
  [(e.2,[(e.1.1,-1),(e.1.2,-1)]),(-e.2,[(e.1.1,-1),(e.1.2,1)]),
    (-e.2,[(e.1.1,1),(e.1.2,-1)]),(e.2,[(e.1.1,1),(e.1.2,1)])]

def energyConditionTerms (m : Model) : ConditionalPolynomial :=
  m.1.flatMap unaryConditionTerms++m.2.flatMap bondConditionTerms

theorem unary_condition_value (s : Nat→Int) (valid : Ternary s) (d : Nat×Int) :
    conditionalPolynomialValue s (unaryConditionTerms d)=unary s d := by
  rcases valid d.1 with h | h | h <;>
    simp [conditionalPolynomialValue,conditionalTermValue,conditionsHold,unaryConditionTerms,unary,h]

theorem bond_condition_value (s : Nat→Int) (valid : Ternary s) (e : Coupling) :
    conditionalPolynomialValue s (bondConditionTerms e)=bond s e := by
  rcases valid e.1.1 with h | h | h <;> rcases valid e.1.2 with k | k | k <;>
    simp [conditionalPolynomialValue,conditionalTermValue,conditionsHold,bondConditionTerms,bond,h,k]

theorem energy_condition_value (s : Nat→Int) (valid : Ternary s) (m : Model) :
    conditionalPolynomialValue s (energyConditionTerms m)=energy m s := by
  have us (ds : Charges) : conditionalPolynomialValue s (ds.flatMap unaryConditionTerms)=(ds.map (unary s)).sum := by
    induction ds with
    | nil => rfl
    | cons d ds ih =>
      change conditionalPolynomialValue s (unaryConditionTerms d++ds.flatMap unaryConditionTerms)=_
      rw [conditional_value_append,unary_condition_value s valid,ih]
      rfl
  have ws (es : List Coupling) : conditionalPolynomialValue s (es.flatMap bondConditionTerms)=(es.map (bond s)).sum := by
    induction es with
    | nil => rfl
    | cons e es ih =>
      change conditionalPolynomialValue s (bondConditionTerms e++es.flatMap bondConditionTerms)=_
      rw [conditional_value_append,bond_condition_value s valid,ih]
      rfl
  rw [energyConditionTerms,conditional_value_append,us,ws]
  rfl

def linearConditionTerms (k : Int) (bs : Charges) : ConditionalPolynomial :=
  bs.flatMap (fun d=>[(k*d.2,[(d.1,1)]),(-k*d.2,[(d.1,-1)])])

theorem linear_condition_value (k : Int) (bs : Charges) (s : Nat→Int) (valid : Ternary s) :
    conditionalPolynomialValue s (linearConditionTerms k bs)=k*fieldRows bs s := by
  induction bs with
  | nil => simp [linearConditionTerms,conditionalPolynomialValue,fieldRows]
  | cons d bs ih =>
    change conditionalPolynomialValue s ([(k*d.2,[(d.1,1)]),(-k*d.2,[(d.1,-1)])]++linearConditionTerms k bs)=_
    rw [conditional_value_append,ih]
    have one : conditionalPolynomialValue s [(k*d.2,[(d.1,1)]),(-k*d.2,[(d.1,-1)])]=k*d.2*s d.1 := by
      rcases valid d.1 with h | h | h <;>
        simp [conditionalPolynomialValue,conditionalTermValue,conditionsHold,h]
    rw [one]
    change k*d.2*s d.1+k*fieldRows bs s=k*(d.2*s d.1+fieldRows bs s)
    ring

def polynomialSupported (bs : Charges) (ts : ConditionalPolynomial) : Prop :=
  ∀ t∈ts,conditionsSupported bs t.2

theorem conditional_product_supported {bs : Charges} {as ts : ConditionalPolynomial}
    (first : polynomialSupported bs as) (second : polynomialSupported bs ts) :
    polynomialSupported bs (conditionalProduct as ts) := by
  intro t mem c used
  obtain ⟨a,am,rest⟩ := List.mem_flatMap.mp mem
  obtain ⟨b,bm,rfl⟩ := List.mem_map.mp rest
  rcases List.mem_append.mp used with h | h
  · exact first a am c h
  · exact second b bm c h

theorem conditional_scale_supported {bs : Charges} {ts : ConditionalPolynomial}
    (k : Int) (support : polynomialSupported bs ts) : polynomialSupported bs (conditionalScale k ts) := by
  intro t mem
  obtain ⟨a,am,rfl⟩ := List.mem_map.mp mem
  exact support a am

theorem polynomial_supported_append {bs : Charges} {as ts : ConditionalPolynomial}
    (first : polynomialSupported bs as) (second : polynomialSupported bs ts) :
    polynomialSupported bs (as++ts) := by
  intro t mem
  rcases List.mem_append.mp mem with h | h
  · exact first t h
  · exact second t h

theorem energy_condition_supported {bs : Charges} {m : Model}
    (unaryNames : ∀ d∈m.1,d.1∈bs.map Prod.fst)
    (bondNames : ∀ e∈m.2,e.1.1∈bs.map Prod.fst ∧ e.1.2∈bs.map Prod.fst) :
    polynomialSupported bs (energyConditionTerms m) := by
  apply polynomial_supported_append
  · intro t mem
    obtain ⟨d,dm,tm⟩ := List.mem_flatMap.mp mem
    simp only [unaryConditionTerms,List.mem_cons,List.not_mem_nil,or_false] at tm
    rcases tm with rfl | rfl <;> intro c cm <;>
      rcases List.mem_singleton.mp cm with rfl <;> exact unaryNames d dm
  · intro t mem
    obtain ⟨e,em,tm⟩ := List.mem_flatMap.mp mem
    have names := bondNames e em
    simp only [bondConditionTerms,List.mem_cons,List.not_mem_nil,or_false] at tm
    rcases tm with rfl | rfl | rfl | rfl <;> intro c cm <;>
      simp only [List.mem_cons,List.not_mem_nil,or_false] at cm <;>
      rcases cm with rfl | rfl <;> first | exact names.1 | exact names.2

theorem linear_condition_supported {bs ds : Charges} (k : Int)
    (names : ∀ d∈ds,d.1∈bs.map Prod.fst) : polynomialSupported bs (linearConditionTerms k ds) := by
  intro t mem
  obtain ⟨d,dm,tm⟩ := List.mem_flatMap.mp mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at tm
  rcases tm with rfl | rfl <;> intro c cm <;>
    rcases List.mem_singleton.mp cm with rfl <;> exact names d dm

theorem sampled_pair_members {α : Type} {xs : List α} {p : α×α}
    (mem : p∈CanonicalResidual.PhaseJoin.AffineCoverMultiplicity.pairs xs) : p.1∈xs ∧ p.2∈xs := by
  induction xs with
  | nil => contradiction
  | cons d xs ih =>
    rw [CanonicalResidual.PhaseJoin.AffineCoverMultiplicity.pairs_cons,List.mem_append] at mem
    rcases mem with m | m
    · obtain ⟨e,em,rfl⟩ := List.mem_map.mp m
      exact ⟨List.mem_cons_self,List.mem_cons_of_mem _ em⟩
    · exact ⟨List.mem_cons_of_mem _ (ih m).1,List.mem_cons_of_mem _ (ih m).2⟩

theorem sampled_condition_supported (rs : Ramps) {actual base : Charges}
    (names : ∀ d∈actual,d.1∈base.map Prod.fst) :
    polynomialSupported base (energyConditionTerms (sampledPatch rs actual)) := by
  apply energy_condition_supported
  · intro d mem
    obtain ⟨e,em,rfl⟩ := List.mem_map.mp mem
    exact names e em
  · intro e mem
    obtain ⟨p,pm,rfl⟩ := List.mem_map.mp mem
    exact ⟨names p.1 (sampled_pair_members pm).1,names p.2 (sampled_pair_members pm).2⟩

#print axioms conditional_product_value
#print axioms energy_condition_value
#print axioms linear_condition_value
#print axioms sampled_condition_supported

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective
