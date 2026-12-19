import ResidualPhaseRectangleNative

/-! Repeated discovery charges each new factor against the support still available to split. -/
namespace CanonicalResidual.PhaseJoin.Rectangle

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

theorem children_cases (f : Factor) : children f = [f] ∨ ∃ b, admissible (f,b) = true ∧
    children f = [(parts (f,b)).1,(parts (f,b)).2] := by
  cases h : choose f with
  | none => exact .inl (by simp [children,h])
  | some b =>
    have ok := List.find?_some (p := fun b => admissible (f,b)) h
    exact .inr ⟨b,ok,by simp [children,h]⟩

theorem children_eval (f : Factor) (a : Nat → Bool) : eval (children f) a = evalFactor f a := by
  rcases children_cases f with unchanged | ⟨b,ok,split⟩
  · simp [unchanged,eval]
  · simpa only [split,eval,List.all_cons,List.all_nil,Bool.and_true] using parts_exact (admissible_shape ok).1 a

theorem round_eval (net : Network) (a : Nat → Bool) : eval (round net) a = eval net a := by
  induction net with
  | nil => rfl
  | cons f fs ih =>
    change eval (children f ++ round fs) a = (evalFactor f a && eval fs a)
    rw [PhaseJoin.eval_append,children_eval,ih]

theorem round_names (net : Network) : Bucket.names (round net) ⊆ Bucket.names net := by
  intro v used
  obtain ⟨g,inNet,inScope⟩ := Bucket.mem_names.mp used
  obtain ⟨f,hf,child⟩ := List.mem_flatMap.mp inNet
  refine Bucket.mem_names.mpr ⟨f,hf,?_⟩
  rcases children_cases f with no | ⟨b,_,two⟩
  · simpa only [show g = f by simpa [no] using child] using inScope
  · rw [two] at child
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at child
    rcases child with rfl | rfl
    · exact mem_scope.mp ((parts_scope (f,b)).1 (mem_scope.mpr inScope))
    · exact mem_scope.mp ((parts_scope (f,b)).2 (mem_scope.mpr inScope))

def weight (net : Network) : Nat := (net.map fun f => max 1 (scope f).length).sum

theorem weight_append (l r : Network) : weight (l++r) = weight l + weight r := by
  simp [weight,List.map_append,List.sum_append]

theorem length_le_weight (net : Network) : net.length ≤ weight net := by
  induction net with
  | nil => rfl
  | cons f fs ih =>
    have one := Nat.le_max_left 1 (scope f).length
    change fs.length+1 ≤ max 1 (scope f).length + weight fs
    omega

private theorem children_bounds (f : Factor) :
    weight (children f) ≤ weight [f] ∧ 1 ≤ (children f).length ∧
    (encNetwork (children f)).length + 5 ≤ (encNetwork [f]).length + 5*(children f).length := by
  rcases children_cases f with no | ⟨b,ok,two⟩
  · simp [no]
  · obtain ⟨rect,left,right,small⟩ := admissible_shape ok
    have increase := parts_size rect
    change (encNetwork [(parts (f,b)).1,(parts (f,b)).2]).length ≤ (encNetwork [f]).length+5 at increase
    rw [two]
    simp only [weight,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,
      Nat.max_eq_right (Nat.succ_le_of_lt left),Nat.max_eq_right (Nat.succ_le_of_lt right),
      List.length_cons,List.length_nil]
    exact ⟨small.trans (Nat.le_max_right _ _),by decide,by omega⟩

private theorem network_append_bits (l r : Network) : (encNetwork (l++r)).length =
    (encNetwork l).length + (encNetwork r).length := by
  simp only [encNetwork,encList_append,List.length_append]

theorem round_bounds (net : Network) : weight (round net) ≤ weight net ∧ net.length ≤ (round net).length ∧
    (encNetwork (round net)).length + 5*net.length ≤ (encNetwork net).length + 5*(round net).length := by
  induction net with
  | nil => simp [round,weight]
  | cons f fs ih =>
    obtain ⟨wf,nf,bf⟩ := children_bounds f
    obtain ⟨ws,ns,bs⟩ := ih
    have old : f::fs = [f] ++ fs := rfl
    change weight (children f ++ round fs) ≤ weight (f::fs) ∧
      (f::fs).length ≤ (children f ++ round fs).length ∧ _
    constructor
    · rw [weight_append,old,weight_append]
      exact Nat.add_le_add wf ws
    · constructor
      · rw [List.length_append,List.length_cons]
        omega
      · change (encNetwork (children f ++ round fs)).length + 5*(f::fs).length ≤
          (encNetwork (f::fs)).length + 5*(children f ++ round fs).length
        rw [network_append_bits,old,network_append_bits]
        simp only [List.length_append,List.length_singleton]
        omega

theorem round_eq_of_length {net : Network} (same : (round net).length = net.length) : round net = net := by
  induction net with
  | nil => rfl
  | cons f fs ih =>
    change (children f ++ round fs).length = fs.length+1 at same
    rw [List.length_append] at same
    have h := (round_bounds fs).2.1
    rcases children_cases f with no | ⟨b,_,two⟩
    · rw [no] at same
      have tail : (round fs).length = fs.length := by simp at same; omega
      change children f ++ round fs = f::fs
      rw [no,ih tail]
      rfl
    · simp only [two,List.length_cons,List.length_nil] at same
      omega

theorem fixed_after (fuel : Nat) (net : Network) (enough : weight net ≤ net.length+fuel) :
    round (round^[fuel] net) = round^[fuel] net := by
  induction fuel generalizing net with
  | zero =>
    change round net = net
    apply round_eq_of_length
    have bound := (round_bounds net).1
    have low := (round_bounds net).2.1
    have mass := length_le_weight (round net)
    omega
  | succ fuel ih =>
    by_cases same : round net = net
    · have stable (i : Nat) : round^[i] net = net := by
        induction i with
        | zero => rfl
        | succ i h => rw [Function.iterate_succ_apply',h,same]
      rw [stable,same]
    · have weightStep := (round_bounds net).1
      have lenStep := (round_bounds net).2.1
      have grows : net.length < (round net).length := by
        by_contra no
        exact same (round_eq_of_length (by omega))
      simp only [Function.iterate_succ_apply]
      exact ih (round net) (by omega)

def resource (net : Network) : Nat := (encNetwork net).length + 5*(weight net - net.length)

theorem round_resource (net : Network) : resource (round net) ≤ resource net := by
  obtain ⟨w,l,bits⟩ := round_bounds net
  have above := length_le_weight net
  have after := length_le_weight (round net)
  unfold resource
  omega

def fuel (net : Network) : Nat := (CNF.vars (net.flatMap rows)).length + net.length

theorem weight_le_fuel (net : Network) : weight net ≤ fuel net := by
  induction net with
  | nil => simp [weight,fuel]
  | cons f fs ih =>
    have one : (scope f).length ≤ (rows f).vars.length := by
      rw [scope,CNF.length_distinctVars]
      exact CNF.numVars_le_length_vars _
    have mass : max 1 (scope f).length ≤ (rows f).vars.length+1 := by omega
    have shape : fuel (f::fs) = (rows f).vars.length+1+fuel fs := by
      simp [fuel,CNF.vars,List.flatten_append,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
    change max 1 (scope f).length+weight fs ≤ fuel (f::fs)
    rw [shape]
    exact Nat.add_le_add mass ih

theorem fuel_poly : ComputableInPolyTime fuel encNetwork encUnary := by
  have body := flatMapWithInput (f := fun (_ : Network) f => rows f) id' (rows_poly.comp (snd encNetwork encFactor))
  have positions := (CNF.computableInPolyTime_vars encNat).comp body
  exact unary_add' ((length_list encNat).comp positions) (length_list encFactor)

def normalize (net : Network) : Network := round^[fuel net] net

theorem normalize_fixed (net : Network) : round (normalize net) = normalize net :=
  fixed_after _ net ((weight_le_fuel net).trans (Nat.le_add_left ..))

theorem normalize_eval (net : Network) (a : Nat → Bool) : eval (normalize net) a = eval net a := by
  unfold normalize
  induction fuel net with
  | zero => rfl
  | succ i ih => rw [Function.iterate_succ_apply',round_eval,ih]

theorem normalize_names (net : Network) : Bucket.names (normalize net) ⊆ Bucket.names net := by
  unfold normalize
  induction fuel net with
  | zero => exact fun _ h => h
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact fun _ h => ih (round_names _ h)

theorem normalize_resource (net : Network) : resource (normalize net) ≤ resource net := by
  unfold normalize
  induction fuel net with
  | zero => rfl
  | succ i ih => rw [Function.iterate_succ_apply']; exact (round_resource _).trans ih

theorem normalize_poly : ComputableInPolyTime normalize encNetwork encNetwork := by
  have counts : PolyBounded (fun net => (encNetwork net).length) fuel := by
    simpa only [encUnary_apply,List.length_replicate] using fuel_poly.polyBounded_length
  have bound := PolyBounded.self.add ((PolyBounded.const 5).mul counts)
  exact (iterate_spec (step := round) fuel_poly id' round_poly
    (fun seed _ state => resource state ≤ resource seed) (fun _ => le_rfl)
    (fun _ _ s _ before => (round_resource s).trans before) bound (by
      intro seed _ s _ before
      have counts := weight_le_fuel seed
      unfold resource at before
      omega)).1

end CanonicalResidual.PhaseJoin.Rectangle

#print axioms CanonicalResidual.PhaseJoin.Rectangle.normalize_fixed
#print axioms CanonicalResidual.PhaseJoin.Rectangle.normalize_eval
#print axioms CanonicalResidual.PhaseJoin.Rectangle.normalize_names
#print axioms CanonicalResidual.PhaseJoin.Rectangle.normalize_resource
#print axioms CanonicalResidual.PhaseJoin.Rectangle.normalize_poly
