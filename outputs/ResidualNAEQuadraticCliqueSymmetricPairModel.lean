import ResidualNAEQuadraticCliqueZeroSpinRounding

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair

open DensePairs.SoftLock.PairBand (endpoints)
open CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Contraction (Table lookup expand)

set_option maxHeartbeats 2300000

def lock (es : List Coupling) (p : Key) : Int :=
  TwoClasses.lookupWeight es p.1 p.2

def parallel (es : List Coupling) (p q : Key) : Int :=
  TwoClasses.lookupWeight es p.1 q.1

def crossed (es : List Coupling) (p q : Key) : Int :=
  TwoClasses.lookupWeight es p.1 q.2

def bias (es : List Coupling) (p q : Key) : Int := parallel es p q - crossed es p q

def singletons (es : List Coupling) (ps : List Key) : List Nat :=
  (liveNames es).filter (fun v => !(endpoints ps).contains v)

def singletonRows (es : List Coupling) (ps : List Key) : List Coupling :=
  es.filter (fun r => !(endpoints ps).contains r.1.1 && !(endpoints ps).contains r.1.2)

def mixedLinks (es : List Coupling) (ps : List Key) : List (Key × Nat) :=
  ps.flatMap (fun p => (singletons es ps).map (p,·))

def blockRows (a b : Int) (p q : Key) : List Coupling :=
  [uniformRow a (p.1,q.1),uniformRow b (p.1,q.2),uniformRow b (p.2,q.1),uniformRow a (p.2,q.2)]

def mixedRows (w : Int) (p : Key) (v : Nat) : List Coupling :=
  [uniformRow w (p.1,v),uniformRow w (p.2,v)]

def template (es : List Coupling) (ps : List Key) : List Coupling :=
  (ps.map (fun p => uniformRow (lock es p) p)) ++
    ((pairs ps).flatMap (fun pq => blockRows (parallel es pq.1 pq.2) (crossed es pq.1 pq.2) pq.1 pq.2)) ++
    ((mixedLinks es ps).flatMap (fun pv => mixedRows (TwoClasses.lookupWeight es pv.1.1 pv.2) pv.1 pv.2)) ++
    singletonRows es ps

def compressed (es : List Coupling) (ps : List Key) : List Coupling :=
  ((pairs ps).map (fun pq => uniformRow (2*(parallel es pq.1 pq.2 + crossed es pq.1 pq.2)) (pq.1.1,pq.2.1))) ++
    ((mixedLinks es ps).map (fun pv => uniformRow (2*TwoClasses.lookupWeight es pv.1.1 pv.2) (pv.1.1,pv.2))) ++
    singletonRows es ps

def constant (es : List Coupling) (ps : List Key) : Int := (ps.map (lock es)).sum

def average (a : Nat → Bool) (p : Key) : Int :=
  (if a p.1 then 1 else 0) + (if a p.2 then 1 else 0) - 1

def difference (a : Nat → Bool) (p : Key) : Int :=
  (if a p.1 then 1 else 0) - (if a p.2 then 1 else 0)

def meanAssignment (a : Nat → Bool) (ps : List Key) (x : Nat) : Int :=
  match ps.find? (fun p => p.1 == x) with
  | none => integerSpin (a x)
  | some p => average a p

def defectEnergy (es : List Coupling) (ps : List Key) (a : Nat → Bool) : Int :=
  (ps.map (fun p => -2*lock es p*(difference a p)^2)).sum +
    ((pairs ps).map (fun pq => 2*bias es pq.1 pq.2*difference a pq.1*difference a pq.2)).sum

private theorem firsts_sublist (ps : List Key) : (ps.map Prod.fst).Sublist (endpoints ps) := by
  induction ps with
  | nil => exact List.Sublist.refl _
  | cons p tail ih => exact List.Sublist.cons_cons p.1 (List.Sublist.cons p.2 ih)

theorem firsts_nodup {ps : List Key} (nd : (endpoints ps).Nodup) : (ps.map Prod.fst).Nodup :=
  nd.sublist (firsts_sublist ps)

theorem endpoint_used {ps : List Key} {p : Key} (used : p ∈ ps) :
    p.1 ∈ endpoints ps ∧ p.2 ∈ endpoints ps :=
  ⟨List.mem_flatMap.mpr ⟨p,used,by simp⟩,List.mem_flatMap.mpr ⟨p,used,by simp⟩⟩

private theorem mean_on_pair {ps : List Key} (nd : (endpoints ps).Nodup) (a : Nat → Bool)
    {p : Key} (used : p ∈ ps) : meanAssignment a ps p.1 = average a p := by
  rw [meanAssignment,Recover.find_key (key := Prod.fst) (firsts_nodup nd) used]

private theorem mean_on_single {ps : List Key} (a : Nat → Bool) {v : Nat}
    (outer : v ∉ endpoints ps) : meanAssignment a ps v = integerSpin (a v) := by
  have none : ps.find? (fun p => p.1 == v) = none := by
    apply List.find?_eq_none.mpr
    intro p hp h
    exact outer (beq_iff_eq.mp h ▸ (endpoint_used hp).1)
  rw [meanAssignment,none]

theorem mean_ternary (a : Nat → Bool) (ps : List Key) (v : Nat) :
    meanAssignment a ps v = -1 ∨ meanAssignment a ps v = 0 ∨ meanAssignment a ps v = 1 := by
  cases hit : ps.find? (fun p => p.1 == v) with
  | none => cases h : a v <;> simp [meanAssignment,hit,integerSpin,h]
  | some p => cases h : a p.1 <;> cases j : a p.2 <;> norm_num [meanAssignment,hit,average,h,j]

private theorem first_spin (a : Nat → Bool) (p : Key) :
    integerSpin (a p.1) = average a p + difference a p := by
  cases h : a p.1 <;> cases j : a p.2 <;> norm_num [integerSpin,average,difference,h,j]

private theorem second_spin (a : Nat → Bool) (p : Key) :
    integerSpin (a p.2) = average a p - difference a p := by
  cases h : a p.1 <;> cases j : a p.2 <;> norm_num [integerSpin,average,difference,h,j]

private theorem lock_identity (a : Nat → Bool) (p : Key) (w : Int) :
    w*integerSpin (a p.1)*integerSpin (a p.2) = w + (-2*w)*(difference a p)^2 := by
  cases h : a p.1 <;> cases j : a p.2 <;> simp [integerSpin,difference,h,j] <;> ring

private theorem uniform_term (z : Nat → Int) (w : Int) (p : Key) :
    (uniformRow w p).2*z (uniformRow w p).1.1*z (uniformRow w p).1.2 = w*z p.1*z p.2 := by
  unfold uniformRow edge
  split
  · rfl
  · dsimp only
    ring

private theorem quadratic_append (z : Nat → Int) (xs ys : List Coupling) :
    integerQuadratic (xs ++ ys) z = integerQuadratic xs z + integerQuadratic ys z := by
  simp only [integerQuadratic,List.map_append,List.sum_append]

private theorem block_identity (a : Nat → Bool) (A B : Int) (p q : Key) :
    integerQuadratic (blockRows A B p q) (fun v => integerSpin (a v)) =
      2*(A+B)*average a p*average a q + 2*(A-B)*difference a p*difference a q := by
  simp only [integerQuadratic,blockRows,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,
    uniform_term (fun v => integerSpin (a v))]
  simp only [first_spin a p,second_spin a p,first_spin a q,second_spin a q]
  ring

private theorem mixed_identity (a : Nat → Bool) (w : Int) (p : Key) (v : Nat) :
    integerQuadratic (mixedRows w p v) (fun x => integerSpin (a x)) =
      2*w*average a p*integerSpin (a v) := by
  simp only [integerQuadratic,mixedRows,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,
    uniform_term (fun v => integerSpin (a v))]
  simp only [first_spin a p,second_spin a p]
  ring

theorem pair_members {ps : List Key} {pq : Key × Key} (h : pq ∈ pairs ps) :
    pq.1 ∈ ps ∧ pq.2 ∈ ps := by
  induction ps with
  | nil => simp [pairs,tails] at h
  | cons p ps ih =>
    rw [pairs_cons] at h
    rcases List.mem_append.mp h with a | b
    · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp a
      exact ⟨List.mem_cons_self,List.mem_cons_of_mem _ hq⟩
    · exact ⟨List.mem_cons_of_mem _ (ih b).1,List.mem_cons_of_mem _ (ih b).2⟩

theorem pair_distinct {ps : List Key} (nd : ps.Nodup) {pq : Key × Key} (h : pq ∈ pairs ps) :
    pq.1 ≠ pq.2 := by
  induction ps with
  | nil => simp [pairs,tails] at h
  | cons p ps ih =>
    rw [pairs_cons] at h
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    rcases List.mem_append.mp h with a | b
    · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp a
      intro eq
      change p = q at eq
      subst q
      exact fresh hq
    · exact ih tail b

theorem roster_nodup {ps : List Key} (nd : (endpoints ps).Nodup) : ps.Nodup :=
  List.Nodup.of_map Prod.fst (firsts_nodup nd)

private theorem cost_flat {α : Type} (z : Nat → Int) (xs : List α) (emit : α → List Coupling) :
    integerQuadratic (xs.flatMap emit) z = (xs.map fun p => integerQuadratic (emit p) z).sum :=
  Recover.Articulation.sum_flat xs emit (fun r => r.2*z r.1.1*z r.1.2)

theorem template_decomposition (es : List Coupling) {ps : List Key} (nd : (endpoints ps).Nodup)
    (a : Nat → Bool) :
    Iteration.evalInteger (template es ps) a =
      constant es ps + integerQuadratic (compressed es ps) (meanAssignment a ps) + defectEnergy es ps a := by
  let z := meanAssignment a ps
  let boolZ := fun v => integerSpin (a v)
  rw [← integer_quadratic_bool]
  have locks : integerQuadratic (ps.map (fun p => uniformRow (lock es p) p)) boolZ =
      constant es ps + (ps.map (fun p => -2*lock es p*(difference a p)^2)).sum := by
    unfold integerQuadratic constant
    rw [← List.sum_map_add,List.map_map]
    apply congrArg List.sum
    apply List.map_congr_left
    intro p _
    simp only [Function.comp_def,uniform_term boolZ]
    exact lock_identity a p (lock es p)
  have blocks : integerQuadratic ((pairs ps).flatMap (fun pq =>
      blockRows (parallel es pq.1 pq.2) (crossed es pq.1 pq.2) pq.1 pq.2)) boolZ =
      integerQuadratic ((pairs ps).map (fun pq =>
        uniformRow (2*(parallel es pq.1 pq.2 + crossed es pq.1 pq.2)) (pq.1.1,pq.2.1))) z +
        ((pairs ps).map (fun pq => 2*bias es pq.1 pq.2*difference a pq.1*difference a pq.2)).sum := by
    rw [cost_flat]
    unfold integerQuadratic
    rw [List.map_map,← List.sum_map_add]
    apply congrArg List.sum
    apply List.map_congr_left
    intro p h
    have ⟨u,v⟩ := pair_members h
    simp only [Function.comp_def,uniform_term z]
    change integerQuadratic _ (fun v => integerSpin (a v)) = _
    rw [block_identity]
    unfold z bias
    rw [mean_on_pair nd a u,mean_on_pair nd a v]
  have mixed : integerQuadratic ((mixedLinks es ps).flatMap (fun pv =>
      mixedRows (TwoClasses.lookupWeight es pv.1.1 pv.2) pv.1 pv.2)) boolZ =
      integerQuadratic ((mixedLinks es ps).map (fun pv => uniformRow (2*TwoClasses.lookupWeight es pv.1.1 pv.2)
        (pv.1.1,pv.2))) z := by
    rw [cost_flat]
    unfold integerQuadratic
    rw [List.map_map]
    apply congrArg List.sum
    apply List.map_congr_left
    intro p h
    obtain ⟨u,hu,used⟩ := List.mem_flatMap.mp h
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp used
    have outside : v ∉ endpoints ps := by simpa [singletons] using (List.mem_filter.mp hv).2
    simp only [Function.comp_def,uniform_term z]
    change integerQuadratic _ (fun v => integerSpin (a v)) = _
    rw [mixed_identity]
    unfold z
    rw [mean_on_pair nd a hu,mean_on_single a outside]
  have alone : integerQuadratic (singletonRows es ps) boolZ = integerQuadratic (singletonRows es ps) z := by
    unfold integerQuadratic
    apply congrArg List.sum
    apply List.map_congr_left
    intro p h
    obtain ⟨u,v⟩ := Bool.and_eq_true_iff.mp (List.mem_filter.mp h).2
    have first : p.1.1 ∉ endpoints ps := by simpa using u
    have second : p.1.2 ∉ endpoints ps := by simpa using v
    unfold z
    rw [mean_on_single a first,mean_on_single a second]
  change integerQuadratic (template es ps) boolZ = constant es ps + integerQuadratic (compressed es ps) z + _
  simp only [template,compressed,quadratic_append,locks,blocks,mixed,alone,defectEnergy]
  ring

def liftTable (ps : List Key) : Table :=
  ps.flatMap (fun p => [(p.1,(p.1,false)),(p.2,(p.1,false))])

private theorem lift_lookup {ps : List Key} (nd : (endpoints ps).Nodup) {p : Key} (h : p ∈ ps)
    {x : Nat} (side : x = p.1 ∨ x = p.2) : lookup (liftTable ps) x = (p.1,false) := by
  have clean : ((liftTable ps).map Prod.fst).Nodup := by
    simpa only [liftTable,List.map_flatMap,List.map_cons,List.map_nil,endpoints] using nd
  have seen : (x,(p.1,false)) ∈ liftTable ps := by
    apply List.mem_flatMap.mpr
    refine ⟨p,h,?_⟩
    rcases side with rfl | rfl <;> simp
  simp [lookup,Recover.find_key (key := Prod.fst) clean seen]

private theorem lift_single {ps : List Key} {x : Nat} (a : Nat → Bool) (off : x ∉ endpoints ps) :
    expand (liftTable ps) a x = a x := by
  have keys : (liftTable ps).map Prod.fst = endpoints ps := by
    simp only [liftTable,List.map_flatMap,List.map_cons,List.map_nil,endpoints]
  have no : (liftTable ps).find? (fun r => r.1 == x) = none := by
    apply List.find?_eq_none.mpr
    intro r hr eq
    have hit : r.1 ∈ (liftTable ps).map Prod.fst := List.mem_map_of_mem hr
    exact off (keys ▸ (beq_iff_eq.mp eq ▸ hit))
  simp [expand,lookup,no]

private theorem lift_pair {ps : List Key} (nd : (endpoints ps).Nodup) (a : Nat → Bool)
    {p : Key} (used : p ∈ ps) :
    expand (liftTable ps) a p.1 = a p.1 ∧ expand (liftTable ps) a p.2 = a p.1 := by
  exact ⟨by simp [expand,lift_lookup nd used (.inl rfl)],
    by simp [expand,lift_lookup nd used (.inr rfl)]⟩

theorem lift_decomposition (es : List Coupling) {ps : List Key} (nd : (endpoints ps).Nodup)
    (a : Nat → Bool) :
    Iteration.evalInteger (template es ps) (expand (liftTable ps) a) =
      constant es ps + Iteration.evalInteger (compressed es ps) a := by
  let b := expand (liftTable ps) a
  have same {p : Key} (used : p ∈ ps) : b p.1 = a p.1 ∧ b p.2 = a p.1 := lift_pair nd a used
  have balance {p : Key} (used : p ∈ ps) : difference b p = 0 := by
    simp [difference,(same used).1,(same used).2]
  have zero : defectEnergy es ps b = 0 := by
    have left : (ps.map (fun p => -2*lock es p*(difference b p)^2)) = ps.map (fun _ => (0 : Int)) := by
      apply List.map_congr_left
      intro p hp
      simp [balance hp]
    have right : ((pairs ps).map (fun p => 2*bias es p.1 p.2*difference b p.1*difference b p.2)) =
        (pairs ps).map (fun _ => (0 : Int)) := by
      apply List.map_congr_left
      intro p hp
      simp [balance (pair_members hp).1]
    rw [defectEnergy,left,right]
    simp
  have first {p : Key} (h : p ∈ ps) : meanAssignment b ps p.1 = integerSpin (a p.1) := by
    rw [mean_on_pair nd b h]
    have eq := same h
    unfold average
    rw [eq.1,eq.2]
    cases a p.1 <;> rfl
  have alone {v : Nat} (off : v ∉ endpoints ps) : meanAssignment b ps v = integerSpin (a v) := by
    rw [mean_on_single b off]
    exact congrArg integerSpin (lift_single a off)
  have output : integerQuadratic (compressed es ps) (meanAssignment b ps) =
      integerQuadratic (compressed es ps) (fun v => integerSpin (a v)) := by
    simp only [compressed,quadratic_append]
    congr 1
    · congr 1
      · unfold integerQuadratic
        simp only [List.map_map,Function.comp_def]
        apply congrArg List.sum
        apply List.map_congr_left
        intro pq used
        simp only [uniform_term (meanAssignment b ps),uniform_term (fun v => integerSpin (a v)),
          first (pair_members used).1,first (pair_members used).2]
      · unfold integerQuadratic
        simp only [List.map_map,Function.comp_def]
        apply congrArg List.sum
        apply List.map_congr_left
        intro pv used
        obtain ⟨p,hp,found⟩ := List.mem_flatMap.mp used
        obtain ⟨v,hv,rfl⟩ := List.mem_map.mp found
        have outer : v ∉ endpoints ps := by simpa [singletons] using (List.mem_filter.mp hv).2
        simp only [uniform_term (meanAssignment b ps),uniform_term (fun v => integerSpin (a v)),
          first hp,alone outer]
    · unfold integerQuadratic
      apply congrArg List.sum
      apply List.map_congr_left
      intro r hr
      obtain ⟨u,v⟩ := Bool.and_eq_true_iff.mp (List.mem_filter.mp hr).2
      have h1 : r.1.1 ∉ endpoints ps := by simpa using u
      have h2 : r.1.2 ∉ endpoints ps := by simpa using v
      change r.2*meanAssignment b ps r.1.1*meanAssignment b ps r.1.2 = _
      rw [alone h1,alone h2]
  rw [show Iteration.evalInteger (template es ps) (expand (liftTable ps) a) =
      constant es ps + integerQuadratic (compressed es ps) (meanAssignment b ps) + defectEnergy es ps b from
    template_decomposition es nd b,output,integer_quadratic_bool,zero,add_zero]

#print axioms template_decomposition
#print axioms lift_decomposition

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair
