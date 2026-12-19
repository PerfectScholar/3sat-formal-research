import ResidualColourNeighbourhoodBoundaryNAEWeightedFusion

namespace CanonicalResidual.NAE.LowOccurrence.Weighted

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 5000000
set_option maxRecDepth 18000

def zeroize (r : WeightedRow) : WeightedRow :=
  if r.1.length < 2 then ([],r.2) else r

def canonicalRow (r : WeightedRow) : WeightedFormula :=
  (cleanWeighted r).map zeroize

def canonical (f : WeightedFormula) : WeightedFormula := f.flatMap canonicalRow

def Good (f : WeightedFormula) : Prop :=
  ∀ r∈f, (r.1.map Prod.fst).Nodup ∧ (r.1=[] ∨ 2≤r.1.length) ∧ 0≤r.2

def hits (f : WeightedFormula) (v : Nat) : WeightedFormula :=
  f.filter (fun r=>carries v r.1)

def rest (f : WeightedFormula) (v : Nat) : WeightedFormula :=
  f.filter (fun r=> !carries v r.1)

def degree (f : WeightedFormula) (v : Nat) : Nat := (hits f v).length

def names (f : WeightedFormula) : List Nat :=
  CNF.vars (f.map Prod.fst)

def Eligible (f : WeightedFormula) (v : Nat) : Bool :=
  decide (0<degree f v ∧ degree f v≤2)

def pivot (f : WeightedFormula) : Nat :=
  (f |> names |>.filter (Eligible f)).headD 0

def reduceAt (f : WeightedFormula) (v : Nat) : WeightedFormula :=
  match hits f v with
  | [_] => rest f v
  | [r,s] => canonicalRow (fuseWeighted v r s) ++ rest f v
  | _ => f

def step (f : WeightedFormula) : WeightedFormula := reduceAt f (pivot f)

def run (f : WeightedFormula) : WeightedFormula :=
  step^[f.length] (canonical f)

def allConstant (f : WeightedFormula) : Bool :=
  f.all (fun r=>r.1.isEmpty)

def debit (f : WeightedFormula) : Int :=
  ((f.filter (fun r=>r.1.isEmpty)).map Prod.snd).sum

def valid (f : WeightedFormula) : Bool := f.all (fun r=>decide (0≤r.2))

def solve (f : WeightedFormula) (t : Int) : Option Bool :=
  if valid f then
    let out := run f
    if allConstant out then some (decide (debit out≤t))
    else if t<debit out then some false else none
  else none

theorem zeroize_penalty (r : WeightedRow) (a : Nat→Bool) :
    penalty (zeroize r).2 (zeroize r).1 a=penalty r.2 r.1 a := by
  unfold zeroize
  split
  · rename_i small
    rcases r with ⟨row,w⟩
    rcases row with _ | ⟨l,_ | ⟨q,qs⟩⟩
    · rfl
    · rcases l with ⟨x,s⟩
      cases s <;> cases h : a x <;> simp [penalty,Clause.eval_cons,Clause.eval_nil,Literal.eval,h]
    · simp at small
  · rfl

theorem canonical_row_cost (r : WeightedRow) (a : Nat→Bool) :
    cost (canonicalRow r) a=penalty r.2 r.1 a := by
  rw [canonicalRow,←clean_weighted_cost r a]
  unfold cost
  rw [List.map_map]
  congr 1
  exact List.map_congr_left (fun q _=>zeroize_penalty q a)

theorem canonical_cost (f : WeightedFormula) (a : Nat→Bool) :
    cost (canonical f) a=cost f a := by
  induction f with
  | nil => rfl
  | cons r rs ih =>
    change cost (canonicalRow r ++ canonical rs) a=penalty r.2 r.1 a+cost rs a
    rw [weighted_cost_append,canonical_row_cost,ih]

theorem canonical_row_good (r : WeightedRow) (nn : 0≤r.2) : Good (canonicalRow r) := by
  intro q qm
  obtain ⟨j,jm,rfl⟩ := List.mem_map.mp qm
  obtain ⟨row,rm,rfl⟩ := List.mem_map.mp jm
  have shape := clean_distinct r.1 row rm
  unfold zeroize
  split
  · simp [nn]
  · exact ⟨shape,Or.inr (by omega),nn⟩

theorem canonical_good (f : WeightedFormula) (nn : ∀ r∈f,0≤r.2) : Good (canonical f) := by
  intro q qm
  obtain ⟨r,rm,h⟩ := List.mem_flatMap.mp qm
  exact canonical_row_good r (nn r rm) q h

theorem canonical_row_length (r : WeightedRow) : (canonicalRow r).length≤1 := by
  unfold canonicalRow cleanWeighted clean
  split <;> simp

theorem canonical_length (f : WeightedFormula) : (canonical f).length≤f.length := by
  induction f with
  | nil => simp [canonical]
  | cons r rs ih =>
    change (canonicalRow r ++ canonical rs).length≤rs.length+1
    rw [List.length_append]
    have h := canonical_row_length r
    omega

theorem mem_hits {f : WeightedFormula} {v : Nat} {r : WeightedRow} :
    r∈hits f v↔r∈f ∧ carries v r.1=true := by simp [hits]

theorem mem_rest {f : WeightedFormula} {v : Nat} {r : WeightedRow} :
    r∈rest f v↔r∈f ∧ carries v r.1=false := by simp [rest]

theorem partition_perm (f : WeightedFormula) (v : Nat) :
    (hits f v++rest f v).Perm f :=
  List.filter_append_perm _ _

theorem degree_add_rest (f : WeightedFormula) (v : Nat) :
    degree f v+(rest f v).length=f.length := by
  have h := (partition_perm f v).length_eq
  simpa [degree] using h

theorem cost_perm {f g : WeightedFormula} (h : f.Perm g) (a : Nat→Bool) :
    cost f a=cost g a := by
  exact (h.map _).sum_eq

theorem good_hit_wide {f : WeightedFormula} {v : Nat} {r : WeightedRow}
    (g : Good f) (h : r∈hits f v) : 2≤r.1.length := by
  obtain ⟨mem,hit⟩ := mem_hits.mp h
  rcases (g r mem).2.1 with empty | wide
  · simp [empty,carries] at hit
  · exact wide

theorem reduce_exact (f : WeightedFormula) (v : Nat) (t : Int) (g : Good f) :
    FeasibleAt (reduceAt f v) t↔FeasibleAt f t := by
  have order := partition_perm f v
  have off : ∀ q∈rest f v,carries v q.1=false := fun q h=>(mem_rest.mp h).2
  have perm : FeasibleAt (hits f v++rest f v) t↔FeasibleAt f t := by
    constructor <;> rintro ⟨a,h⟩ <;> exact ⟨a,by simpa only [cost_perm order a] using h⟩
  unfold reduceAt
  cases h : hits f v with
  | nil => rfl
  | cons r rs =>
    have rh : r∈hits f v := by simp [h]
    obtain ⟨rm,hit⟩ := mem_hits.mp rh
    have rg := g r rm
    have rwid := good_hit_wide g rh
    cases rs with
    | nil =>
      exact (weighted_single_context_exact r (rest f v) v t rg.1 hit rwid rg.2.2 off).symm.trans
        (by simpa [h] using perm)
    | cons s ss =>
      cases ss with
      | nil =>
        have sh : s∈hits f v := by simp [h]
        obtain ⟨sm,shit⟩ := mem_hits.mp sh
        have sg := g s sm
        have swid := good_hit_wide g sh
        have exactFusion := weighted_fusion_context_exact r s (rest f v) v t rg.1 sg.1 hit shit
          rwid swid rg.2.2 sg.2.2 off
        have eq : FeasibleAt (canonicalRow (fuseWeighted v r s)++rest f v) t↔
            FeasibleAt (cleanWeighted (fuseWeighted v r s)++rest f v) t := by
          constructor <;> rintro ⟨a,paid⟩ <;> refine ⟨a,?_⟩ <;>
            simpa only [weighted_cost_append,canonical_row_cost,clean_weighted_cost] using paid
        exact eq.trans (exactFusion.symm.trans (by simpa [h] using perm))
      | cons q qs => rfl

theorem reduce_good (f : WeightedFormula) (v : Nat) (g : Good f) :
    Good (reduceAt f v) := by
  have exterior : Good (rest f v) := fun r h=>g r (mem_rest.mp h).1
  unfold reduceAt
  cases h : hits f v with
  | nil => exact g
  | cons r rs =>
    cases rs with
    | nil => exact exterior
    | cons s ss =>
      cases ss with
      | nil =>
        have rn := (g r (mem_hits.mp (show r∈hits f v by simp [h])).1).2.2
        have sn := (g s (mem_hits.mp (show s∈hits f v by simp [h])).1).2.2
        have nn : 0≤(fuseWeighted v r s).2 := by simp [fuseWeighted,rn,sn]
        intro q qm
        rcases List.mem_append.mp qm with hm | hm
        · exact canonical_row_good _ nn q hm
        · exact exterior q hm
      | cons q qs => exact g

theorem reduce_length (f : WeightedFormula) (v : Nat) :
    (reduceAt f v).length≤f.length := by
  have sizes := degree_add_rest f v
  unfold reduceAt
  cases h : hits f v with
  | nil => exact le_rfl
  | cons r rs =>
    cases rs with
    | nil => simp only []; simp [degree,h] at sizes; omega
    | cons s ss =>
      cases ss with
      | nil =>
        simp [degree,h] at sizes
        have bound := canonical_row_length (fuseWeighted v r s)
        rw [List.length_append]
        omega
      | cons q qs => exact le_rfl

theorem reduce_strict (f : WeightedFormula) (v : Nat) (eligible : Eligible f v=true) :
    (reduceAt f v).length<f.length := by
  have sizes := degree_add_rest f v
  have bound : 0<degree f v ∧ degree f v≤2 := of_decide_eq_true eligible
  unfold reduceAt
  cases h : hits f v with
  | nil => simp [degree,h] at bound
  | cons r rs =>
    cases rs with
    | nil => simp only []; simp [degree,h] at sizes; omega
    | cons s ss =>
      cases ss with
      | nil =>
        simp [degree,h] at sizes
        have rowBound := canonical_row_length (fuseWeighted v r s)
        rw [List.length_append]
        omega
      | cons q qs =>
        simp [degree,h] at bound

theorem canonical_row_names {r q : WeightedRow} {v : Nat}
    (hm : q∈canonicalRow r) (hit : carries v q.1=true) : carries v r.1=true := by
  obtain ⟨j,jm,rfl⟩ := List.mem_map.mp hm
  obtain ⟨row,rm,rfl⟩ := List.mem_map.mp jm
  unfold zeroize at hit
  split at hit
  · simp [carries] at hit
  · obtain ⟨l,lm,e⟩ := carries_exact.mp hit
    unfold clean at rm
    split at rm
    · simp at rm
    · obtain rfl := List.mem_singleton.mp rm
      exact carries_exact.mpr ⟨l,List.mem_dedup.mp lm,e⟩

theorem fused_name {r s : WeightedRow} {u v : Nat}
    (hit : carries u (fuseWeighted v r s).1=true) :
    carries u r.1=true ∨ carries u s.1=true := by
  obtain ⟨l,lm,e⟩ := carries_exact.mp hit
  change l∈tailAt v r.1 ++ (if signAt v r.1==signAt v s.1 then (tailAt v s.1).map opposite else tailAt v s.1) at lm
  rcases List.mem_append.mp lm with hm | hm
  · exact Or.inl (carries_exact.mpr ⟨l,(List.mem_filter.mp hm).1,e⟩)
  · apply Or.inr
    split at hm
    · obtain ⟨q,qm,rfl⟩ := List.mem_map.mp hm
      exact carries_exact.mpr ⟨q,(List.mem_filter.mp qm).1,e⟩
    · exact carries_exact.mpr ⟨l,(List.mem_filter.mp hm).1,e⟩

private theorem degree_append (f g : WeightedFormula) (v : Nat) :
    degree (f++g) v=degree f v+degree g v := by simp [degree,hits,List.filter_append]

private theorem degree_perm {f g : WeightedFormula} (p : f.Perm g) (v : Nat) :
    degree f v=degree g v := (p.filter (fun r : WeightedRow=>carries v r.1)).length_eq

theorem canonical_row_degree (r : WeightedRow) (u : Nat) :
    degree (canonicalRow r) u≤degree [r] u := by
  have bound := (List.length_filter_le (p:=fun r : WeightedRow=>carries u r.1) (canonicalRow r)).trans
    (canonical_row_length r)
  cases h : carries u r.1
  · have hz : hits (canonicalRow r) u=[] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro q qm
      have e := canonical_row_names (mem_hits.mp qm).1 (mem_hits.mp qm).2
      simp [h] at e
    change (hits (canonicalRow r) u).length ≤ (hits [r] u).length
    rw [hz]
    exact Nat.zero_le _
  · simpa [degree,hits,h] using bound

theorem canonical_degree (f : WeightedFormula) (u : Nat) :
    degree (canonical f) u≤degree f u := by
  induction f with
  | nil => exact le_rfl
  | cons r rs ih =>
    change degree (canonicalRow r++canonical rs) u≤degree ([r]++rs) u
    rw [degree_append,degree_append]
    have h := canonical_row_degree r u
    omega

theorem fused_degree (r s : WeightedRow) (v u : Nat) :
    degree (canonicalRow (fuseWeighted v r s)) u≤degree [r,s] u := by
  have h := canonical_row_degree (fuseWeighted v r s) u
  by_cases hit : carries u (fuseWeighted v r s).1=true
  · rcases fused_name hit with rh | sh
    · cases q : carries u s.1 <;> simp [degree,hits,hit,rh,q] at h ⊢ <;> omega
    · cases q : carries u r.1 <;> simp [degree,hits,hit,sh,q] at h ⊢ <;> omega
  · have e : carries u (fuseWeighted v r s).1=false := Bool.eq_false_iff.mpr hit
    have z : degree [fuseWeighted v r s] u=0 := by simp [degree,hits,e]
    omega

theorem reduce_degree (f : WeightedFormula) (v u : Nat) :
    degree (reduceAt f v) u≤degree f u := by
  have p := degree_perm (partition_perm f v) u
  rw [degree_append] at p
  unfold reduceAt
  cases h : hits f v with
  | nil => exact le_rfl
  | cons r rs =>
    cases rs with
    | nil => change degree (rest f v) u ≤ degree f u; rw [h] at p; omega
    | cons s ss =>
      cases ss with
      | nil =>
        rw [degree_append]
        have bound := fused_degree r s v u
        rw [h] at p
        omega
      | cons q qs => exact le_rfl

theorem names_hit {f : WeightedFormula} {v : Nat} (h : v∈names f) :
    0<degree f v := by
  obtain ⟨r,rm,l,lm,e⟩ : ∃ r∈f,∃ l∈r.1,l.1=v := by
    unfold names CNF.vars at h
    simp only [List.mem_map,List.mem_flatten] at h
    obtain ⟨l,⟨row,⟨r,rm,rfl⟩,lm⟩,e⟩ := h
    exact ⟨r,rm,l,lm,e⟩
  have hm : r∈hits f v := mem_hits.mpr ⟨rm,carries_exact.mpr ⟨l,lm,e⟩⟩
  exact List.length_pos_of_mem hm

theorem all_constant_iff (f : WeightedFormula) :
    allConstant f=true↔∀ r∈f,r.1=[] := by simp [allConstant,List.all_eq_true]

theorem nonconstant_names (f : WeightedFormula) (h : allConstant f≠true) :
    ∃ v,v∈names f := by
  obtain ⟨r,rm,ne⟩ : ∃ r∈f,r.1≠[] := by
    by_contra no
    apply h
    apply (all_constant_iff f).mpr
    intro r rm
    by_contra neq
    exact no ⟨r,rm,neq⟩
  obtain ⟨l,lm⟩ := List.exists_mem_of_ne_nil _ ne
  refine ⟨l.1,?_⟩
  unfold names CNF.vars
  simp only [List.mem_map,List.mem_flatten]
  exact ⟨l,⟨r.1,⟨r,rm,rfl⟩,lm⟩,rfl⟩

theorem step_strict (f : WeightedFormula) (bounded : ∀ v,degree f v≤2)
    (h : allConstant f≠true) : (step f).length<f.length := by
  obtain ⟨v,vm⟩ := nonconstant_names f h
  have positive := names_hit vm
  have good : Eligible f v=true := decide_eq_true ⟨positive,bounded v⟩
  have mem : v∈(names f).filter (Eligible f) := List.mem_filter.mpr ⟨vm,good⟩
  have pm : pivot f∈(names f).filter (Eligible f) := by
    unfold pivot
    cases e : (names f).filter (Eligible f) with
    | nil => simp [e] at mem
    | cons x xs => simp
  exact reduce_strict f _ (List.mem_filter.mp pm).2

theorem step_constant (f : WeightedFormula) (h : allConstant f=true) : step f=f := by
  have empty : hits f (pivot f)=[] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro r hm
    obtain ⟨rm,hit⟩ := mem_hits.mp hm
    have e := (all_constant_iff f).mp h r rm
    simp [carries,e] at hit
  simp [step,reduceAt,empty]

theorem iterate_good (f : WeightedFormula) (g : Good f) (i : Nat) :
    Good (step^[i] f) := by
  induction i with
  | zero => exact g
  | succ i ih => simpa [Function.iterate_succ_apply',step] using reduce_good _ (pivot (step^[i] f)) ih

theorem iterate_exact (f : WeightedFormula) (g : Good f) (i : Nat) (t : Int) :
    FeasibleAt (step^[i] f) t↔FeasibleAt f t := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact (reduce_exact _ _ t (iterate_good f g i)).trans ih

theorem iterate_complete (f : WeightedFormula) (bounded : ∀ v,degree f v≤2)
    (i : Nat) (fuel : f.length ≤ i) : allConstant (step^[i] f)=true := by
  induction i generalizing f with
  | zero =>
    have empty : f=[] := List.length_eq_zero_iff.mp (by omega)
    simp [empty,allConstant]
  | succ i ih =>
    rw [Function.iterate_succ_apply]
    by_cases h : allConstant f=true
    · rw [step_constant f h]
      have stable : ∀ n,step^[n] f=f := by
        intro n
        induction n with
        | zero => rfl
        | succ n ind => rw [Function.iterate_succ_apply',ind,step_constant f h]
      rw [stable]
      exact h
    · have strict := step_strict f bounded h
      exact ih (step f) (fun v=>(reduce_degree f _ v).trans (bounded v)) (by omega)

theorem run_good (f : WeightedFormula) (nn : ∀ r∈f,0≤r.2) : Good (run f) :=
  iterate_good _ (canonical_good f nn) _

theorem run_exact (f : WeightedFormula) (t : Int) (nn : ∀ r∈f,0≤r.2) :
    FeasibleAt (run f) t↔FeasibleAt f t := by
  refine (iterate_exact _ (canonical_good f nn) _ t).trans ?_
  constructor <;> rintro ⟨a,paid⟩ <;> exact ⟨a,by simpa only [canonical_cost] using paid⟩

theorem run_complete (f : WeightedFormula) (bounded : ∀ v,degree f v≤2) :
    allConstant (run f)=true :=
  iterate_complete _ (fun v=>(canonical_degree f v).trans (bounded v)) _ (canonical_length f)

theorem debit_lower (f : WeightedFormula) (g : Good f) (a : Nat→Bool) :
    debit f≤cost f a := by
  induction f with
  | nil => exact le_rfl
  | cons r rs ih =>
    have nn := (g r List.mem_cons_self).2.2
    have bound := penalty_nonnegative nn r.1 a
    have low := ih (fun q qm=>g q (List.mem_cons_of_mem _ qm))
    by_cases h : r.1=[]
    · have e : penalty r.2 r.1 a=r.2 := by simp [h,penalty,Clause.eval_nil]
      change _ ≤ penalty r.2 r.1 a+cost rs a
      rw [e]
      have d : debit (r::rs)=r.2+debit rs := by simp [debit,h]
      change debit (r::rs) ≤ _
      rw [d]
      omega
    · have d : debit (r::rs)=debit rs := by simp [debit,h]
      change debit (r::rs) ≤ penalty r.2 r.1 a+cost rs a
      rw [d]
      omega

theorem debit_constant (f : WeightedFormula) (h : allConstant f=true) (a : Nat→Bool) :
    debit f=cost f a := by
  induction f with
  | nil => rfl
  | cons r rs ih =>
    have e := (all_constant_iff _).mp h r List.mem_cons_self
    have tail := (all_constant_iff rs).mpr (fun q qm=>(all_constant_iff _).mp h q (List.mem_cons_of_mem _ qm))
    have eq := ih tail
    simp [debit,cost,e,penalty,Clause.eval_nil] at eq ⊢
    exact eq

theorem solve_exact (f : WeightedFormula) (t : Int) (b : Bool) (h : solve f t=some b) :
    (b=true↔FeasibleAt f t) := by
  unfold solve at h
  split at h
  · rename_i good
    have nn : ∀ r∈f,0≤r.2 := by simpa [valid,List.all_eq_true] using good
    have exactRun := run_exact f t nn
    dsimp only at h
    split at h
    · rename_i constant
      obtain rfl := Option.some.inj h
      rw [decide_eq_true_eq,←exactRun]
      constructor
      · intro bound
        exact ⟨fun _=>false,by simpa only [←debit_constant _ constant] using bound⟩
      · rintro ⟨a,paid⟩
        simpa only [debit_constant _ constant a] using paid
    · split at h
      · rename_i exceeds
        obtain rfl := Option.some.inj h
        simp only [Bool.false_eq_true, false_iff]
        intro yes
        obtain ⟨a,paid⟩ := exactRun.mpr yes
        have low := debit_lower (run f) (run_good f nn) a
        omega
      · contradiction
  · contradiction

theorem solve_complete (f : WeightedFormula) (t : Int)
    (nn : ∀ r∈f,0≤r.2) (bounded : ∀ v,degree f v≤2) :
    ∃ b,solve f t=some b := by
  have ok : valid f=true := by simpa [valid,List.all_eq_true] using nn
  exact ⟨decide (debit (run f)≤t),by simp [solve,ok,run_complete f bounded]⟩

theorem weighted_cycle_decisions :
    solve [binaryCycleFirst,binaryCycleSecond,binaryCycleThird] 0=some false ∧
    solve [binaryCycleFirst,binaryCycleSecond,binaryCycleThird] 1=some true := by decide +kernel

#print axioms canonical_cost
#print axioms canonical_degree
#print axioms reduce_exact
#print axioms reduce_degree
#print axioms run_exact
#print axioms run_complete
#print axioms solve_exact
#print axioms solve_complete
#print axioms weighted_cycle_decisions

end CanonicalResidual.NAE.LowOccurrence.Weighted

