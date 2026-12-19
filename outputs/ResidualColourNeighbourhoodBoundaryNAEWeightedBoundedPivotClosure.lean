import ResidualColourNeighbourhoodBoundaryNAEWeightedGeneralPivotNative

namespace CanonicalResidual.NAE.LowOccurrence.Weighted.Triple.Nonnegative.Relative.General.Bounded

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Closure (start_good start_names start_weight start_length prepare_names prepare_weight
  prepare_good prepare_length names_iff degree_name)

set_option maxHeartbeats 5000000
set_option maxRecDepth 18000

variable (k : Nat)

/-- Retain the small-degree construction when its more compact summary is available. -/
def rawAt (f : WeightedFormula) (v : Nat) : Option WeightedFormula :=
  if degree f v≤k then
    if degree f v≤3 then Closure.rawAt f v else projectedAt k f v
  else none

theorem raw_exists (f : WeightedFormula) (v : Nat) (h : 0<degree f v ∧ degree f v≤k) :
    ∃ out,rawAt k f v=some out := by
  by_cases small : degree f v≤3
  · obtain ⟨out,hit⟩ := Closure.raw_exists f v ⟨h.1,small⟩
    exact ⟨out,by simp [rawAt,h.2,small,hit]⟩
  · refine ⟨summaryWithin k (anchorOf (orientedArms f v)) (orientedArms f v)++rest f v,?_⟩
    simp [rawAt,h,small,projectedAt]

theorem raw_eligible (f out : WeightedFormula) (v : Nat) (hit : rawAt k f v=some out) :
    0<degree f v ∧ degree f v≤k := by
  unfold rawAt at hit
  split at hit
  · rename_i bound
    split at hit
    · exact ⟨(Closure.raw_eligible f out v hit).1,bound⟩
    · exact ⟨(projected_data k f out v hit).1,bound⟩
  · contradiction

theorem raw_exact (f out : WeightedFormula) (v : Nat) (budget : Int) (g : Good f)
    (hit : rawAt k f v=some out) : FeasibleAt f budget↔FeasibleAt out budget := by
  unfold rawAt at hit
  split at hit
  · split at hit
    · exact Closure.raw_exact f out v budget g hit
    · exact projected_exact k f out v budget g hit
  · contradiction

theorem raw_off (f out : WeightedFormula) (v x : Nat) (g : Good f)
    (hit : rawAt k f v=some out) (off : x=v ∨ ¬x∈names f) :
    ∀ q∈out,carries x q.1=false := by
  unfold rawAt at hit
  split at hit
  · split at hit
    · exact Closure.raw_off f out v x hit off
    · exact projected_off k f out v x g hit off
  · contradiction

theorem raw_weight (f out : WeightedFormula) (v : Nat) (g : Good f) (hit : rawAt k f v=some out)
    (K : Int) (kn : 0≤K) (upper : ∀ r∈f,r.2≤K) :
    ∀ q∈out,0≤q.2 ∧ q.2≤((k:Int)+1)*K := by
  unfold rawAt at hit
  split at hit
  · split at hit
    · intro q qm
      have h := Closure.raw_weight f out v g hit K upper q qm
      have mul := mul_nonneg (Int.natCast_nonneg k) kn
      rw [add_mul,one_mul]
      omega
    · exact projected_weight k f out v g hit K kn upper
  · contradiction

def growth (k d : Nat) : Nat := 3+3*d+(2*d+1)^k

theorem raw_length (f out : WeightedFormula) (v d : Nat) (hit : rawAt k f v=some out)
    (width : ∀ r∈f,r.1.length≤d) : out.length≤f.length+growth k d := by
  unfold rawAt at hit
  split at hit
  · split at hit
    · have h := Closure.raw_length f out v d hit width
      unfold growth
      omega
    · have h := projected_length k f out v d hit width
      unfold growth
      omega
  · contradiction

def candidates (f : WeightedFormula) : List Nat :=
  (names f).filter (fun v=>decide (0<degree f v ∧ degree f v≤k))

def tick (f : WeightedFormula) : WeightedFormula :=
  match rawAt k f ((candidates k f).headD 0) with
  | some g => prepare g
  | none => f

def core (f : WeightedFormula) : WeightedFormula :=
  (tick k)^[(names f).length] (Closure.start f)

theorem candidates_empty_stable (f : WeightedFormula) (h : candidates k f=[]) : tick k f=f := by
  unfold tick
  cases e : rawAt k f ((candidates k f).headD 0) with
  | none => rfl
  | some out =>
    have hq := raw_eligible k f out _ e
    have mem : (candidates k f).headD 0∈candidates k f := List.mem_filter.mpr
      ⟨degree_name f _ hq.1,decide_eq_true hq⟩
    simp [h] at mem

theorem tick_exact (f : WeightedFormula) (g : Good f) (budget : Int) :
    FeasibleAt (tick k f) budget↔FeasibleAt f budget := by
  unfold tick
  cases h : rawAt k f ((candidates k f).headD 0) with
  | none => rfl
  | some out => exact (prepare_exact out budget).trans (raw_exact k f out _ budget g h).symm

theorem tick_good (f : WeightedFormula) (g : Good f) : Good (tick k f) := by
  let K := (f.map Prod.snd).sum
  have nonneg : ∀ w∈f.map Prod.snd,0≤w := by
    intro w wm
    obtain ⟨r,rm,rfl⟩ := List.mem_map.mp wm
    exact (g r rm).2.2
  have kn : 0≤K := List.sum_nonneg nonneg
  have upper : ∀ r∈f,r.2≤K := by
    intro r rm
    exact List.single_le_sum nonneg r.2 (List.mem_map_of_mem rm)
  unfold tick
  cases h : rawAt k f ((candidates k f).headD 0) with
  | none => exact g
  | some out => exact prepare_good out (fun r rm=>(raw_weight k f out _ g h K kn upper r rm).1)

theorem tick_names (f : WeightedFormula) (g : Good f) (x : Nat) (h : x∈names (tick k f)) : x∈names f := by
  unfold tick at h
  cases e : rawAt k f ((candidates k f).headD 0) with
  | none => simpa only [e] using h
  | some out =>
    simp only [e] at h
    obtain ⟨r,rm,hit⟩ := (names_iff _ _).mp (prepare_names out x h)
    by_contra no
    exact Bool.false_ne_true ((raw_off k f out _ x g e (Or.inr no) r rm).symm.trans hit)

theorem tick_shrinks_names (f : WeightedFormula) (g : Good f) (nonempty : candidates k f≠[]) :
    (names (tick k f)).dedup.length < (names f).dedup.length := by
  let v := (candidates k f).headD 0
  have vm : v∈candidates k f := by
    unfold v
    cases h : candidates k f with
    | nil => contradiction
    | cons x xs => simp
  have ⟨member,eligible⟩ := List.mem_filter.mp vm
  obtain ⟨out,found⟩ := raw_exists k f v (of_decide_eq_true eligible)
  have removed : v∉names (tick k f) := by
    intro h
    have e : tick k f=prepare out := by
      unfold tick
      change (match rawAt k f v with | some g=>prepare g | none=>f)=_
      rw [found]
    rw [e] at h
    obtain ⟨q,qm,hit⟩ := (names_iff _ _).mp (prepare_names out v h)
    exact Bool.false_ne_true ((raw_off k f out v v g found (Or.inl rfl) q qm).symm.trans hit)
  have sub : (names (tick k f)).dedup⊆(names f).dedup.erase v := by
    intro x xm
    have here := List.mem_dedup.mp xm
    have ne : x≠v := fun eq=>removed (eq ▸ here)
    exact (List.mem_erase_of_ne ne).mpr (List.mem_dedup.mpr (tick_names k f g x here))
  have len := (List.nodup_dedup _).length_le_of_subset sub
  have vm' := List.mem_dedup.mpr member
  have pos := List.length_pos_of_mem vm'
  rw [List.length_erase_of_mem vm'] at len
  omega

theorem iterate_fixed (f : WeightedFormula) (g : Good f) (i : Nat) (fuel : (names f).dedup.length ≤ i) :
    candidates k ((tick k)^[i] f)=[] := by
  induction i generalizing f with
  | zero =>
    have h : (names f).dedup=[] := List.length_eq_zero_iff.mp (by omega)
    have empty : names f=[] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro v vm
      have m := List.mem_dedup.mpr vm
      simp [h] at m
    simp [candidates,empty]
  | succ i ih =>
    rw [Function.iterate_succ_apply]
    by_cases h : candidates k f=[]
    · rw [candidates_empty_stable k f h]
      have stable (j : Nat) : (tick k)^[j] f=f := by
        induction j with
        | zero => rfl
        | succ j ind => rw [Function.iterate_succ_apply',ind,candidates_empty_stable k f h]
      rw [stable]
      exact h
    · exact ih (tick k f) (tick_good k f g) (by have strict := tick_shrinks_names k f g h; omega)

theorem core_fixed (f : WeightedFormula) : candidates k (core k f)=[] := by
  apply iterate_fixed k _ (start_good f)
  have sub : (names (Closure.start f)).dedup⊆(names f).dedup :=
    fun v vm=>List.mem_dedup.mpr (start_names f v (List.mem_dedup.mp vm))
  exact ((List.nodup_dedup _).length_le_of_subset sub).trans (List.dedup_sublist _).length_le

theorem tick_weight (f : WeightedFormula) (g : Good f) (K : Int) (kn : 0≤K) (upper : ∀ r∈f,r.2≤K) :
    ∀ q∈tick k f,q.2≤((k:Int)+1)*K := by
  intro q qm
  unfold tick at qm
  cases e : rawAt k f ((candidates k f).headD 0) with
  | none =>
    have h := upper q (by simpa only [e] using qm)
    have mul := mul_nonneg (Int.natCast_nonneg k) kn
    rw [add_mul,one_mul]
    omega
  | some out =>
    simp only [e] at qm
    obtain ⟨r,rm,eq⟩ := prepare_weight out q qm
    rw [eq]
    exact (raw_weight k f out _ g e K kn upper r rm).2

theorem tick_length (f : WeightedFormula) (d : Nat) (width : ∀ r∈f,r.1.length≤d) :
    (tick k f).length≤f.length+growth k d := by
  unfold tick
  cases e : rawAt k f ((candidates k f).headD 0) with
  | none => exact Nat.le_add_right ..
  | some out => exact (prepare_length out).trans (raw_length k f out _ d e width)

theorem rounds_good (f : WeightedFormula) (i : Nat) : Good ((tick k)^[i] (Closure.start f)) := by
  induction i with
  | zero => exact start_good f
  | succ i ih => simpa only [Function.iterate_succ_apply'] using tick_good k _ ih

theorem rounds_names (f : WeightedFormula) (i : Nat) (v : Nat) (h : v∈names ((tick k)^[i] (Closure.start f))) :
    v∈names f := by
  induction i with
  | zero => exact start_names f v h
  | succ i ih =>
    rw [Function.iterate_succ_apply'] at h
    exact ih (tick_names k _ (rounds_good k f i) v h)

theorem row_width (f : WeightedFormula) (i : Nat) (q : WeightedRow)
    (qm : q∈(tick k)^[i] (Closure.start f)) : q.1.length≤(names f).length := by
  have nd := (rounds_good k f i q qm).1
  have subset : q.1.map Prod.fst⊆names f := by
    intro v vm
    obtain ⟨l,lm,e⟩ := List.mem_map.mp vm
    have hit := carries_exact.mpr ⟨l,lm,e⟩
    exact rounds_names k f i v ((names_iff _ _).mpr ⟨q,qm,hit⟩)
  simpa only [List.length_map] using nd.length_le_of_subset subset

theorem rounds_length (f : WeightedFormula) (i : Nat) :
    ((tick k)^[i] (Closure.start f)).length≤f.length+i*growth k (names f).length := by
  induction i with
  | zero => simpa using start_length f
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    have step := tick_length k _ (names f).length (row_width k f i)
    exact step.trans (by
      calc
        _ ≤ (f.length+i*growth k (names f).length)+growth k (names f).length := Nat.add_le_add_right ih _
        _ = _ := by rw [Nat.add_mul,Nat.one_mul,Nat.add_assoc])

theorem rounds_weight (f : WeightedFormula) (i : Nat) (K : Int) (kn : 0≤K) (upper : ∀ r∈f,r.2≤K) :
    ∀ q∈(tick k)^[i] (Closure.start f),q.2≤((k:Int)+1)^i*K := by
  induction i with
  | zero => simpa using start_weight f K upper
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    have bound : 0≤((k:Int)+1)^i*K :=
      mul_nonneg (pow_nonneg (by positivity) _) kn
    intro q qm
    have h := tick_weight k _ (rounds_good k f i) _ bound ih q qm
    rw [pow_succ]
    convert h using 1; ring

theorem core_exact (f : WeightedFormula) (budget : Int) (ok : valid f=true) :
    FeasibleAt (core k f) budget↔FeasibleAt f budget := by
  have eq (i : Nat) : FeasibleAt ((tick k)^[i] (Closure.start f)) budget↔FeasibleAt (Closure.start f) budget := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      exact (tick_exact k _ (rounds_good k f i) budget).trans ih
  exact (eq _).trans (by simp only [Closure.start,ok,ite_true]; exact prepare_exact f budget)

def solveBounded (f : WeightedFormula) (t : Int) : Option Bool :=
  if valid f then solve (core k f) t else none

theorem solve_bounded_exact (f : WeightedFormula) (t : Int) (b : Bool) (hit : solveBounded k f t=some b) :
    b=true↔FeasibleAt f t := by
  by_cases h : valid f=true
  · have found : solve (core k f) t=some b := by simpa [solveBounded,h] using hit
    exact (solve_exact _ _ _ found).trans (core_exact k f t h)
  · simp [solveBounded,h] at hit

theorem core_live_degree (f : WeightedFormula) (v : Nat) (live : 0<degree (core k f) v) :
    k+1≤degree (core k f) v := by
  by_contra no
  have fit : degree (core k f) v≤k := by omega
  have mem : v∈candidates k (core k f) := List.mem_filter.mpr
    ⟨degree_name _ _ live,decide_eq_true ⟨live,fit⟩⟩
  rw [core_fixed k f] at mem
  simp at mem

theorem pending_high_degree (f : WeightedFormula) (t : Int) (ok : valid f=true)
    (pending : solveBounded k f t=none) :
    ∃ v,0<degree (core k f) v ∧ k+1≤degree (core k f) v := by
  have good : Good (core k f) := rounds_good k f _
  by_contra no
  have d : ∀ v,degree (core k f) v≤2 := by
    intro v
    by_cases live : 0<degree (core k f) v
    · exact (no ⟨v,live,core_live_degree k f v live⟩).elim
    · omega
  obtain ⟨b,h⟩ := solve_complete (core k f) t (fun r rm=>(good r rm).2.2) d
  simp [solveBounded,ok,h] at pending

#print axioms raw_exact
#print axioms raw_off
#print axioms raw_weight
#print axioms core_fixed
#print axioms rounds_length
#print axioms rounds_weight
#print axioms solve_bounded_exact
#print axioms pending_high_degree

end CanonicalResidual.NAE.LowOccurrence.Weighted.Triple.Nonnegative.Relative.General.Bounded

