import ResidualColourNeighbourhoodBoundaryNAEWeightedTripleNonnegativeSolve

namespace CanonicalResidual.NAE.LowOccurrence.Weighted.Triple.Nonnegative.Closure

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 5000000
set_option maxRecDepth 18000

theorem names_iff (f : WeightedFormula) (x : Nat) :
    x∈names f↔∃ r∈f,carries x r.1=true := by
  unfold names CNF.vars
  simp only [List.mem_map,List.mem_flatten]
  constructor
  · rintro ⟨l,⟨row,⟨r,rm,rfl⟩,lm⟩,e⟩
    exact ⟨r,rm,carries_exact.mpr ⟨l,lm,e⟩⟩
  · rintro ⟨r,rm,hit⟩
    obtain ⟨l,lm,e⟩ := carries_exact.mp hit
    exact ⟨l,⟨r.1,⟨r,rm,rfl⟩,lm⟩,e⟩

theorem carries_append (x : Nat) (r s : Row) :
    carries x (r++s)=(carries x r||carries x s) := by simp [carries]

theorem carries_flip (x : Nat) (r : Row) :
    carries x (r.map opposite)=carries x r := by simp [carries,List.map_map,Function.comp_def,opposite]

theorem mismatch_off (base tail : Row) (w : Int) (x : Nat)
    (b : carries x base=false) (t : carries x tail=false) :
    ∀ q∈firstMismatch base tail w,carries x q.1=false := by
  induction tail generalizing base with
  | nil => simp [firstMismatch]
  | cons l ls ih =>
    have lx : l.1≠x := by
      intro e
      exact Bool.false_ne_true (t.symm.trans (carries_exact.mpr ⟨l,List.mem_cons_self,e⟩))
    have rest : carries x ls=false := by
      apply Bool.eq_false_iff.mpr
      intro yes
      obtain ⟨l,lm,e⟩ := carries_exact.mp yes
      exact Bool.false_ne_true (t.symm.trans (carries_exact.mpr ⟨l,List.mem_cons_of_mem _ lm,e⟩))
    intro q qm
    rcases List.mem_cons.mp qm with rfl | qm
    · change carries x (base++[opposite l])=false
      rw [carries_append,b]
      simp [carries,opposite,Ne.symm lx]
    · apply ih (base++[l]) _ rest q qm
      rw [carries_append,b]
      simp [carries,Ne.symm lx]

theorem difference_off (base tail : Row) (w c : Int) (x : Nat)
    (b : carries x base=false) (t : carries x tail=false) :
    ∀ q∈difference base tail w c,carries x q.1=false := by
  intro q qm
  rcases List.mem_cons.mp qm with rfl | qm
  · exact b
  · exact mismatch_off base tail c x b t q qm

theorem summary_off (r s t : WeightedRow) (x : Nat)
    (rh : carries x r.1=false) (sh : carries x s.1=false) (th : carries x t.1=false) :
    ∀ q∈positiveSummary r s t,carries x q.1=false := by
  have cross (r s : Row) (a : carries x r=false) (b : carries x s=false) :
      carries x (crossRow r s)=false := by simp [crossRow,carries_append,carries_flip,a,b]
  intro q qm
  rcases List.mem_append.mp qm with h | h
  · exact difference_off _ _ _ _ x (cross _ _ rh sh) (by rw [carries_flip,th]) q h
  · rcases List.mem_append.mp h with h | h
    · exact difference_off _ _ _ _ x (cross _ _ sh th) (by rw [carries_flip,rh]) q h
    · exact difference_off _ _ _ _ x (cross _ _ th rh) (by rw [carries_flip,sh]) q h

theorem orient_subset (v x : Nat) (r : WeightedRow) (off : carries x r.1=false) :
    carries x (orient v r).1=false := by
  apply Bool.eq_false_iff.mpr
  intro h
  have e := fused_name (show carries x (fuseWeighted v ([(v,false)],r.2) r).1=true from h)
  rcases e with e|e
  · have name : x=v := by simpa [carries,eq_comm] using e
    subst x
    exact Bool.false_ne_true ((orient_off v r).symm.trans h)
  · exact Bool.false_ne_true (off.symm.trans e)

theorem orient_width (v : Nat) (r : WeightedRow) : (orient v r).1.length≤r.1.length := by
  have e : (tailAt v r.1).length≤r.1.length := List.length_filter_le ..
  unfold orient fused
  have left : tailAt v [(v,false)]=[] := by simp [tailAt]
  rw [left]
  simp only [List.nil_append]
  split <;> simpa using e

theorem mismatch_weight (base tail : Row) (w : Int) :
    ∀ q∈firstMismatch base tail w,q.2=w := by
  induction tail generalizing base with
  | nil => simp [firstMismatch]
  | cons l ls ih =>
    intro q qm
    rcases List.mem_cons.mp qm with rfl | qm
    · rfl
    · exact ih _ q qm

theorem difference_weight_le (base tail : Row) (w c : Int) (nn : 0≤c) (le : c≤w) :
    ∀ q∈difference base tail w c,q.2≤w := by
  intro q qm
  rcases List.mem_cons.mp qm with rfl | qm
  · change w-c≤w
    omega
  · rw [mismatch_weight _ _ _ _ qm]
    exact le

theorem summary_weight_le (r s t : WeightedRow) (k : Int) (rn : 0 ≤ r.2) (sn : 0 ≤ s.2) (tn : 0 ≤ t.2)
    (rk : r.2≤k) (sk : s.2≤k) (tk : t.2≤k) :
    ∀ q∈positiveSummary r s t,q.2≤k := by
  intro q qm
  rcases List.mem_append.mp qm with h | h
  · exact (difference_weight_le _ _ _ _ (excess_nonnegative _ _ _ rn sn tn) (excess_le_pair _ _ _ rn sn tn) q h).trans
      ((min_le_left ..).trans rk)
  · rcases List.mem_append.mp h with h | h
    · exact (difference_weight_le _ _ _ _ (excess_nonnegative _ _ _ sn tn rn) (excess_le_pair _ _ _ sn tn rn) q h).trans
        ((min_le_left ..).trans sk)
    · exact (difference_weight_le _ _ _ _ (excess_nonnegative _ _ _ tn rn sn) (excess_le_pair _ _ _ tn rn sn) q h).trans
        ((min_le_left ..).trans tk)

private theorem canonical_row_weight (r q : WeightedRow) (hm : q∈canonicalRow r) : q.2=r.2 := by
  obtain ⟨j,jm,rfl⟩ := List.mem_map.mp hm
  obtain ⟨row,_,rfl⟩ := List.mem_map.mp jm
  unfold zeroize
  split <;> rfl

theorem prepare_names (f : WeightedFormula) (x : Nat) (h : x∈names (prepare f)) : x∈names f := by
  obtain ⟨q,qm,hit⟩ := (names_iff _ _).mp h
  obtain ⟨r,rm,qh⟩ := List.mem_flatMap.mp (List.mem_filter.mp qm).1
  exact (names_iff _ _).mpr ⟨r,rm,canonical_row_names qh hit⟩

theorem prepare_weight (f : WeightedFormula) (q : WeightedRow) (h : q∈prepare f) :
    ∃ r∈f,q.2=r.2 := by
  obtain ⟨r,rm,qm⟩ := List.mem_flatMap.mp (List.mem_filter.mp h).1
  exact ⟨r,rm,canonical_row_weight r q qm⟩

theorem prepare_good (f : WeightedFormula) (nn : ∀ r∈f,0≤r.2) : Good (prepare f) :=
  fun q qm=>canonical_good f nn q (List.mem_filter.mp qm).1

theorem prepare_length (f : WeightedFormula) : (prepare f).length≤f.length :=
  (List.length_filter_le ..).trans (canonical_length f)

def rawAt (f : WeightedFormula) (v : Nat) : Option WeightedFormula :=
  match hits f v with
  | [_] => some (rest f v)
  | [r,s] => some (canonicalRow (fuseWeighted v r s)++rest f v)
  | [r,s,t] => some (positiveSummary (orient v r) (orient v s) (orient v t)++rest f v)
  | _ => none

private theorem good_info {f : WeightedFormula} (g : Good f) {v : Nat} {q : WeightedRow} (qm : q∈hits f v) :
    (q.1.map Prod.fst).Nodup ∧ 2≤q.1.length ∧ 0≤q.2 :=
  ⟨(g q (mem_hits.mp qm).1).1,good_hit_wide g qm,(g q (mem_hits.mp qm).1).2.2⟩

theorem raw_exact (f out : WeightedFormula) (v : Nat) (budget : Int) (g : Good f)
    (found : rawAt f v=some out) : FeasibleAt f budget↔FeasibleAt out budget := by
  unfold rawAt at found
  cases h : hits f v with
  | nil => simp [h] at found
  | cons r rs =>
    rcases rs with _ | ⟨s,_ | ⟨t,_ | ⟨q,qs⟩⟩⟩
    · simp [h] at found
      subst out
      exact (reduce_exact f v budget g).symm.trans (by simp [reduceAt,h])
    · simp [h] at found
      subst out
      exact (reduce_exact f v budget g).symm.trans (by simp [reduceAt,h])
    · simp [h] at found
      subst out
      have hr : r∈hits f v := by simp [h]
      have hs : s∈hits f v := by simp [h]
      have ht : t∈hits f v := by simp [h]
      have order := cost_perm (partition_perm f v)
      have perm : FeasibleAt f budget↔FeasibleAt (r::s::t::rest f v) budget := by
        exact exists_congr (fun a=>by simpa [h] using (congrArg (fun c : Int=>c≤budget) (order a)).symm.to_iff)
      have projection := oriented_context_exact v r s t (rest f v) budget (good_info g hr) (good_info g hs)
        (good_info g ht) (mem_hits.mp hr).2 (mem_hits.mp hs).2 (mem_hits.mp ht).2
        (fun q qm=>(mem_rest.mp qm).2)
      have live (q : WeightedRow) (qm : q∈hits f v) : (orient v q).1≠[] :=
        orient_live v q (good_info g qm).1 (mem_hits.mp qm).2 (good_info g qm).2.1
      exact perm.trans (projection.trans (exists_congr (fun a=>by
        rw [weighted_cost_append,weighted_cost_append,positive_summary_cost _ _ _ a (live r hr) (live s hs) (live t ht)])))
    · simp [h] at found

theorem raw_weight (f out : WeightedFormula) (v : Nat) (g : Good f) (found : rawAt f v=some out)
    (k : Int) (upper : ∀ r∈f,r.2≤k) :
    ∀ q∈out,0≤q.2 ∧ q.2≤k := by
  have exterior (q : WeightedRow) (qm : q∈rest f v) : 0≤q.2 ∧ q.2≤k :=
    ⟨(g q (mem_rest.mp qm).1).2.2,upper q (mem_rest.mp qm).1⟩
  unfold rawAt at found
  cases h : hits f v with
  | nil => simp [h] at found
  | cons r rs =>
    rcases rs with _ | ⟨s,_ | ⟨t,_ | ⟨q,qs⟩⟩⟩
    · simp [h] at found
      subst out
      exact exterior
    · simp [h] at found
      subst out
      have hr := (mem_hits.mp (show r∈hits f v by simp [h])).1
      have hs := (mem_hits.mp (show s∈hits f v by simp [h])).1
      intro q qm
      rcases List.mem_append.mp qm with hm | hm
      · rw [canonical_row_weight _ _ hm]
        change 0≤min r.2 s.2 ∧ min r.2 s.2≤k
        have rn := (g r hr).2.2
        have sn := (g s hs).2.2
        have rk := upper r hr
        omega
      · exact exterior q hm
    · simp [h] at found
      subst out
      have hr := (mem_hits.mp (show r∈hits f v by simp [h])).1
      have hs := (mem_hits.mp (show s∈hits f v by simp [h])).1
      have ht := (mem_hits.mp (show t∈hits f v by simp [h])).1
      intro q qm
      rcases List.mem_append.mp qm with hm | hm
      · exact ⟨positive_summary_nonnegative (orient v r) (orient v s) (orient v t)
          (g r hr).2.2 (g s hs).2.2 (g t ht).2.2 q hm,
          summary_weight_le (orient v r) (orient v s) (orient v t) k
          (g r hr).2.2 (g s hs).2.2 (g t ht).2.2 (upper r hr) (upper s hs) (upper t ht) q hm⟩
      · exact exterior q hm
    · simp [h] at found

theorem raw_off (f out : WeightedFormula) (v x : Nat) (found : rawAt f v=some out)
    (off : x=v ∨ ¬x∈names f) : ∀ q∈out,carries x q.1=false := by
  have exterior (q : WeightedRow) (qm : q∈rest f v) : carries x q.1=false := by
    rcases off with eq | no
    · subst x; exact (mem_rest.mp qm).2
    · apply Bool.eq_false_iff.mpr
      intro e
      exact no ((names_iff _ _).mpr ⟨q,(mem_rest.mp qm).1,e⟩)
  have originated (q : WeightedRow) (qm : q∈hits f v) : carries x (orient v q).1=false := by
    rcases off with eq | no
    · subst x; exact orient_off v q
    · apply orient_subset
      apply Bool.eq_false_iff.mpr
      intro e
      exact no ((names_iff _ _).mpr ⟨q,(mem_hits.mp qm).1,e⟩)
  unfold rawAt at found
  cases h : hits f v with
  | nil => simp [h] at found
  | cons r rs =>
    rcases rs with _ | ⟨s,_ | ⟨t,_ | ⟨q,qs⟩⟩⟩
    · simp [h] at found
      subst out
      exact exterior
    · simp [h] at found
      subst out
      intro q qm
      rcases List.mem_append.mp qm with hm | hm
      · apply Bool.eq_false_iff.mpr
        intro hit
        have e := canonical_row_names hm hit
        rcases off with eq | no
        · subst x
          obtain ⟨l,lm,name⟩ := carries_exact.mp e
          change l∈tailAt v r.1++(if signAt v r.1==signAt v s.1 then (tailAt v s.1).map opposite else tailAt v s.1) at lm
          rcases List.mem_append.mp lm with lm | lm
          · exact (bne_iff_ne.mp (List.mem_filter.mp lm).2) name
          · split at lm
            · obtain ⟨z,zm,rfl⟩ := List.mem_map.mp lm
              exact (bne_iff_ne.mp (List.mem_filter.mp zm).2) name
            · exact (bne_iff_ne.mp (List.mem_filter.mp lm).2) name
        · rcases fused_name e with rh | sh
          · exact no ((names_iff _ _).mpr ⟨r,(mem_hits.mp (show r∈hits f v by simp [h])).1,rh⟩)
          · exact no ((names_iff _ _).mpr ⟨s,(mem_hits.mp (show s∈hits f v by simp [h])).1,sh⟩)
      · exact exterior q hm
    · simp [h] at found
      subst out
      intro q qm
      rcases List.mem_append.mp qm with hm | hm
      · exact summary_off _ _ _ x (originated r (by simp [h])) (originated s (by simp [h]))
          (originated t (by simp [h])) q hm
      · exact exterior q hm
    · simp [h] at found

theorem raw_length (f out : WeightedFormula) (v d : Nat) (found : rawAt f v=some out)
    (width : ∀ r∈f,r.1.length≤d) : out.length≤f.length+3+3*d := by
  have restBound : (rest f v).length≤f.length := List.length_filter_le ..
  unfold rawAt at found
  cases h : hits f v with
  | nil => simp [h] at found
  | cons r rs =>
    rcases rs with _ | ⟨s,_ | ⟨t,_ | ⟨q,qs⟩⟩⟩
    · simp [h] at found
      subst out
      omega
    · simp [h] at found
      subst out
      rw [List.length_append]
      have p := canonical_row_length (fuseWeighted v r s)
      omega
    · simp [h] at found
      subst out
      have rh := (orient_width v r).trans (width r (mem_hits.mp (show r∈hits f v by simp [h])).1)
      have sh := (orient_width v s).trans (width s (mem_hits.mp (show s∈hits f v by simp [h])).1)
      have th := (orient_width v t).trans (width t (mem_hits.mp (show t∈hits f v by simp [h])).1)
      rw [List.length_append,positive_summary_length]
      omega
    · simp [h] at found

def candidates (f : WeightedFormula) : List Nat :=
  (names f).filter (fun v=>decide (0<degree f v ∧ degree f v≤3))

def tick (f : WeightedFormula) : WeightedFormula :=
  match rawAt f ((candidates f).headD 0) with
  | some g => prepare g
  | none => f

def start (f : WeightedFormula) : WeightedFormula :=
  if valid f then prepare f else []

def core (f : WeightedFormula) : WeightedFormula :=
  tick^[(names f).length] (start f)

theorem raw_exists (f : WeightedFormula) (v : Nat) (h : 0<degree f v ∧ degree f v≤3) :
    ∃ g,rawAt f v=some g := by
  cases e : hits f v with
  | nil => simp [degree,e] at h
  | cons r rs =>
    rcases rs with _ | ⟨s,_ | ⟨t,_ | ⟨q,qs⟩⟩⟩
    · exact ⟨_,by rw [rawAt,e]⟩
    · exact ⟨_,by rw [rawAt,e]⟩
    · exact ⟨_,by rw [rawAt,e]⟩
    · simp [degree,e] at h
      omega

theorem raw_eligible (f out : WeightedFormula) (v : Nat) (h : rawAt f v=some out) :
    0<degree f v ∧ degree f v≤3 := by
  cases e : hits f v with
  | nil => simp [rawAt,e] at h
  | cons r rs =>
    rcases rs with _ | ⟨s,_ | ⟨t,_ | ⟨q,qs⟩⟩⟩
    · simp [degree,e]
    · simp [degree,e]
    · simp [degree,e]
    · simp [rawAt,e] at h

theorem degree_name (f : WeightedFormula) (v : Nat) (h : 0<degree f v) : v∈names f := by
  obtain ⟨r,rm⟩ := List.exists_mem_of_ne_nil (hits f v) (by intro z; simp [degree,z] at h)
  exact (names_iff _ _).mpr ⟨r,(mem_hits.mp rm).1,(mem_hits.mp rm).2⟩

theorem candidates_empty_stable (f : WeightedFormula) (h : candidates f=[]) : tick f=f := by
  unfold tick
  cases e : rawAt f ((candidates f).headD 0) with
  | none => rfl
  | some out =>
    have hq := raw_eligible f out _ e
    have mem : (candidates f).headD 0∈candidates f := List.mem_filter.mpr
      ⟨degree_name f _ hq.1,decide_eq_true hq⟩
    simp [h] at mem

theorem tick_names (f : WeightedFormula) (x : Nat) (h : x∈names (tick f)) : x∈names f := by
  unfold tick at h
  cases e : rawAt f ((candidates f).headD 0) with
  | none => simpa only [e] using h
  | some out =>
    simp only [e] at h
    obtain ⟨r,rm,hit⟩ := (names_iff _ _).mp (prepare_names out x h)
    by_contra no
    exact Bool.false_ne_true ((raw_off f out _ x e (Or.inr no) r rm).symm.trans hit)

theorem tick_shrinks_names (f : WeightedFormula) (nonempty : candidates f≠[]) :
    (names (tick f)).dedup.length < (names f).dedup.length := by
  let v := (candidates f).headD 0
  have vm : v∈candidates f := by
    unfold v
    cases h : candidates f with
    | nil => contradiction
    | cons x xs => simp
  have ⟨member,eligible⟩ := List.mem_filter.mp vm
  obtain ⟨out,found⟩ := raw_exists f v (of_decide_eq_true eligible)
  have removed : v∉names (tick f) := by
    intro h
    have e : tick f=prepare out := by
      unfold tick
      change (match rawAt f v with | some g=>prepare g | none=>f)=_
      rw [found]
    rw [e] at h
    obtain ⟨q,qm,hit⟩ := (names_iff _ _).mp (prepare_names out v h)
    exact Bool.false_ne_true ((raw_off f out v v found (Or.inl rfl) q qm).symm.trans hit)
  have sub : (names (tick f)).dedup⊆(names f).dedup.erase v := by
    intro x xm
    have here := List.mem_dedup.mp xm
    have ne : x≠v := fun eq=>removed (eq ▸ here)
    exact (List.mem_erase_of_ne ne).mpr (List.mem_dedup.mpr (tick_names f x here))
  have len := (List.nodup_dedup _).length_le_of_subset sub
  have vm' := List.mem_dedup.mpr member
  have pos := List.length_pos_of_mem vm'
  rw [List.length_erase_of_mem vm'] at len
  omega

theorem iterate_fixed (f : WeightedFormula) (i : Nat) (fuel : (names f).dedup.length ≤ i) :
    candidates (tick^[i] f)=[] := by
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
    by_cases h : candidates f=[]
    · rw [candidates_empty_stable f h]
      have stable (j : Nat) : tick^[j] f=f := by
        induction j with
        | zero => rfl
        | succ j ind => rw [Function.iterate_succ_apply',ind,candidates_empty_stable f h]
      rw [stable]
      exact h
    · exact ih (tick f) (by have strict := tick_shrinks_names f h; omega)

theorem tick_exact (f : WeightedFormula) (g : Good f) (budget : Int) :
    FeasibleAt (tick f) budget↔FeasibleAt f budget := by
  unfold tick
  cases h : rawAt f ((candidates f).headD 0) with
  | none => rfl
  | some out => exact (prepare_exact out budget).trans (raw_exact f out _ budget g h).symm

theorem tick_good (f : WeightedFormula) (g : Good f) : Good (tick f) := by
  let k := (f.map Prod.snd).sum
  have upper : ∀ r∈f,r.2≤k := by
    intro r rm
    have h := List.single_le_sum (l:=f.map Prod.snd)
      (fun w wm=>by obtain ⟨s,sm,rfl⟩ := List.mem_map.mp wm; exact (g s sm).2.2) r.2 (List.mem_map_of_mem rm)
    simpa [k] using h
  unfold tick
  cases h : rawAt f ((candidates f).headD 0) with
  | none => exact g
  | some out => exact prepare_good out (fun r rm=>(raw_weight f out _ g h k upper r rm).1)

theorem tick_weight (f : WeightedFormula) (g : Good f) (k : Int) (upper : ∀ r∈f,r.2≤k) :
    ∀ q∈tick f,q.2≤k := by
  intro q qm
  unfold tick at qm
  cases e : rawAt f ((candidates f).headD 0) with
  | none => exact upper q (by simpa only [e] using qm)
  | some out =>
    simp only [e] at qm
    obtain ⟨r,rm,eq⟩ := prepare_weight out q qm
    rw [eq]
    exact (raw_weight f out _ g e k upper r rm).2

theorem tick_length (f : WeightedFormula) (d : Nat) (width : ∀ r∈f,r.1.length≤d) :
    (tick f).length≤f.length+3+3*d := by
  unfold tick
  cases e : rawAt f ((candidates f).headD 0) with
  | none => change f.length≤_ ; omega
  | some out => exact (prepare_length out).trans (raw_length f out _ d e width)

theorem start_good (f : WeightedFormula) : Good (start f) := by
  unfold start
  split
  · rename_i h
    exact prepare_good f (by simpa [valid,List.all_eq_true] using h)
  · simp [Good]

theorem start_names (f : WeightedFormula) (v : Nat) (h : v∈names (start f)) : v∈names f := by
  unfold start at h
  split at h
  · exact prepare_names f v h
  · simp [names,CNF.vars] at h

theorem core_fixed (f : WeightedFormula) : candidates (core f)=[] := by
  apply iterate_fixed
  have sub : (names (start f)).dedup⊆(names f).dedup :=
    fun v vm=>List.mem_dedup.mpr (start_names f v (List.mem_dedup.mp vm))
  exact ((List.nodup_dedup _).length_le_of_subset sub).trans (List.dedup_sublist _).length_le

theorem start_weight (f : WeightedFormula) (k : Int) (upper : ∀ r∈f,r.2≤k) :
    ∀ q∈start f,q.2≤k := by
  unfold start
  split
  · intro q qm
    obtain ⟨r,rm,eq⟩ := prepare_weight f q qm
    rw [eq]
    exact upper r rm
  · simp

theorem start_length (f : WeightedFormula) : (start f).length≤f.length := by
  unfold start
  split
  · exact prepare_length f
  · exact Nat.zero_le _

theorem rounds_good (f : WeightedFormula) (i : Nat) : Good (tick^[i] (start f)) := by
  induction i with
  | zero => exact start_good f
  | succ i ih => simpa only [Function.iterate_succ_apply'] using tick_good _ ih

theorem rounds_names (f : WeightedFormula) (i : Nat) (v : Nat) (h : v∈names (tick^[i] (start f))) :
    v∈names f := by
  induction i with
  | zero => exact start_names f v h
  | succ i ih =>
    rw [Function.iterate_succ_apply'] at h
    exact ih (tick_names _ v h)

theorem row_width (f : WeightedFormula) (i : Nat) (q : WeightedRow)
    (qm : q∈tick^[i] (start f)) : q.1.length≤(names f).length := by
  have nd := (rounds_good f i q qm).1
  have subset : q.1.map Prod.fst⊆names f := by
    intro v vm
    obtain ⟨l,lm,e⟩ := List.mem_map.mp vm
    have hit := carries_exact.mpr ⟨l,lm,e⟩
    exact rounds_names f i v ((names_iff _ _).mpr ⟨q,qm,hit⟩)
  simpa only [List.length_map] using nd.length_le_of_subset subset

theorem rounds_length (f : WeightedFormula) (i : Nat) :
    (tick^[i] (start f)).length≤f.length+i*(3+3*(names f).length) := by
  induction i with
  | zero => simpa using start_length f
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    have step := tick_length _ (names f).length (row_width f i)
    calc
      _ ≤ (tick^[i] (start f)).length+(3+3*(names f).length) := by simpa only [Nat.add_assoc] using step
      _ ≤ (f.length+i*(3+3*(names f).length))+(3+3*(names f).length) := Nat.add_le_add_right ih _
      _ = _ := by rw [Nat.add_mul,Nat.one_mul,Nat.add_assoc]

theorem rounds_weight (f : WeightedFormula) (i : Nat) (k : Int) (upper : ∀ r∈f,r.2≤k) :
    ∀ q∈tick^[i] (start f),q.2≤k := by
  induction i with
  | zero => exact start_weight f k upper
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact tick_weight _ (rounds_good f i) k ih

theorem core_exact (f : WeightedFormula) (budget : Int) (ok : valid f=true) :
    FeasibleAt (core f) budget↔FeasibleAt f budget := by
  have eq (i : Nat) : FeasibleAt (tick^[i] (start f)) budget↔FeasibleAt (start f) budget := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      exact (tick_exact _ (rounds_good f i) budget).trans ih
  exact (eq _).trans (by simp only [start,ok,ite_true]; exact prepare_exact f budget)

def solveClosure (f : WeightedFormula) (t : Int) : Option Bool :=
  if valid f then solve (core f) t else none

theorem solve_closure_exact (f : WeightedFormula) (t : Int) (b : Bool) (hit : solveClosure f t=some b) :
    b=true↔FeasibleAt f t := by
  by_cases h : valid f=true
  · have found : solve (core f) t=some b := by simpa [solveClosure,h] using hit
    exact (solve_exact _ _ _ found).trans (core_exact f t h)
  · simp [solveClosure,h] at hit

#print axioms raw_exact
#print axioms raw_off
#print axioms raw_weight
#print axioms raw_length
#print axioms rounds_length
#print axioms rounds_weight
#print axioms core_fixed
#print axioms core_exact
#print axioms solve_closure_exact

end CanonicalResidual.NAE.LowOccurrence.Weighted.Triple.Nonnegative.Closure

