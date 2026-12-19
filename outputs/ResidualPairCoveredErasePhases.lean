import ResidualPairCoveredErase

namespace CanonicalResidual.PairCoveredErase

open Cslib.Logic.PL
open PairProjection (phase outsideRows localRows)
open CoveredPivot (coveredPair pair_exact)
open SilentPivot (eraseName fragments_mem)

set_option maxHeartbeats 810000

theorem cover_mono {f : CNF Nat} {r s : Clause Nat} (sub : r ⊆ s) (h : coveredPair f r = true) : coveredPair f s = true := by
  apply pair_exact.mpr
  rcases pair_exact.mp h with ⟨l,first,second⟩ | ⟨q,hq,smaller⟩
  · exact .inl ⟨l,List.mem_toFinset.mpr (sub (List.mem_toFinset.mp first)),List.mem_toFinset.mpr (sub (List.mem_toFinset.mp second))⟩
  · exact .inr ⟨q,hq,fun l hl => sub (smaller hl)⟩

private theorem named_filter {r : Clause Nat} {v : Nat} {b : Bool} (missing : (v,b) ∉ r) :
    r.filter (fun l => decide (l ≠ (v,!b))) = eraseName v r := by
  apply List.filter_congr
  rintro ⟨n,c⟩ used
  by_cases same : n = v
  · subst n
    cases b <;> cases c <;> simp_all
  · simp [same]

theorem restrict_name_mem {f : CNF Nat} {v : Nat} {b : Bool} {r : Clause Nat} :
    r ∈ f.restrict v b ↔ ∃ old ∈ f,(v,b) ∉ old ∧ eraseName v old = r := by
  constructor
  · intro h
    obtain ⟨old,ho,no,e⟩ := CNF.mem_restrict.mp h
    exact ⟨old,ho,no,(named_filter no).symm.trans e⟩
  · rintro ⟨old,ho,no,e⟩
    exact CNF.mem_restrict.mpr ⟨old,ho,no,(named_filter no).trans e⟩

def strip (p : Nat × Nat) (r : Clause Nat) : Clause Nat := (eraseName p.1 r).filter (fun l => l.1 != p.2)

theorem strip_mem {p : Nat × Nat} {r : Clause Nat} {l : Literal Nat} :
    l ∈ strip p r ↔ l ∈ r ∧ l.1 ≠ p.1 ∧ l.1 ≠ p.2 := by
  simp only [strip,eraseName,List.mem_filter,bne_iff_ne,and_assoc]

theorem phase_mem_distinct {f : CNF Nat} {u v : Nat} (apart : u ≠ v) {x y : Bool} {r : Clause Nat} :
    r ∈ phase (f,(u,v)) x y ↔ ∃ old ∈ localRows (f,(u,v)), (u,x) ∉ old ∧ (v,y) ∉ old ∧ strip (u,v) old = r := by
  constructor
  · intro hr
    obtain ⟨mid,hm,noV,e⟩ := restrict_name_mem.mp hr
    obtain ⟨old,ho,noU,rfl⟩ := restrict_name_mem.mp hm
    exact ⟨old,ho,noU,fun hit => noV (List.mem_filter.mpr ⟨hit,by simp [Ne.symm apart]⟩),e⟩
  · rintro ⟨old,ho,noU,noV,e⟩
    exact restrict_name_mem.mpr ⟨eraseName u old,restrict_name_mem.mpr ⟨old,ho,noU,rfl⟩,
      fun hit => noV (List.mem_filter.mp hit).1,e⟩

theorem phase_diag (f : CNF Nat) (v : Nat) (a b : Bool) :
    phase (f,(v,v)) a b = (localRows (f,(v,v))).restrict v a := by
  unfold PairProjection.phase
  exact CNF.restrict_eq_self_of_notMem_vars (CNF.notMem_vars_restrict _ v a)

private theorem vars_subset_of_rows {f g : CNF Nat} (sub : f ⊆ g) : f.vars ⊆ g.vars := by
  intro v hv
  obtain ⟨r,hr,b,hl⟩ := CNF.mem_vars.mp hv
  exact CNF.mem_vars.mpr ⟨r,sub hr,b,hl⟩

private theorem no_lit_name {f : CNF Nat} {u : Nat} (absent : u ∉ f.vars) {r : Clause Nat} (hr : r ∈ f)
    {l : Literal Nat} (hl : l ∈ r) : l.1 ≠ u := by
  intro eq
  apply absent
  exact eq ▸ CNF.mem_vars.mpr ⟨r,hr,l.2,by simpa only [Prod.eta] using hl⟩

private theorem touches_left_absent {f : CNF Nat} {u v : Nat} (absent : u ∉ f.vars) {r : Clause Nat} (hr : r ∈ f) :
    PairProjection.touches (u,v) r = PairProjection.touches (v,v) r := by
  apply Bool.eq_iff_iff.mpr
  simp only [PairProjection.touches,List.any_eq_true,Bool.or_eq_true,beq_iff_eq,or_self]
  exact ⟨fun ⟨l,hl,eq⟩ => ⟨l,hl,eq.resolve_left (no_lit_name absent hr hl)⟩,
    fun ⟨l,hl,eq⟩ => ⟨l,hl,.inr eq⟩⟩

private theorem touches_right_absent {f : CNF Nat} {u v : Nat} (absent : v ∉ f.vars) {r : Clause Nat} (hr : r ∈ f) :
    PairProjection.touches (u,v) r = PairProjection.touches (u,u) r := by
  apply Bool.eq_iff_iff.mpr
  simp only [PairProjection.touches,List.any_eq_true,Bool.or_eq_true,beq_iff_eq,or_self]
  exact ⟨fun ⟨l,hl,eq⟩ => ⟨l,hl,eq.resolve_right (no_lit_name absent hr hl)⟩,
    fun ⟨l,hl,eq⟩ => ⟨l,hl,.inl eq⟩⟩

theorem outside_left_absent {f : CNF Nat} {u v : Nat} (absent : u ∉ f.vars) : outsideRows (f,(u,v)) = outsideRows (f,(v,v)) := by
  apply List.filter_congr
  intro r hr
  exact congrArg Bool.not (touches_left_absent absent hr)

theorem outside_right_absent {f : CNF Nat} {u v : Nat} (absent : v ∉ f.vars) : outsideRows (f,(u,v)) = outsideRows (f,(u,u)) := by
  apply List.filter_congr
  intro r hr
  exact congrArg Bool.not (touches_right_absent absent hr)

theorem phase_left_absent {f : CNF Nat} {u v : Nat} (absent : u ∉ f.vars) (x y : Bool) :
    phase (f,(u,v)) x y = phase (f,(v,v)) y y := by
  have agree : localRows (f,(u,v)) = localRows (f,(v,v)) := List.filter_congr (fun _ h => touches_left_absent absent h)
  have gone : u ∉ (localRows (f,(u,v))).vars := fun h => absent (vars_subset_of_rows List.filter_sublist.subset h)
  rw [phase_diag,PairProjection.phase,CNF.restrict_eq_self_of_notMem_vars gone,agree]

theorem phase_right_absent {f : CNF Nat} {u v : Nat} (absent : v ∉ f.vars) (x y : Bool) :
    phase (f,(u,v)) x y = phase (f,(u,u)) x x := by
  have agree : localRows (f,(u,v)) = localRows (f,(u,u)) := List.filter_congr (fun _ h => touches_right_absent absent h)
  have gone : v ∉ ((localRows (f,(u,v))).restrict u x).vars := by
    intro hit
    have old := CNF.vars_restrict_subset (List.mem_toFinset.mpr hit)
    exact absent (vars_subset_of_rows List.filter_sublist.subset (List.mem_toFinset.mp (Finset.mem_erase.mp old).2))
  rw [phase_diag,PairProjection.phase,CNF.restrict_eq_self_of_notMem_vars gone,agree]

theorem safe_left_absent {f : CNF Nat} {u v : Nat} (absent : u ∉ f.vars) (prior : safe (f,(u,v)) = true) :
    safe (f,(v,v)) = true := by
  apply (safe_iff_four _).mpr
  intro a ha b hb c hc d hd
  have old := (safe_iff_four _).mp prior a (by simpa only [phase_left_absent absent,phase_diag] using ha)
    c (by simpa only [phase_left_absent absent,phase_diag] using hc)
    b (by simpa only [phase_left_absent absent,phase_diag] using hb)
    d (by simpa only [phase_left_absent absent,phase_diag] using hd)
  rw [outside_left_absent absent] at old
  exact cover_mono (by intro l h; simpa only [List.mem_append,or_assoc,or_left_comm,or_comm] using h) old

theorem safe_right_absent {f : CNF Nat} {u v : Nat} (absent : v ∉ f.vars) (prior : safe (f,(u,v)) = true) :
    safe (f,(u,u)) = true := by
  apply (safe_iff_four _).mpr
  intro a ha b hb c hc d hd
  have old := (safe_iff_four _).mp prior a (by simpa only [phase_right_absent absent] using ha)
    b (by simpa only [phase_right_absent absent,phase_diag] using hb)
    c (by simpa only [phase_right_absent absent,phase_diag] using hc)
    d (by simpa only [phase_right_absent absent] using hd)
  rwa [outside_right_absent absent] at old

theorem diagonal_implies_single {f : CNF Nat} (v : Nat) (ready : safe (f,(v,v)) = true) : CoveredPivot.safe f v = true := by
  have transfer {b : Bool} {q : Clause Nat} (hq : q ∈ SilentPivot.fragments f v b) (other : Bool) :
      q ∈ phase (f,(v,v)) (!b) other := by
    obtain ⟨r,hr,hit,plain,rfl⟩ := fragments_mem.mp hq
    rw [phase_diag]
    have incident : r ∈ localRows (f,(v,v)) := PairUniversalErase.local_mem.mpr ⟨hr,(v,b),hit,.inl rfl⟩
    have misses : (v,!b) ∉ r := fun opponent => Bool.false_ne_true (plain.symm.trans
      ((SilentPivot.taut_iff r).mpr ⟨(v,b),List.mem_toFinset.mpr hit,List.mem_toFinset.mpr opponent⟩))
    exact restrict_name_mem.mpr ⟨r,incident,misses,rfl⟩
  simp only [CoveredPivot.safe,List.all_eq_true]
  intro p hp q hq
  have old := (safe_iff_four _).mp ready p (transfer hp false) p (transfer hp true) q (transfer hq false) q (transfer hq true)
  have cond : coveredPair (outsideRows (f,(v,v))) (p ++ q) = true := cover_mono (by
    intro l hl
    simpa only [List.mem_append,or_assoc,or_left_comm,or_comm,or_self] using hl) old
  apply pair_exact.mpr
  rcases pair_exact.mp cond with taut | ⟨c,hc,small⟩
  · exact .inl taut
  · exact .inr ⟨c,(List.mem_filter.mp hc).1,small⟩

end CanonicalResidual.PairCoveredErase
