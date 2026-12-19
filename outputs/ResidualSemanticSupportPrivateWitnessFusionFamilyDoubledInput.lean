import ResidualSemanticSupportPrivateWitnessFusionFamilyDoubledCore
import ResidualSemanticSupportPrivateWitnessFusionFamilyInput

namespace CanonicalResidual.SemanticSupport.PrivateWitness.Phases.Connector.Join.Sparse.Peak.Tagged.History.Family.Signed.Doubled

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM
open TwoTerminal (Names)

set_option maxHeartbeats 3200000
set_option maxRecDepth 23000

def address (block v : Nat) : Nat := if v < 2 then v else 25*block+v
def name (n block v : Nat) : Nat := label (5*n+1) (address block v)
def literal (n block : Nat) (l : Literal Nat) : Literal Nat := (name n block l.1,l.2)
def clause (n r : Nat) : Clause Nat := (templateRow (r%40)).map (literal n (r/40))
def input (n : Nat) : CNF Nat := (List.range (40*n)).map (clause n)

theorem name_eq {n i j x y : Nat} (bx : x < 27) (by' : y < 27)
    (same : name n i x = name n j y) : x = y ∧ (x < 2 ∨ i = j) := by
  have h := label_injective (5*n+1) same
  by_cases hx : x < 2 <;> by_cases hy : y < 2 <;>
    simp [address,hx,hy] at h <;> omega

theorem block_injective (n i : Nat) : Function.Injective (name n i) := by
  intro x y same
  have h := label_injective (5*n+1) same
  by_cases hx : x < 2 <;> by_cases hy : y < 2 <;>
    simp [address,hx,hy] at h <;> omega

theorem clause_names (n r : Nat) :
    names (clause n r) = (names (templateRow (r%40))).map (name n (r/40)) := by
  simp [clause,names,literal,List.map_map,Function.comp_def]

theorem clause_at (n i j : Nat) (inside : j < 40) :
    clause n (40*i+j) = (templateRow j).map (literal n i) := by
  have idx : (40*i+j)/40 = i := by omega
  have rem : (40*i+j)%40 = j := by omega
  simp [clause,idx,rem]

theorem row_names_at (n i j : Nat) (inside : j < 40) :
    names (clause n (40*i+j)) = (names (templateRow j)).map (name n i) := by
  rw [clause_at n i j inside]
  simp [names,literal,List.map_map,Function.comp_def]

theorem clause_size (n r : Nat) : (clause n r).length = 3 := by
  have size := row_size (r%40) (by omega)
  simpa [clause,names] using size

theorem clause_nodup (n r : Nat) : (names (clause n r)).Nodup := by
  rw [clause_names]
  exact (row_nodup (r%40) (by omega)).map (block_injective n (r/40))

theorem clause_uniform {n r : Nat} (inside : r < 40*n) : uniform (width (5*n+1)) (names (clause n r)) := by
  intro v hv
  rw [clause_names] at hv
  obtain ⟨raw,live,rfl⟩ := List.mem_map.mp hv
  have h := row_name_bound (by omega : r%40 < 40) live
  have addr : address (r/40) raw ≤ 5*(5*n+1) := by
    unfold address
    split <;> omega
  exact label_width addr

theorem scope_index {n r q : Nat} (eq : names (clause n r) = names (clause n q)) : r = q := by
  rw [clause_names,clause_names] at eq
  obtain ⟨v,hr,privateName⟩ := row_private (by omega : r%40 < 40)
  have used := List.mem_map_of_mem (f := name n (r/40)) hr
  rw [eq] at used
  obtain ⟨w,hq,same⟩ := List.mem_map.mp used
  obtain ⟨_,group⟩ := name_eq (row_name_bound (by omega) hr) (row_name_bound (by omega) hq) same.symm
  have groups : q/40 = r/40 := (group.resolve_left (by omega)).symm
  rw [groups] at eq
  have rem := row_names_injective (by omega : r%40<40) (by omega : q%40<40)
    (List.map_injective_iff.mpr (block_injective n (r/40)) eq)
  omega

private theorem scope_overlap {n r q x y : Nat} (apart : r ≠ q)
    (xl : x ∈ names (clause n r)) (xr : x ∈ names (clause n q))
    (yl : y ∈ names (clause n r)) (yr : y ∈ names (clause n q)) : x = y := by
  simp only [clause_names] at xl xr yl yr
  obtain ⟨v,vl,rfl⟩ := List.mem_map.mp xl
  obtain ⟨w,wr,wx⟩ := List.mem_map.mp xr
  obtain ⟨a,al,rfl⟩ := List.mem_map.mp yl
  obtain ⟨b,br,bx⟩ := List.mem_map.mp yr
  obtain ⟨wv,hubX⟩ := name_eq (row_name_bound (by omega) wr) (row_name_bound (by omega) vl) wx
  obtain ⟨ba,hubY⟩ := name_eq (row_name_bound (by omega) br) (row_name_bound (by omega) al) bx
  subst w b
  apply congrArg (name n (r/40))
  by_cases group : r/40 = q/40
  · exact separate_rows (by omega) (by omega) (by omega) vl wr al br
  · exact row_one_hub (by omega) vl al (hubX.resolve_right (Ne.symm group)) (hubY.resolve_right (Ne.symm group))

theorem literal_rows {n r v : Nat} (inside : r < 40*n)
    (live : v ∈ names (clause n r)) (b : Bool) :
    ∃ p q, p < 40*n ∧ q < 40*n ∧ p ≠ q ∧
      (v,b) ∈ clause n p ∧ (v,b) ∈ clause n q := by
  rw [clause_names] at live
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp live
  obtain ⟨p,q,hp,hq,apart,hpLit,hqLit⟩ := two_sign_rows (row_name_bound (by omega) hu) b
  have contains (j : Nat) (bound : j < 40) (lit : (u,b) ∈ templateRow j) :
      (name n (r/40) u,b) ∈ clause n (40*(r/40)+j) := by
    rw [clause_at n (r/40) j bound]
    exact List.mem_map_of_mem (f := literal n (r/40)) lit
  exact ⟨40*(r/40)+p,40*(r/40)+q,by omega,by omega,by omega,
    contains p hp hpLit,contains q hq hqLit⟩

theorem input_shape (n : Nat) : LinearTriples ((input n).map names) (width (5*n+1)) := by
  simp only [input,List.map_map]
  refine ⟨?_,?_,?_,?_⟩
  · apply List.nodup_range.map_on
    intro i _ j _ eq
    exact scope_index eq
  · intro s hs
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hs
    exact ⟨(List.length_map _).trans (clause_size n r),clause_nodup n r,clause_uniform (List.mem_range.mp hr)⟩
  · intro s hs t ht apart x xl xr y yl yr
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hs
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp ht
    exact (scope_overlap (fun eq => apart (congrArg (names ∘ clause n) eq)) xl xr yl yr).symm
  · intro s hs v hv
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hs
    obtain ⟨p,q,hp,hq,apart,lp,lq⟩ := literal_rows (List.mem_range.mp hr) hv true
    have other (i : Nat) (hi : i < 40*n) (different : i ≠ r) (found : (v,true) ∈ clause n i) :
        ∃ t ∈ (List.range (40*n)).map (names ∘ clause n),
          t ≠ names (clause n r) ∧ v ∈ t :=
      ⟨names (clause n i),List.mem_map_of_mem (List.mem_range.mpr hi),
        fun eq => different (scope_index eq),List.mem_map_of_mem (f := Prod.fst) found⟩
    by_cases h : p = r
    · exact other q hq (by omega) lq
    · exact other p hp h lp

theorem source_fixed (n : Nat) : Sparse.run (Join.fromCNF (input n)) = Join.fromCNF (input n) :=
  sparse_run_fixed (input_shape n)

theorem pure_fixed (n : Nat) : PureSweep.sweep (input n) = input n := by
  apply PureSweep.sweep_of_both
  intro v live b
  obtain ⟨r,hr,s,hs⟩ := CNF.mem_vars.mp live
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hr
  obtain ⟨p,_,hp,_,_,used,_⟩ := literal_rows (List.mem_range.mp hi) (List.mem_map_of_mem (f := Prod.fst) hs) b
  exact ⟨clause n p,List.mem_map_of_mem (List.mem_range.mpr hp),used⟩

private theorem phase_too_wide {f : CNF Nat} {v : Nat} {r s : Clause Nat} {b : Bool}
    (l : r ∈ f) (h : s ∈ f) (different : r ≠ s)
    (lr : (v,!b) ∈ r) (ls : (v,!b) ∈ s) (nr : (v,b) ∉ r) (ns : (v,b) ∉ s) :
    ¬ (BoundedPivot.phase (f,v) b).length ≤ 1 := by
  let rows := (BoundedPivot.localRows (f,v)).filter (fun c => decide ((v,b) ∉ c))
  have seen (c : Clause Nat) (live : c ∈ f) (lit : (v,!b) ∈ c) (off : (v,b) ∉ c) : c ∈ rows := by
    apply List.mem_filter.mpr
    refine ⟨List.mem_filter.mpr ⟨live,(SinglePairPivot.touches_iff ..).mpr ?_⟩,decide_eq_true off⟩
    cases b
    · exact Or.inr lit
    · exact Or.inl lit
  have phaseSize : (BoundedPivot.phase (f,v) b).length = rows.length := by
    rw [BoundedPivot.phase,CNF.restrict,List.length_map]
  rw [phaseSize]
  intro few
  have both : ([r,s] : List (Clause Nat)).Nodup := by simp [different]
  have enough := both.length_le_of_subset (l₂ := rows) (by
    intro c hc
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
    rcases hc with rfl | rfl
    · exact seen _ l lr nr
    · exact seen _ h ls ns)
  simp only [List.length_cons,List.length_nil] at enough
  omega

theorem resolution_fixed (n : Nat) : SinglePairPivot.prepare (input n) = input n := by
  have pick : SinglePairPivot.pick (input n) = none := by
    apply List.find?_eq_none.mpr
    intro v present
    obtain ⟨r,hr,b,hl⟩ := CNF.mem_vars.mp present
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hr
    obtain ⟨p,q,hp,hq,apart,lp,lq⟩ := literal_rows (List.mem_range.mp hi)
      (List.mem_map_of_mem (f := Prod.fst) hl) true
    have inP : clause n p ∈ input n := List.mem_map_of_mem (List.mem_range.mpr hp)
    have inQ : clause n q ∈ input n := List.mem_map_of_mem (List.mem_range.mpr hq)
    have notP : (v,false) ∉ clause n p := fun off => by
      have impossible := unique_polarity (clause_nodup n p) lp off
      contradiction
    have notQ : (v,false) ∉ clause n q := fun off => by
      have impossible := unique_polarity (clause_nodup n q) lq off
      contradiction
    intro eligible
    have many := phase_too_wide (v := v) (b := false) inP inQ
      (fun eq => apart (scope_index (congrArg names eq))) lp lq notP notQ
    exact many ((SinglePairPivot.eligible_iff _).mp eligible false)
  have one : SinglePairPivot.reduce (input n) = input n := by simp [SinglePairPivot.reduce,pick]
  unfold SinglePairPivot.prepare
  exact (Function.iterate_fixed one (_ : Nat))

theorem resolve_declines {n : Nat} (positive : 0 < n) : resolveOne (input n) = none := by
  have seen : clause n 0 ∈ input n := List.mem_map_of_mem (List.mem_range.mpr (by omega))
  have source : names (clause n 0) = (names (templateRow 0)).map (name n 0) :=
    row_names_at n 0 0 (by decide)
  have occurs (v : Nat) (h : v ∈ names (templateRow 0)) : name n 0 v ∈ (input n).vars := by
    have on : name n 0 v ∈ names (clause n 0) := source.symm ▸ List.mem_map_of_mem h
    obtain ⟨l,hl,num⟩ := List.mem_map.mp on
    exact num ▸ CNF.mem_vars.mpr ⟨clause n 0,seen,l.2,by cases l; exact hl⟩
  obtain ⟨v,hv,hi⟩ := row_private (r:=0) (by decide)
  have off : name n 0 0 ≠ name n 0 v := fun eq => by
    have zero := block_injective n 0 eq
    omega
  have unique : ([name n 0 0,name n 0 v] : Names).Nodup := by simp [off]
  have enough := unique.length_le_of_subset (l₂ := (input n).distinctVars) (by
    intro w hw
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl | rfl
    · exact CNF.mem_distinctVars.mpr (occurs 0 zero_hub)
    · exact CNF.mem_distinctVars.mpr (occurs v hv))
  have tooMany : ¬ (input n).distinctVars.length ≤ 1 := by
    simp only [List.length_cons,List.length_nil] at enough
    omega
  simp [resolveOne,resolution_fixed,finishResolution,tooMany]

theorem source_connected {n : Nat} {s t : Names}
    (hs : s ∈ (input n).map names) (ht : t ∈ (input n).map names) :
    ∃ a ∈ (input n).map names, ∃ b ∈ (input n).map names,
    ∃ c ∈ (input n).map names, ∃ d ∈ (input n).map names,
      Shares s a ∧ Shares a b ∧ Shares b c ∧ Shares c d ∧ Shares d t := by
  simp only [input,List.map_map] at hs ht ⊢
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hs
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp ht
  have rBound := List.mem_range.mp hr
  have qBound := List.mem_range.mp hq
  obtain ⟨i,hi,ra,rb⟩ := row_path (r:=r%40) (by omega)
  obtain ⟨j,hj,qa,qb⟩ := row_path (r:=q%40) (by omega)
  have seen (r : Nat) (h : r < 40*n) (c : Nat) (k : c < 40) :
      names (clause n (40*(r/40)+c)) ∈ (List.range (40*n)).map (names ∘ clause n) :=
    List.mem_map_of_mem (List.mem_range.mpr (by omega))
  have lift (g i j : Nat) (u : i < 40) (v : j < 40)
      (s : Shares (names (templateRow i)) (names (templateRow j))) :
      Shares (names (clause n (40*g+i))) (names (clause n (40*g+j))) := by
    obtain ⟨x,hl,hr⟩ := s
    rw [row_names_at n g i u,row_names_at n g j v]
    exact ⟨name n g x,List.mem_map_of_mem hl,List.mem_map_of_mem hr⟩
  refine ⟨_,seen r rBound i hi,_,seen r rBound 0 (by decide),
    _,seen q qBound 0 (by decide),_,seen q qBound j hj,?_,lift _ _ _ hi (by decide) rb,?_,?_,?_⟩
  · have h := lift (r/40) (r%40) i (by omega) hi ra
    have same : 40*(r/40)+r%40 = r := by omega
    rw [same] at h
    exact h
  · rw [row_names_at n (r/40) 0 (by decide),row_names_at n (q/40) 0 (by decide)]
    refine ⟨label (5*n+1) 0,?_,?_⟩ <;>
      exact List.mem_map.mpr ⟨0,zero_hub,rfl⟩
  · obtain ⟨x,left,right⟩ := lift (q/40) j 0 hj (by decide) qb
    exact ⟨x,right,left⟩
  · have h := lift (q/40) (q%40) j (by omega) hj qa
    have same : 40*(q/40)+q%40 = q := by omega
    rw [same] at h
    obtain ⟨x,left,right⟩ := h
    exact ⟨x,right,left⟩

theorem source_size (n : Nat) : (encCNF (input n)).length = (40*n)*(24*width (5*n+1)+31) := by
  have rowCost (r : Nat) (inside : r < 40*n) :
      (encList (encPair encNat encBool) (clause n r)).length = 12*width (5*n+1)+15 := by
    rw [length_encList]
    have each : (clause n r).map (fun l => 2*(encPair encNat encBool l).length+1) =
        (clause n r).map (fun _ => 4*width (5*n+1)+5) := by
      apply List.map_congr_left
      intro l live
      rw [length_encPair,clause_uniform inside l.1 (List.mem_map_of_mem (f := Prod.fst) live),
        encBool_apply,List.length_singleton]
      omega
    rw [each,List.map_const',List.sum_replicate,clause_size,nsmul_eq_mul]
    omega
  change (encList (encList (encPair encNat encBool)) ((List.range (40*n)).map (clause n))).length = _
  rw [length_encList,List.map_map]
  have same : (List.range (40*n)).map ((fun c => 2*(encList (encPair encNat encBool) c).length+1) ∘ clause n) =
      (List.range (40*n)).map (fun _ => 24*width (5*n+1)+31) := by
    apply List.map_congr_left
    intro r hr
    simp only [Function.comp_apply,rowCost r (List.mem_range.mp hr)]
    omega
  rw [same,List.map_const',List.sum_replicate,List.length_range,nsmul_eq_mul]
  rfl

end CanonicalResidual.SemanticSupport.PrivateWitness.Phases.Connector.Join.Sparse.Peak.Tagged.History.Family.Signed.Doubled
