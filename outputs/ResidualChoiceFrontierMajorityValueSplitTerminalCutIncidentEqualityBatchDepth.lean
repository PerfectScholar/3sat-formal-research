import ResidualChoiceFrontierMajorityValueSplitTerminalCutIncidentEqualityBatchDepthStep

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.IncidentEquality.Batch.DepthChain

open SignedSharing (Source rowHolds)
open Function

theorem step_next (k n t : Nat) : step (query k (n+1) t) = query (k+1) n (collapse k t) := by
  simp [step,select_next]

theorem iterate_suffix (k count rest t : Nat) :
    ∃ pin, step^[count] (query k (count+rest) t) = query (k+count) rest pin := by
  induction count generalizing k t with
  | zero => exact ⟨t,by simp⟩
  | succ count ih =>
    have e : count+1+rest = count+rest+1 := by omega
    rw [e,Function.iterate_succ_apply,step_next]
    obtain ⟨pin,same⟩ := ih (k+1) (collapse k t)
    exact ⟨pin,by simpa only [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using same⟩

theorem stage_after {k n t d : Nat} (dle : d ≤ n) :
    ∃ pin, step^[d] (query k n t) = query (k+d) (n-d) pin := by
  have h := iterate_suffix k d (n-d) t
  have same : d+(n-d) = n := by omega
  rwa [same] at h

theorem rows_after {k n t d : Nat} (dle : d ≤ n) :
    (step^[d] (query k n t)).1.length = 2*(n-d) := by
  obtain ⟨_,shape⟩ := stage_after (k := k) (t := t) dle
  rw [shape]
  exact rows_length .. 

theorem rounds_exact (k n t : Nat) :
    (∀ d < n,select (step^[d] (query k n t)) ≠ none) ∧ select (step^[n] (query k n t)) = none := by
  constructor
  · intro d hd
    obtain ⟨pin,shape⟩ := stage_after (k := k) (t := t) hd.le
    rw [shape]
    cases left : n-d with
    | zero => omega
    | succ j => simp [select_next]
  · obtain ⟨pin,shape⟩ := stage_after (k := k) (t := t) (Nat.le_refl n)
    rw [shape,Nat.sub_self,empty_fixed]

theorem last_pin_state {k n d : Nat} (before : d ≤ n) :
    step^[d] (query k (n+1) (vertex (k+n))) = query (k+d) (n+1-d) (vertex (k+n)) := by
  induction d generalizing k n with
  | zero => simp
  | succ d ih =>
    cases n with
    | zero => omega
    | succ n =>
      have different : vertex (k+(n+1)) ≠ vertex k := by unfold vertex; omega
      have unchanged : collapse k (vertex (k+(n+1))) = vertex (k+(n+1)) := by
        simp [collapse,different]
      rw [Function.iterate_succ_apply,step_next,unchanged]
      have shift : k+(n+1) = k+1+n := by omega
      rw [shift]
      have trace := ih (k := k+1) (n := n) (by omega)
      have kShift : k+1+d = k+(d+1) := by omega
      have nShift : n+1-d = n+1+1-(d+1) := by omega
      simpa only [kShift,nShift] using trace

theorem last_pin_merges (k n : Nat) :
    step^[n+1] (query k (n+1) (vertex (k+n))) = ([],0,0) := by
  rw [Function.iterate_succ_apply',last_pin_state (Nat.le_refl n)]
  have left : n+1-n = 1 := by omega
  rw [left,step_next]
  simp [query,rows,collapse]


private theorem advance_unstopped (q : Query) (n : Nat)
    (active : ∀ d < n,select (step^[d] q) ≠ none) :
    advance^[n] (q,false) = (step^[n] q,false) := by
  induction n with
  | zero => rfl
  | succ d ih =>
    have h := ih (fun i iLt => active i (by omega))
    rw [Function.iterate_succ_apply',h,Function.iterate_succ_apply']
    cases answer : select (step^[d] q) with
    | none => exact (active d (by omega) answer).elim
    | some out => simp [advance,step,answer]

theorem execution_first_stop (k n t : Nat) :
    (∀ d ≤ n,(advance^[d] (query k n t,false)).2 = false) ∧
      (advance^[n+1] (query k n t,false)).2 = true := by
  have bound := rounds_exact k n t
  constructor
  · intro d dle
    rw [advance_unstopped (query k n t) d (fun i ilt => bound.1 i (by omega))]
  · rw [Function.iterate_succ_apply',advance_unstopped _ _ bound.1]
    simp [advance,bound.2]

def rowVolume : Nat → Query → Nat
  | 0, _ => 0
  | n+1, q => q.1.length + rowVolume n (step q)

theorem row_volume_exact (k n t : Nat) : rowVolume n (query k n t) = n*(n+1) := by
  induction n generalizing k t with
  | zero => rfl
  | succ n ih =>
    rw [rowVolume,step_next,ih]
    change (rows k (n+1)).length + n*(n+1) = (n+1)*(n+1+1)
    rw [rows_length]
    ring

theorem conditional_equality (a : Nat → Bool) (root input next middle : Nat)
    (first : rowHolds (root,middle,next) a) (second : rowHolds (next,input,middle) a) :
    a root = a input → a root = a next := by
  intro known
  exact Ports.wire_eq (first.elim Or.inr Or.inl) (second.imp (fun h => h.trans known.symm) id)

theorem all_vertices_forced {k n : Nat} {a : Nat → Bool} (source : Source (rows k n) a) :
    ∀ i,k ≤ i → i < k+n → a 0 = a (vertex i) := by
  have stepAt (i : Nat) (lo : k ≤ i) (hi : i < k+n) (old : a 0 = a (previous k i)) :
      a 0 = a (vertex i) := by
    have ahead : upper i ∈ rows k n := mem_rows.mpr ⟨i,lo,hi,Or.inl rfl⟩
    have behind : lower k i ∈ rows k n := mem_rows.mpr ⟨i,lo,hi,Or.inr rfl⟩
    exact conditional_equality a 0 (previous k i) (vertex i) (auxiliary i)
      (source _ ahead) (source _ behind) old
  have byDistance (d : Nat) (inside : d < n) : a 0 = a (vertex (k+d)) := by
    induction d with
    | zero =>
      apply stepAt (k+0) (by omega) (by omega)
      simp [previous]
    | succ d ih =>
      apply stepAt (k+(d+1)) (by omega) (by omega)
      have diff : k+(d+1) ≠ k := by omega
      have prev : k+(d+1)-1 = k+d := by omega
      simpa [previous,diff,prev] using ih (by omega)
  intro i lo hi
  have e : k+(i-k) = i := by omega
  exact e ▸ byDistance (i-k) (by omega)

theorem last_pin_rejected (k n : Nat) : ¬ Pinned (query k (n+1) (vertex (k+n))) := by
  rintro ⟨a,source,one,zero⟩
  have implies := all_vertices_forced source (k+n) (by omega) (by omega)
  exact Bool.noConfusion (one.symm.trans (implies.trans zero))

def independentRows (n : Nat) : SignedSharing.Form :=
  reciprocalFamily ((List.range n).map fun i => (3*i,3*i+1,3*i+2))

theorem independent_rows_length (n : Nat) : (independentRows n).length = (rows 0 n).length := by
  have pairs (ws : List SignedSharing.Triple) : (reciprocalFamily ws).length = 2*ws.length := by
    induction ws with
    | nil => rfl
    | cons r rest ih =>
      change ([r,exchanged r] ++ reciprocalFamily rest).length = 2*(rest.length+1)
      rw [List.length_append,ih]
      simp
      omega
  unfold independentRows
  rw [pairs,List.length_map,List.length_range,rows_length]

theorem independent_rows_one_round (n : Nat) (pins : Nat × Nat) :
    (step (independentRows n,pins)).1 = [] := by
  apply reciprocal_family_one_round
  intro r h
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
  change 3*i ≠ 3*i+1
  omega

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.IncidentEquality.Batch.DepthChain
