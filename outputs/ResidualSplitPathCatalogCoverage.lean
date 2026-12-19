import ResidualSplitPathCatalog

namespace CanonicalResidual.SemanticSupport.SplitPath

open Cslib Cslib.Logic.PL
open SplitRetag (marked coded encoded_formula)
open SinglePairPivot (rowCount)
open BoundedInputResolution (opposite join without)
open ParityCatalog (RowsInto)

set_option maxRecDepth 9500
set_option maxHeartbeats 1850000

private theorem chosen_unique {f : CNF Nat} {v : Nat} {r : Clause Nat}
    (once : rowCount f (v,false) = 1) (seen : r ∈ f) (negativeBit : (v,false) ∈ r) :
    negative (f,v) = r := by
  let check := fun q : Clause Nat => q.contains (v,false)
  have amount : (f.filter check).length = 1 := by rw [← List.countP_eq_length_filter]; exact once
  obtain ⟨only,formula⟩ := List.length_eq_one_iff.mp amount
  have rOnly : r = only := by
    have keep : r ∈ f.filter check := List.mem_filter.mpr ⟨seen,List.contains_iff_mem.mpr negativeBit⟩
    rw [formula] at keep
    exact List.mem_singleton.mp keep
  unfold negative
  cases found : f.find? check with
  | none =>
    have miss := List.find?_eq_none.mp found r seen
    exact (miss (List.contains_iff_mem.mpr negativeBit)).elim
  | some row =>
    have keep : row ∈ f.filter check := List.mem_filter.mpr
      ⟨List.mem_of_find?_eq_some found,List.find?_some found⟩
    rw [formula] at keep
    exact (List.mem_singleton.mp keep).trans rOnly.symm

private theorem outgoing_unique {frame : Frame} {r : Clause Nat} {l : Literal Nat}
    (seen : l ∈ r) (positive : eligible (frame.1,l) = true)
    (only : ∀ q ∈ r,eligible (frame.1,q) = true → q = l) : outgoing (frame,r) = some l := by
  unfold outgoing
  cases found : r.find? (fun q => eligible (frame.1,q)) with
  | none =>
    have miss := List.find?_eq_none.mp found l seen
    exact (miss positive).elim
  | some q => rw [only q (List.mem_of_find?_eq_some found)
      (List.find?_some (p := fun k => eligible (frame.1,k)) found)]

private theorem without_absent (l : Literal Nat) (r : Clause Nat) (absent : l ∉ r) : without l r = r :=
  List.filter_eq_self.mpr fun _ hq => bne_iff_ne.mpr fun eq => absent (eq ▸ hq)

private def sectionTail (fresh : Nat → Nat) (j : Nat) (tail : Clause Nat) : Clause Nat :=
  match tail with
  | a::_::_::_ => [a,(fresh j,true)]
  | _ => tail

private theorem lead_present (fresh : Nat → Nat) (j : Nat) (carry : Literal Nat) (tail : Clause Nat) :
    carry :: sectionTail fresh j tail ∈ Clause.splitAux fresh j carry tail := by
  rcases tail with _ | ⟨a,_ | ⟨b,_ | ⟨c,rest⟩⟩⟩ <;> exact List.mem_cons_self

private theorem tail_avoids_incoming {fresh : Nat → Nat} (i j : Nat) (tail : Clause Nat)
    (apart : ∀ l ∈ tail,l.1 ≠ fresh i) : (fresh i,false) ∉ sectionTail fresh j tail := by
  rcases tail with _ | ⟨a,_ | ⟨b,_ | ⟨c,rest⟩⟩⟩
  · simp [sectionTail]
  · exact fun here => apart _ here rfl
  · exact fun here => apart _ here rfl
  · intro found
    simp only [sectionTail,List.mem_cons,List.not_mem_nil,or_false] at found
    rcases found with same | impossible
    · exact apart a List.mem_cons_self (congrArg Prod.fst same).symm
    · exact Bool.false_ne_true (congrArg Prod.snd impossible)

private theorem finished {frame : Frame} {current summary : Clause Nat} {n : Nat}
    (quiet : ∀ l ∈ current,eligible (frame.1,l) = false) :
    step^[n] (frame,current,summary) = (frame,current,summary) := by
  have halt : outgoing (frame,current) = none :=
    List.find?_eq_none.mpr (fun l hl => Bool.eq_false_iff.mp (quiet l hl))
  have same : step (frame,current,summary) = (frame,current,summary) := by simp [step,halt]
  exact Function.iterate_fixed same n

private theorem trace_rest (f : CNF Nat) (fresh : Nat ↪ Nat) (j : Nat) (carry : Literal Nat)
    (tail carried current summary : Clause Nat) (n : Nat)
    (threshold : tail.length-2 ≤ n)
    (quietCarry : eligible ((prepare f).1,carry) = false)
    (quietTail : ∀ l ∈ tail,eligible ((prepare f).1,l) = false)
    (neTail : ∀ l ∈ tail,∀ i,l.1 ≠ fresh i)
    (nePrefix : ∀ l ∈ carried,∀ i,j ≤ i → l.1 ≠ fresh i)
    (links : ∀ k < tail.length-2,∀ b : Bool,rowCount f (fresh (j+k),b) = 1)
    (placed : RowsInto (Clause.splitAux fresh j carry tail) f)
    (raw : (carry :: sectionTail fresh j tail).Perm current)
    (accumulated : (carried ++ sectionTail fresh j tail).Perm summary) :
    (carried ++ tail).Perm (step^[n] (prepare f,current,summary)).2.2 := by
  by_cases small : tail.length ≤ 2
  · have last : sectionTail fresh j tail = tail := by
      rcases tail with _ | ⟨a,_ | ⟨b,_ | ⟨c,rest⟩⟩⟩
      · rfl
      · rfl
      · rfl
      · simp at small
    have none (l : Literal Nat) (hl : l ∈ current) : eligible ((prepare f).1,l) = false := by
      have old := raw.mem_iff.mpr hl
      rw [last] at old
      exact (List.mem_cons.mp old).elim (fun eq => eq ▸ quietCarry) (quietTail l)
    rw [finished none]
    simpa [last] using accumulated
  · obtain ⟨a,b,c,rest,rfl⟩ : ∃ a b c rest,tail = a::b::c::rest := by
      rcases tail with _ | ⟨a,_ | ⟨b,_ | ⟨c,rest⟩⟩⟩
      · simp at small
      · simp at small
      · simp at small
      · exact ⟨a,b,c,rest,rfl⟩
    let pivot : Literal Nat := (fresh j,true)
    let nextPart := sectionTail fresh (j+1) (b::c::rest)
    have count (sgn : Bool) : rowCount f (fresh j,sgn) = 1 := by
      have positive : 0 < (a::b::c::rest).length-2 := by simp
      simpa using links 0 positive sgn
    have hasNext : pivot.1 ∈ candidates f := by
      obtain ⟨r,seen,hit⟩ := List.countP_pos_iff.mp (show 0 < rowCount f (fresh j,true) by rw [count]; decide)
      have used := CNF.mem_vars.mpr ⟨r,seen,true,List.contains_iff_mem.mp hit⟩
      exact candidates_exact.mpr ⟨CNF.mem_distinctVars.mpr used,by simp [pivot,marked,count]⟩
    have spelling : ([carry,a,pivot] : Clause Nat).Perm current := raw
    have selected : outgoing (prepare f,current) = some pivot := by
      apply outgoing_unique (spelling.mem_iff.mp (by simp))
      · simpa [prepare,eligible,pivot,List.contains_iff_mem] using hasNext
      · intro l hl ok
        have notPayload := quietTail a List.mem_cons_self
        have used := spelling.mem_iff.mpr hl
        simp only [List.mem_cons,List.not_mem_nil,or_false] at used
        rcases used with rfl | rfl | rfl
        · rw [quietCarry] at ok
          contradiction
        · rw [notPayload] at ok
          contradiction
        · rfl
    have remaining : RowsInto (Clause.splitAux fresh (j+1) (opposite pivot) (b::c::rest)) f :=
      fun r hr => placed r (List.mem_cons_of_mem _ hr)
    obtain ⟨neighbor,inF,showNeighbor⟩ := remaining (opposite pivot :: nextPart)
      (lead_present fresh (j+1) (opposite pivot) (b::c::rest))
    have nextHas : opposite pivot ∈ neighbor := showNeighbor.mem_iff.mp List.mem_cons_self
    have matched : partner (prepare f,pivot) = neighbor := by
      rw [lookup_prepared hasNext]
      exact chosen_unique (count false) inF nextHas
    have accum : (carried ++ [a,pivot]).Perm summary := accumulated
    have pivotThere : pivot ∈ summary := accum.mem_iff.mp (by simp)
    have advanceNow : step (prepare f,current,summary) = (prepare f,neighbor,join summary neighbor pivot) := by
      simp [step,selected,splice,matched,pivotThere,nextHas]
    have notInPrefix : pivot ∉ carried ++ [a] := by
      intro hit
      rcases List.mem_append.mp hit with fromPrefix | fromA
      · exact nePrefix pivot fromPrefix j le_rfl rfl
      · obtain same : pivot = a := List.mem_singleton.mp fromA
        exact neTail a List.mem_cons_self j (congrArg Prod.fst same).symm
    have leftPart : (carried ++ [a]).Perm (without pivot summary) := by
      have equal : without pivot (carried ++ [a,pivot]) = carried ++ [a] := by
        rw [show carried ++ [a,pivot] = (carried ++ [a]) ++ [pivot] from by simp [List.append_assoc]]
        change ((carried ++ [a]) ++ [pivot]).filter (· != pivot) = carried ++ [a]
        rw [List.filter_append,show (carried ++ [a]).filter (· != pivot) = carried ++ [a]
          from without_absent _ _ notInPrefix]
        simp
      have filtered := accum.filter (· != pivot)
      change (without pivot (carried ++ [a,pivot])).Perm (without pivot summary) at filtered
      rwa [equal] at filtered
    have notInRight : opposite pivot ∉ nextPart := tail_avoids_incoming j (j+1) (b::c::rest)
      (fun l hl => neTail l (List.mem_cons_of_mem _ hl) j)
    have rightPart : nextPart.Perm (without (opposite pivot) neighbor) := by
      have filtered := showNeighbor.filter (· != opposite pivot)
      change (without (opposite pivot) (opposite pivot :: nextPart)).Perm _ at filtered
      rw [show without (opposite pivot) (opposite pivot :: nextPart) = nextPart from by
        have restOnly := without_absent (opposite pivot) nextPart notInRight
        simpa only [without,List.filter_cons,bne_self_eq_false,Bool.false_eq_true,ite_false] using restOnly] at filtered
      exact filtered
    obtain ⟨remainingFuel,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by
      have pos : 0 < (a::b::c::rest).length-2 := by simp
      omega : n ≠ 0)
    rw [Function.iterate_succ_apply,advanceNow]
    have recurse := trace_rest f fresh (j+1) (opposite pivot) (b::c::rest)
      (carried ++ [a]) neighbor (join summary neighbor pivot) remainingFuel (by simp at threshold ⊢; omega)
      (by simp [eligible,opposite,pivot])
      (fun l hl => quietTail l (List.mem_cons_of_mem _ hl))
      (fun l hl => neTail l (List.mem_cons_of_mem _ hl))
      (fun l hl i hi => (List.mem_append.mp hl).elim (fun hp => nePrefix l hp i (by omega))
        (fun ha => (List.mem_singleton.mp ha).symm ▸ neTail a List.mem_cons_self i))
      (fun k hk sign => by
        have shift := links (k+1) (by simp at hk ⊢; omega) sign
        simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using shift)
      remaining showNeighbor (leftPart.append rightPart)
    simpa [List.append_assoc] using recurse
termination_by tail.length
decreasing_by
  subst tail
  simp

private theorem coded_as_split (name : SplitRetag.SplitName ↪ Nat) (i : Nat) (r : Clause Nat) :
    coded name i r = Clause.split3 (fun j => name (.inr (i,j))) 0 (r.relabel (name ∘ Sum.inl)) := by
  rw [coded,SplitRetag.split3_relabel,SplitRetag.relabel_comp]
  rfl

theorem source_reappears {f source : CNF Nat} (name : SplitRetag.SplitName ↪ Nat)
    (placed : RowsInto (source.to3CNF.relabel name) f)
    (links : ∀ i : Nat,∀ r,source[i]? = some r → ∀ j < r.length-3,∀ b : Bool,
      rowCount f (name (.inr (i,j)),b) = 1)
    (ports : ∀ v ∈ source.vars,marked f (name (.inl v)) = false) :
    RowsInto (source.relabel (name ∘ Sum.inl)) (materialize f) := by
  intro r hr
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hr
  obtain ⟨i,hi,eq⟩ := List.mem_iff_getElem.mp hs
  have atI := List.getElem?_eq_some_iff.mpr ⟨hi,eq⟩
  have indexed : (s,i) ∈ source.zipIdx := List.mem_zipIdx_iff_getElem?.mpr atI
  let fresh : Nat ↪ Nat := ⟨fun j => name (.inr (i,j)),fun _ _ h =>
    (Prod.mk.inj (Sum.inr.inj (name.injective h))).2⟩
  have block : RowsInto (Clause.split3 fresh 0 (s.relabel (name ∘ Sum.inl))) f := by
    change RowsInto (Clause.split3 (fun j => name (.inr (i,j))) 0 (s.relabel (name ∘ Sum.inl))) f
    rw [← coded_as_split name i s]
    rw [← encoded_formula] at placed
    exact fun piece onBlock => placed piece (List.mem_flatMap.mpr ⟨(s,i),indexed,onBlock⟩)
  have budget : s.length-3 ≤ (plan f).1 := by
    have offered (j : Nat) (hj : j ∈ List.range (s.length-3)) : fresh j ∈ candidates f := by
      have counts := links i s atI j (List.mem_range.mp hj)
      have pos : 0 < rowCount f (fresh j,true) := by
        have exactly := counts true
        change rowCount f (fresh j,true) = 1 at exactly
        omega
      obtain ⟨p,hp,hit⟩ := List.countP_pos_iff.mp pos
      refine candidates_exact.mpr ⟨CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr
        ⟨p,hp,true,List.contains_iff_mem.mp hit⟩),?_⟩
      change (rowCount f (name (.inr (i,j)),false) == 1 &&
        rowCount f (name (.inr (i,j)),true) == 1) = true
      simp only [counts,beq_self_eq_true,Bool.true_and]
    have all : (List.range (s.length-3)).map fresh ⊆ candidates f := by
      intro x hx
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hx
      exact offered j hj
    have nodup : ((List.range (s.length-3)).map fresh).Nodup :=
      List.nodup_range.map fresh.injective
    simpa [plan,prepare] using nodup.length_le_of_subset all
  have off (l : Literal Nat) (seen : l ∈ s.relabel (name ∘ Sum.inl)) (j : Nat) : l.1 ≠ fresh j := by
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp seen
    exact fun eq => Sum.inl_ne_inr (name.injective eq)
  have quiet (l : Literal Nat) (seen : l ∈ s.relabel (name ∘ Sum.inl)) : eligible ((prepare f).1,l) = false := by
    obtain ⟨⟨v,b⟩,used,rfl⟩ := List.mem_map.mp seen
    have mark := ports v (CNF.mem_vars.mpr ⟨s,hs,b,used⟩)
    have missing : name (.inl v) ∉ candidates f := by simp [candidates_exact,mark]
    simp [eligible,prepare,missing]
  rcases s with _ | ⟨a,tail⟩
  · obtain ⟨q,hq,eq⟩ := block [] List.mem_cons_self
    exact ⟨q,List.mem_append_left _ hq,eq⟩
  · let first := Prod.map (name ∘ Sum.inl) id a
    let rest := Clause.relabel (name ∘ Sum.inl) tail
    have w : rest.length-2 ≤ (plan f).1 := by
      simp only [List.length_cons] at budget
      simp only [rest,Clause.length_relabel]
      omega
    obtain ⟨seed,used,firstRow⟩ := block (first :: sectionTail fresh 0 rest) (lead_present _ _ _ _)
    have result := trace_rest f fresh 0 first rest [first] seed seed (plan f).1 w
      (quiet first List.mem_cons_self) (fun l hl => quiet l (List.mem_cons_of_mem _ hl))
      (fun l hl => off l (List.mem_cons_of_mem _ hl)) (by
        intro l hl j _
        obtain rfl : l = first := List.mem_singleton.mp hl
        exact off first List.mem_cons_self j)
      (fun j hj b => by
        have small : j < (a::tail).length-3 := by
          simp only [rest,Clause.length_relabel] at hj
          simp only [List.length_cons]
          omega
        rw [Nat.zero_add]
        change rowCount f (name (.inr (i,j)),b) = 1
        exact links i (a::tail) atI j small b)
      block firstRow firstRow
    exact ⟨follow (plan f,seed),List.mem_append_right _ (List.mem_map_of_mem used),result⟩

theorem attempt_rejects_recovered_core {f source : CNF Nat} (name : SplitRetag.SplitName ↪ Nat)
    (placed : RowsInto (source.to3CNF.relabel name) f)
    (links : ∀ i : Nat,∀ r,source[i]? = some r → ∀ j < r.length-3,∀ b : Bool,
      rowCount f (name (.inr (i,j)),b) = 1)
    (ports : ∀ v ∈ source.vars,marked f (name (.inl v)) = false)
    (rejected : ParityCatalog.attempt (source.relabel (name ∘ Sum.inl)) = some false) :
    attempt f = some false :=
  ParityCatalog.reject_mono (source_reappears name placed links ports) rejected

end CanonicalResidual.SemanticSupport.SplitPath
