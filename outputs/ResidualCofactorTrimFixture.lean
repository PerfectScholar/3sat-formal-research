import ResidualCofactorBlockNative

/-! One retained consequence removes an arbitrary chain of connections between hidden names. -/
namespace CanonicalResidual.PhaseJoin.Cofactor.TrimFixture

open Cslib.Logic.PL
open Blocks (active Closed ready)

def hiddenName (i : Nat) : Nat := 2*i+2
def retainedName (i : Nat) : Nat := 2*i+3
def hidden (n : Nat) : List Nat := (List.range n).map hiddenName

def guard : CNF Nat := [[(0,true),(1,false)],[(0,true),(1,true)]]

def pair (i : Nat) : CNF Nat :=
  [[(hiddenName i,false),(retainedName i,true)],[(hiddenName i,true),(retainedName i,false)]]

def pairRows (n : Nat) : CNF Nat := (List.range n).flatMap pair

def link (i : Nat) : Clause Nat := [(0,true),(hiddenName i,true),(hiddenName (i+1),true)]
def links (n : Nat) : CNF Nat := (List.range (n-1)).map link

def request (n : Nat) : Trim.Query := (guard ++ pairRows n ++ links n,hidden n)

theorem member_hidden {i n : Nat} (h : i < n) : hiddenName i ∈ hidden n :=
  List.mem_map_of_mem (List.mem_range.mpr h)

private theorem not_retained (n i : Nat) : retainedName i ∉ hidden n := by
  intro hit
  obtain ⟨j,_,eq⟩ := List.mem_map.mp hit
  unfold hiddenName retainedName at eq
  omega

private theorem not_small (n v : Nat) (small : v < 2) : v ∉ hidden n := by
  intro hit
  obtain ⟨i,_,eq⟩ := List.mem_map.mp hit
  unfold hiddenName at eq
  omega

private theorem guard_clear (n : Nat) {r : Clause Nat} (used : r ∈ guard) :
    ∀ l ∈ r, l.1 ∉ hidden n := by
  simp only [guard,List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with rfl | rfl
  all_goals
    intro l hl
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
    rcases hl with rfl | rfl <;> exact not_small n _ (by decide)

private theorem pair_touches {n : Nat} {r : Clause Nat} (used : r ∈ pairRows n) :
    TwoTerminal.touches (hidden n) r = true := by
  obtain ⟨i,hi,inside⟩ := List.mem_flatMap.mp used
  have own := member_hidden (List.mem_range.mp hi)
  apply (TwoTerminal.touches_iff ..).mpr
  simp only [pair,List.mem_cons,List.not_mem_nil,or_false] at inside
  rcases inside with rfl | rfl
  · exact ⟨(hiddenName i,false),by simp,own⟩
  · exact ⟨(hiddenName i,true),by simp,own⟩

private theorem link_touches {n : Nat} {r : Clause Nat} (used : r ∈ links n) :
    TwoTerminal.touches (hidden n) r = true := by
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp used
  have cap := List.mem_range.mp hi
  exact (TwoTerminal.touches_iff ..).mpr ⟨(hiddenName i,true),by simp [link],member_hidden (by omega)⟩

private theorem header_model (n : Nat) (a : Nat → Bool) (yes : a 0 = true) :
    (Trim.header (request n)).eval a = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r found
  obtain ⟨source,clear⟩ := TwoTerminal.mem_outside.mp found
  change r ∈ guard ++ pairRows n ++ links n at source
  have inGuard : r ∈ guard := by
    rcases List.mem_append.mp source with earlier | later
    · rcases List.mem_append.mp earlier with h | h
      · exact h
      · obtain ⟨l,hr,hit⟩ := (TwoTerminal.touches_iff ..).mp (pair_touches h)
        exact (clear l hr hit).elim
    · obtain ⟨l,hr,hit⟩ := (TwoTerminal.touches_iff ..).mp (link_touches later)
      exact (clear l hr hit).elim
  exact (Clause.eval_eq_true_iff ..).mpr ⟨(0,true),by
    rcases (show r = [(0,true),(1,false)] ∨ r = [(0,true),(1,true)] by simpa [guard] using inGuard) with rfl | rfl <;> simp,
    yes⟩

private theorem guard_in_header (n : Nat) : guard ⊆ Trim.header (request n) := fun _ h =>
  TwoTerminal.mem_outside.mpr ⟨List.mem_append_left _ (List.mem_append_left _ h),guard_clear n h⟩

private theorem guard_certified : AffineCertificate.certifies guard [(0,true)] = true := by decide +kernel

theorem link_erased {n i : Nat} (inside : i < n-1) : Trim.stay (request n) (link i) = false := by
  have hit := link_touches (List.mem_map_of_mem (List.mem_range.mpr inside) : link i ∈ links n)
  have first := member_hidden (n := n) (i := i) (by omega)
  have next := member_hidden (n := n) (i := i+1) (by omega)
  have remains : Trim.visible (hidden n) (link i) = [(0,true)] := by
    simp [Trim.visible,link,first,next,not_small n 0 (by decide)]
  have proved := ConsequenceClosure.certifies_mono (guard_in_header n) guard_certified
  change (!TwoTerminal.touches (hidden n) (link i) ||
    !AffineCertificate.certifies (Trim.header (request n)) (Trim.visible (hidden n) (link i))) = false
  simp [hit,remains,proved]

private theorem pair_kept {n : Nat} {r : Clause Nat} (seen : r ∈ pairRows n) : Trim.stay (request n) r = true := by
  obtain ⟨i,inRange,part⟩ := List.mem_flatMap.mp seen
  have localName := member_hidden (List.mem_range.mp inRange)
  have off := not_retained n i
  have option : ∃ bit : Bool, Trim.visible (hidden n) r = [(retainedName i,bit)] := by
    simp only [pair,List.mem_cons,List.not_mem_nil,or_false] at part
    rcases part with rfl | rfl
    · exact ⟨true,by simp [Trim.visible,localName,off]⟩
    · exact ⟨false,by simp [Trim.visible,localName,off]⟩
  obtain ⟨bit,shape⟩ := option
  let a (v : Nat) := if v = retainedName i then !bit else true
  have atZero : a 0 = true := by simp [a,retainedName]
  have rejected : AffineCertificate.certifies (Trim.header (request n)) (Trim.visible (hidden n) r) = false := by
    apply Bool.eq_false_iff.mpr
    intro check
    have value := AffineCertificate.certifies_sound check (header_model n a atZero)
    rw [shape] at value
    cases bit <;> simp [Clause.eval,Literal.eval,a] at value
  change (!TwoTerminal.touches (hidden n) r ||
    !AffineCertificate.certifies (Trim.header (request n)) (Trim.visible (hidden n) r)) = true
  simp [rejected]

theorem prune_shape (n : Nat) : Trim.prune (request n) = guard ++ pairRows n := by
  change ((guard ++ pairRows n ++ links n).filter (Trim.stay (request n))) = _
  simp only [List.filter_append]
  have keptGuard : guard.filter (Trim.stay (request n)) = guard := by
    apply List.filter_eq_self.2
    intro r member
    have yes := (List.mem_filter.mp (guard_in_header n member)).2
    change (!TwoTerminal.touches (hidden n) r) = true at yes
    change (!TwoTerminal.touches (hidden n) r || _) = true
    simp [yes]
  have keptPairs : (pairRows n).filter (Trim.stay (request n)) = pairRows n :=
    List.filter_eq_self.2 (fun _ h => pair_kept h)
  have erasedLinks : (links n).filter (Trim.stay (request n)) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro r used
    obtain ⟨found,still⟩ := List.mem_filter.mp used
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp found
    simp [link_erased (List.mem_range.mp hi)] at still
  rw [keptGuard,keptPairs,erasedLinks,List.append_nil]

private theorem original_active {n i : Nat} (h : i < n) : hiddenName i ∈ active (request n) := by
  have row : [(hiddenName i,false),(retainedName i,true)] ∈ pairRows n :=
    List.mem_flatMap.mpr ⟨i,List.mem_range.mpr h,by simp [pair]⟩
  apply Blocks.mem_active.mpr
  exact ⟨CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨_,List.mem_append_left _ (List.mem_append_right _ row),false,
    by simp⟩),member_hidden h⟩

theorem original_block_size {n : Nat} {b : List Nat} (closed : Closed (request n) b) (first : hiddenName 0 ∈ b) :
    n ≤ b.length := by
  have all (i : Nat) (h : i < n) : hiddenName i ∈ b := by
    induction i with
    | zero => exact first
    | succ i ih =>
      have linkIn : link i ∈ (request n).1 := List.mem_append_right _ (List.mem_map_of_mem (List.mem_range.mpr (by omega)))
      have localRow : link i ∈ TwoTerminal.localRows (request n).1 b :=
        TwoTerminal.mem_local.mpr ⟨linkIn,(hiddenName i,true),by simp [link],ih (by omega)⟩
      exact closed _ localRow (hiddenName (i+1),true) (by simp [link]) (member_hidden h)
  have cover : (hidden n).toFinset ⊆ b.toFinset := by
    intro v h
    obtain ⟨i,inside,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
    exact List.mem_toFinset.mpr (all i (List.mem_range.mp inside))
  have uniq : (hidden n).Nodup := List.Nodup.map (fun a b eq => by unfold hiddenName at eq; omega) List.nodup_range
  have count := (Finset.card_le_card cover).trans (List.toFinset_card_le b)
  rw [List.toFinset_card_of_nodup uniq] at count
  simpa [hidden] using count

theorem original_refused {n k : Nat} (over : k < n) : ready k (request n) = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  obtain ⟨b,member,first⟩ := Blocks.block_cover (k := k) (original_active (n := n) (i := 0) (by omega))
  obtain ⟨small,closed⟩ := Blocks.ready_block ok member
  have enough := original_block_size closed first
  omega

private theorem singleton_closed {n : Nat} (v : Nat) (own : v ∈ hidden n) : Closed (Blocks.prepare (request n)) [v] := by
  intro r localRow l hl off
  obtain ⟨source,t,ht,pivot⟩ := TwoTerminal.mem_local.mp localRow
  change r ∈ Trim.prune (request n) at source
  rw [prune_shape] at source
  have eqPivot := List.mem_singleton.mp pivot
  rcases List.mem_append.mp source with guardRow | linked
  · exact (guard_clear n guardRow l hl off).elim
  · obtain ⟨i,_,hr⟩ := List.mem_flatMap.mp linked
    have relevant {r' : Clause Nat} {other : Literal Nat} (inPair : r' ∈ pair i) (literal : other ∈ r')
        (hiddenHere : other.1 ∈ hidden n) : other.1 = hiddenName i := by
      simp only [pair,List.mem_cons,List.not_mem_nil,or_false] at inPair
      rcases inPair with rfl | rfl
      all_goals
        simp only [List.mem_cons,List.not_mem_nil,or_false] at literal
        rcases literal with rfl | rfl
        · rfl
        · exact (not_retained n i hiddenHere).elim
    have same := relevant hr hl off
    have neighbor := relevant hr ht (eqPivot.symm ▸ own)
    exact List.mem_singleton.mpr (same.trans (neighbor.symm.trans eqPivot))

theorem trimmed_ready (n : Nat) : ready 1 (Blocks.prepare (request n)) = true := by
  apply List.all_eq_true.mpr
  intro b member
  obtain ⟨v,hv,rfl⟩ := Blocks.block_cases member
  let q := Blocks.prepare (request n)
  have on : v ∈ Blocks.offer 1 q v := (Blocks.offer_mem hv).mpr (Blocks.reach_active hv 1).1
  have cl := singleton_closed (n := n) v (Blocks.mem_active.mp hv).2
  have bound : Blocks.offer 1 q v ⊆ [v] := by
    intro w seen
    have path : w ∈ Blocks.reach 1 q v := (Blocks.offer_mem hv).mp seen
    have step : Blocks.reach 1 q v = Blocks.grow q [v] := Blocks.reach_succ 0 q v
    rw [step] at path
    exact (Blocks.closed_iff.mp cl) path
  have eq : Blocks.offer 1 q v = [v] := by
    have scope : (Blocks.offer 1 q v).toFinset ⊆ ([v] : List Nat).toFinset :=
      fun _ h => List.mem_toFinset.mpr (bound (List.mem_toFinset.mp h))
    have size := (Finset.card_le_card scope).trans (List.toFinset_card_le [v])
    have uniq : (Blocks.offer 1 q v).Nodup := ((CNF.nodup_distinctVars _).filter _).filter _
    rw [List.toFinset_card_of_nodup uniq] at size
    change (Blocks.offer 1 q v).length ≤ 1 at size
    cases h : Blocks.offer 1 q v with
    | nil => simp [h] at on
    | cons w rest =>
      have atMost : rest.length = 0 := by simp only [h,List.length_cons] at size; omega
      have empty := List.length_eq_zero_iff.mp atMost
      have same : v = w := by simpa [h,empty] using on
      simp [empty,same]
  exact Blocks.check_iff.mpr (by rw [eq]; exact ⟨by simp,cl⟩)

theorem all_chains_compile (n : Nat) : (Blocks.compile 1 (request n)).isSome = true := by
  simp [Blocks.compile,trimmed_ready n]

theorem no_guard_refused : Blocks.compile 1 (pairRows 5 ++ links 5,hidden 5) = none := by
  decide +kernel

private def fan (n : Nat) : CNF Nat := (List.range n).flatMap fun i =>
  [[(0,true),(i+1,true)],[(0,false),(i+1,true)]]

theorem singleton_projection_scope_lower (n : Nat) :
    n ≤ (Bucket.factorNames (Blocks.factor 1 (fan n,[0]))).length := by
  let f := Blocks.factor 1 (fan n,[0])
  let g := Blocks.phase (fan n,[0]) []
  have lower : (Finset.range (n+1)).erase 0 ⊆ (Bucket.factorNames f).toFinset := by
    intro v present
    obtain ⟨off,live⟩ := Finset.mem_erase.mp present
    have lt := Finset.mem_range.mp live
    have row : [(0,true),(v,true)] ∈ fan n := by
      refine List.mem_flatMap.mpr ⟨v-1,List.mem_range.mpr (by omega),?_⟩
      simp [show v-1+1 = v by omega]
    have remain : [(v,true)] ∈ g := by
      apply List.mem_map.mpr
      exact ⟨[(0,true),(v,true)],List.mem_filter.mpr ⟨row,by simp [Blocks.settled,TernaryTable.assignment,off]⟩,
        by simp [Trim.visible,off]⟩
    have branch : g ∈ f.2 := List.mem_map_of_mem (show ([] : List Nat) ∈ TernaryTable.samples 1 [0] by decide)
    exact List.mem_toFinset.mpr (List.mem_append_right _ (List.mem_flatMap.mpr
      ⟨g,branch,CNF.mem_vars.mpr ⟨[(v,true)],remain,true,by simp⟩⟩))
  have count := (Finset.card_le_card lower).trans (List.toFinset_card_le (Bucket.factorNames f))
  have zero : 0 ∈ Finset.range (n+1) := Finset.mem_range.mpr (by omega)
  rw [Finset.card_erase_of_mem zero,Finset.card_range] at count
  change n ≤ (Bucket.factorNames f).length
  omega

end CanonicalResidual.PhaseJoin.Cofactor.TrimFixture

#print axioms CanonicalResidual.PhaseJoin.Cofactor.TrimFixture.prune_shape
#print axioms CanonicalResidual.PhaseJoin.Cofactor.TrimFixture.original_block_size
#print axioms CanonicalResidual.PhaseJoin.Cofactor.TrimFixture.original_refused
#print axioms CanonicalResidual.PhaseJoin.Cofactor.TrimFixture.all_chains_compile
#print axioms CanonicalResidual.PhaseJoin.Cofactor.TrimFixture.no_guard_refused
#print axioms CanonicalResidual.PhaseJoin.Cofactor.TrimFixture.singleton_projection_scope_lower
