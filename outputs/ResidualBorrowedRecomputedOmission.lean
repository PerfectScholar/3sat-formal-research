import ResidualBorrowedFlexibleOmission

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed

open Cslib.Logic.PL
open CanonicalResidual.PinSummary.ExteriorScope
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch.ProjectedPins
open PeerMatrix (positive)
open PeerMatrix.Forced.Tagged (stableTransfers)

set_option maxRecDepth 18000
set_option maxHeartbeats 1150000

def retained (removed : List Key) (rs : CNF Nat) : CNF Nat :=
  rs.filter fun r => !removed.contains r

theorem retained_mem {removed : List Key} {rs : CNF Nat} {r : Key} :
    r ∈ retained removed rs ↔ r ∈ rs ∧ r ∉ removed := by
  simp [retained]

def positionAfter (f ms : CNF Nat) (removed : List Key) : Borrowed.Position :=
  Borrowed.prepare (pinned f (positive 3)) (retained removed ms)

/-- Omission may drop any mixed row, including a witness row. The binary frame remains fixed. -/
def After (f ms : CNF Nat) (removed : List Key) : Prop :=
  FeasibleWithout (positionAfter f ms removed) (GuardImplicationTable.build f,positive 3) []

/-- These names have residue six but start beyond the old lock at fourteen. -/
def pad (j : Nat) : Nat := 8*j+22

def probe (z j : Nat) : Clause Nat := [positive z,positive 6,positive (pad j)]

def copies (count z : Nat) : CNF Nat := (List.range count).map (probe z)

def protectedLong (vs : List Nat) (count : Nat) : CNF Nat :=
  vs.map demand ++ (guardHeads vs).flatMap (copies count)

def protectedMixed (vs : List Nat) (count : Nat) : CNF Nat :=
  protectedLong vs count ++ vs.map hostRow

def pos (vs : List Nat) (arcs : List Arc) (count : Nat) (removed : List Key) : Borrowed.Position :=
  positionAfter (frame vs arcs) (protectedMixed vs count) removed

private theorem probe_injective (z : Nat) : Function.Injective (probe z) := by
  intro a b equal
  have label : pad a = pad b := congrArg (fun r => (r.getD 2 (positive 0)).1) equal
  unfold pad at label
  omega

theorem a_copy_survives {vs : List Nat} {count : Nat} {removed : List Key}
    (budget : removed.length < count) {z : Nat} (hz : z ∈ guardHeads vs) :
    ∃ j, j < count ∧ probe z j ∈ retained removed (protectedLong vs count) := by
  classical
  by_contra! allAbsent
  let embedding : Nat ↪ Key := ⟨probe z,probe_injective z⟩
  have subset : (Finset.range count).map embedding ⊆ removed.toFinset := by
    intro r hr
    obtain ⟨j,small,rfl⟩ := Finset.mem_map.mp hr
    have lj : j < count := Finset.mem_range.mp small
    apply List.mem_toFinset.mpr
    by_contra kept
    have row : probe z j ∈ protectedLong vs count := List.mem_append_right _
      (List.mem_flatMap.mpr ⟨z,hz,List.mem_map_of_mem (List.mem_range.mpr lj)⟩)
    exact allAbsent j lj (retained_mem.mpr ⟨row,kept⟩)
  have bound := (Finset.card_le_card subset).trans (List.toFinset_card_le removed)
  rw [Finset.card_map,Finset.card_range] at bound
  omega

private theorem guard_not_demand (z j i : Nat) : probe z j ≠ demand i := by
  intro same
  have eq : (6 : Nat) = risky i := congrArg (fun r => (r.getD 1 (positive 0)).1) same
  unfold risky at eq
  omega

private theorem pad_avoids_edges {vs : List Nat} {arcs : List Arc} {e : Arc}
    (used : e ∈ edges vs arcs) (j : Nat) : e.1 ≠ pad j ∧ e.2 ≠ pad j := by
  rcases List.mem_append.mp used with old | added
  · rcases mem_arcRestrictions old with ⟨a,b,_,rfl | rfl | rfl⟩ | ⟨i,_,rfl | rfl | rfl | rfl⟩ <;>
      simp only [pad,risky,quiet,mainHost,otherHost,badge] <;> omega
  · obtain ⟨i,_,b,side⟩ := extra_shape.mp added
    cases b <;> rcases side with rfl | rfl <;>
      simp only [pad,lock,banned,pivot,risky,quiet,Bool.false_eq_true,ite_false,ite_true] <;> omega

theorem padding_name_is_neutral {vs : List Nat} {arcs : List Arc} (simple : loopless arcs) (x j : Nat) :
    pinCompatible (lockedOracle vs arcs) (positive x) (positive (pad j)) = true ∧
      pinCompatible (lockedOracle vs arcs) (positive (pad j)) (positive x) = true := by
  have a : (x,pad j) ∉ edges vs arcs := fun h => (pad_avoids_edges h j).2 rfl
  have b : (pad j,x) ∉ edges vs arcs := fun h => (pad_avoids_edges h j).1 rfl
  exact ⟨(locked_pair_exact simple _ _).mpr ⟨a,b⟩,(locked_pair_exact simple _ _).mpr ⟨b,a⟩⟩

private theorem prepare_positive_split {vs : List Nat} {arcs : List Arc}
    (simple : loopless arcs) (rs ws : CNF Nat)
    (long : ∀ r ∈ rs, ∃ a b c, r = [positive a,positive b,positive c])
    (short : ∀ r ∈ ws, ∃ a b, r = [positive a,positive b]) :
    (Borrowed.prepare (pinned (frame vs arcs) (positive 3)) (rs ++ ws)).2 = (rs,ws) := by
  have unchanged : (rs ++ ws).map (Cached.trim (lockedOracle vs arcs)) = rs ++ ws := by
    calc
      _ = (rs ++ ws).map id := by
        apply List.map_congr_left
        intro r used
        rcases List.mem_append.mp used with left | right
        · obtain ⟨a,b,c,rfl⟩ := long r left
          exact Flexible.trim_positive simple [a,b,c]
        · obtain ⟨a,b,rfl⟩ := short r right
          exact Flexible.trim_positive simple [a,b]
      _ = _ := List.map_id _
  have rs3 : rs.filter (fun r => decide (2 < r.length)) = rs := by
    apply List.filter_eq_self.mpr
    intro r hr
    obtain ⟨a,b,c,rfl⟩ := long r hr
    simp
  have ws3 : ws.filter (fun r => decide (2 < r.length)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro r hr
    obtain ⟨a,b,rfl⟩ := short r hr
    simp
  have rs2 : rs.filter (fun r => r.length == 2) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro r hr
    obtain ⟨a,b,c,rfl⟩ := long r hr
    simp
  have ws2 : ws.filter (fun r => r.length == 2) = ws := by
    apply List.filter_eq_self.mpr
    intro r hr
    obtain ⟨a,b,rfl⟩ := short r hr
    simp
  have cached : (Cached.prepare (lockedOracle vs arcs) (rs ++ ws)).2 = (rs,ws) := by
    simp only [Cached.prepare,unchanged,List.filter_append,rs3,ws3,rs2,ws2,List.append_nil,List.nil_append]
  exact (Synthesis.source_preparation (locked_frame_binary vs arcs) (positive 3) (rs ++ ws)).1.symm.trans cached

theorem protected_shape {vs : List Nat} {count : Nat} {r : Key} (used : r ∈ protectedLong vs count) :
    (∃ i ∈ vs, r = demand i) ∨ ∃ z ∈ guardHeads vs, ∃ j < count, r = probe z j := by
  rcases List.mem_append.mp used with v | c
  · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp v
    exact Or.inl ⟨i,hi,rfl⟩
  · obtain ⟨z,hz,seen⟩ := List.mem_flatMap.mp c
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp seen
    exact Or.inr ⟨z,hz,j,List.mem_range.mp hj,rfl⟩

theorem recomputed_rows_exact {vs : List Nat} {arcs : List Arc} (simple : loopless arcs)
    (count : Nat) (removed : List Key) :
    (pos vs arcs count removed).2 =
      (retained removed (protectedLong vs count),retained removed (vs.map hostRow)) := by
  unfold pos positionAfter protectedMixed
  rw [show retained removed (protectedLong vs count ++ vs.map hostRow) =
    retained removed (protectedLong vs count) ++ retained removed (vs.map hostRow)
    from List.filter_append ..]
  apply prepare_positive_split simple
  · intro r used
    rcases protected_shape (retained_mem.mp used).1 with ⟨i,_,rfl⟩ | ⟨z,_,j,_,rfl⟩
    · exact ⟨pivot i,risky i,quiet i,rfl⟩
    · exact ⟨z,6,pad j,rfl⟩
  · intro r used
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp (retained_mem.mp used).1
    exact ⟨mainHost i,otherHost i,rfl⟩

private theorem recomputed_output {vs : List Nat} {arcs : List Arc} (simple : loopless arcs)
    {count : Nat} {removed : List Key} {q : Plan} (valid : Valid (pos vs arcs count removed) q)
    {m : Move} (hm : m ∈ [q.2.1,q.2.2]) :
    m.2 ∈ remaining (target q) (dropped q) ∧
      Cached.stable (lockedOracle vs arcs) (retained removed (protectedLong vs count)) (target q) (dropped q) m = true := by
  have out := valid.outputs m hm
  rw [recomputed_rows_exact simple] at out
  change _ ∧ Borrowed.stable (GuardImplicationTable.build (pinned (frame vs arcs) (positive 3)))
    (retained removed (protectedLong vs count)) (target q) (dropped q) m = true at out
  rw [bridge_stable (locked_frame_binary vs arcs)] at out
  exact out

private theorem probe_transfer {vs : List Nat} {arcs : List Arc} (simple : loopless arcs)
    {count : Nat} {removed : List Key} (budget : removed.length < count)
    {i z : Nat} (hz : z ∈ guardHeads vs) {q : Plan} (valid : Valid (pos vs arcs count removed) q)
    (targetEq : target q = demand i) {m : Move} (hm : m ∈ [q.2.1,q.2.2])
    (dropFit : pinCompatible (lockedOracle vs arcs) (dropped q) (positive z) = true)
    (hostFit : pinCompatible (lockedOracle vs arcs) m.1 (positive z) = true) :
    pinCompatible (lockedOracle vs arcs) m.2 (positive z) = true := by
  obtain ⟨j,_,row⟩ := a_copy_survives budget hz
  obtain ⟨_,stable⟩ := recomputed_output simple valid hm
  exact stableTransfers stable row (by rw [targetEq]; exact guard_not_demand z j i)
    (by simp [probe]) dropFit hostFit

theorem recomputed_legal_main_unique {vs : List Nat} {arcs : List Arc} (simple : loopless arcs)
    {count : Nat} {removed : List Key} (budget : removed.length < count) {i : Nat} (hi : i ∈ vs)
    {q : Plan} (valid : Valid (pos vs arcs count removed) q) (targetEq : target q = demand i) :
    q = recipe i := by
  have seen := valid.witness_selected
  rw [recomputed_rows_exact simple] at seen
  have catalog := (retained_mem.mp seen).1
  have left := (recomputed_output simple valid (m := q.2.1) (by simp)).1
  have deletion := every_legal_deletion_is_pivot_of_transfers simple hi catalog valid.small left targetEq
    (fun b => probe_transfer simple budget
      (by cases b <;> simp [guardHeads]) valid targetEq (by simp))
  apply recipe_for_pivot_is_unique_of_transfers simple hi catalog targetEq deletion
  intro m hm
  have kept := (recomputed_output simple valid hm).1
  refine ⟨kept,?_⟩
  intro z inList dropFit hostFit
  have guardHead : z ∈ guardHeads vs := by
    rcases List.mem_pair.mp inList with rfl | rfl
    · simp [guardHeads]
    · exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map_of_mem hi))
  have oldZ : OldLit (positive z) := by
    rcases List.mem_pair.mp inList with rfl | rfl
    · exact ⟨5,rfl,old_small (by decide)⟩
    · exact ⟨badge i,rfl,old_badge i⟩
  obtain ⟨j,_,witnessEq⟩ := List.mem_map.mp catalog
  have oldHost : OldLit m.1 := by
    have onWitness : m.1 ∈ witness q := by
      rcases List.mem_pair.mp hm with rfl | rfl <;> simp [witness]
    exact old_host (witnessEq ▸ onWitness)
  have oldOut : OldLit m.2 := old_demand (targetEq ▸ (List.mem_filter.mp kept).1)
  have oldDrop : OldLit (dropped q) := old_demand (i := i) (by rw [deletion]; simp [demand])
  have fitD : pinCompatible (lockedOracle vs arcs) (dropped q) (positive z) = true := by
    rw [old_match simple oldDrop oldZ,deletion]
    exact dropFit
  have fitH : pinCompatible (lockedOracle vs arcs) m.1 (positive z) = true := by
    rw [old_match simple oldHost oldZ]
    exact hostFit
  have fitOut := probe_transfer simple budget guardHead valid targetEq hm fitD fitH
  rw [old_match simple oldOut oldZ] at fitOut
  exact fitOut


private theorem old_guard_listed {vs : List Nat} {z : Nat} (hz : z ∈ guardHeads vs) :
    guardRow z ∈ Flexible.targets vs := by
  rcases List.mem_cons.mp hz with rfl | tail
  · exact List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self)
  · rcases List.mem_append.mp tail with badgeName | lockName
    · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp badgeName
      exact List.mem_append_left _
        (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_map_of_mem hi)))
    · rcases List.mem_pair.mp lockName with rfl | rfl
      · exact List.mem_append_right _ List.mem_cons_self
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)

private theorem old_guard_differs (z i : Nat) : guardRow z ≠ demand i := by
  intro same
  have second : (6 : Nat) = risky i := congrArg (fun r => (r.getD 1 (positive 0)).1) same
  unfold risky at second
  omega

theorem recomputed_prescribed_valid {vs : List Nat} {arcs : List Arc} (simple : loopless arcs)
    {count : Nat} {removed : List Key} {i : Nat} (hi : i ∈ vs)
    (dKeep : demand i ∉ removed) (hKeep : hostRow i ∉ removed) :
    Valid (pos vs arcs count removed) (recipe i) := by
  have good := prescribed_repair_remains_legal simple hi
  refine ⟨?_,?_,good.small,?_⟩
  · rw [recomputed_rows_exact simple]
    exact retained_mem.mpr ⟨List.mem_append_left _ (List.mem_map_of_mem hi),dKeep⟩
  · rw [recomputed_rows_exact simple]
    exact retained_mem.mpr ⟨List.mem_map_of_mem hi,hKeep⟩
  · intro m hm
    obtain ⟨kept,stable⟩ := locked_output simple good hm
    have spec := (stable_def ..).mp stable
    rw [recomputed_rows_exact simple]
    change _ ∧ Borrowed.stable (GuardImplicationTable.build (pinned (frame vs arcs) (positive 3)))
      (retained removed (protectedLong vs count)) (demand i) (positive (pivot i)) m = true
    rw [bridge_stable (locked_frame_binary vs arcs)]
    refine ⟨kept,(stable_def ..).mpr ⟨spec.1,?_⟩⟩
    intro r seen
    rcases protected_shape (retained_mem.mp seen).1 with ⟨j,hj,rfl⟩ | ⟨z,hz,j,_,rfl⟩
    · exact spec.2 (demand j) (List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem hj)))
    · apply Or.inr
      intro a ha
      simp only [probe,List.mem_cons,List.not_mem_nil,or_false] at ha
      rcases ha with rfl | rfl | rfl
      · have old := (spec.2 (guardRow z) (old_guard_listed hz)).resolve_left (old_guard_differs z i)
        exact old (positive z) (by simp [guardRow])
      · obtain ⟨x,eq,_⟩ := (locked_recipe_move hm).2
        exact Or.inr (Or.inr (eq ▸ padding_fits simple x 6 (Or.inl rfl)))
      · obtain ⟨x,eq,_⟩ := (locked_recipe_move hm).2
        exact Or.inr (Or.inr (eq ▸ (padding_name_is_neutral simple x j).1))

private def probeRecipe (w z j : Nat) : Plan := ((probe z j,positive z),(neutral w z).2)

private theorem row_positive {vs : List Nat} {count : Nat} {r : Clause Nat}
    (used : r ∈ protectedLong vs count) {a : Lit} (ha : a ∈ r) : ∃ x, a = positive x := by
  rcases protected_shape used with ⟨i,_,rfl⟩ | ⟨z,_,j,_,rfl⟩
  · obtain ⟨x,eq,_⟩ := old_demand ha
    exact ⟨x,eq⟩
  · simp only [probe,List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl | rfl | rfl <;> exact ⟨_,rfl⟩

private theorem probe_output (w z j : Nat) {m : Move}
    (hm : m ∈ [(probeRecipe w z j).2.1,(probeRecipe w z j).2.2]) : m.2 = positive 6 :=
  neutral_output w z hm

private theorem probe_valid {vs : List Nat} {arcs : List Arc} (simple : loopless arcs)
    {count : Nat} {removed : List Key} {w z j : Nat}
    (hw : hostRow w ∈ retained removed (vs.map hostRow)) (hz : z ∈ guardHeads vs)
    (seen : probe z j ∈ retained removed (protectedLong vs count)) :
    Valid (pos vs arcs count removed) (probeRecipe w z j) := by
  have h6 : positive 6 ≠ positive z := by
    intro eq
    exact (guard_head_not_pad hz).1 ((congrArg Prod.fst eq).symm)
  refine ⟨?_,?_,?_,?_⟩
  · rw [recomputed_rows_exact simple]
    exact seen
  · rw [recomputed_rows_exact simple]
    exact hw
  · change (remaining (probe z j) (positive z)).length ≤ 2
    have subs : (remaining (probe z j) (positive z)).length ≤ [positive 6,positive (pad j)].length := by
      change ((positive z :: [positive 6,positive (pad j)]).filter (· != positive z)).length ≤ _
      rw [List.filter_cons_of_neg (by simp)]
      exact List.length_filter_le _ _
    exact subs
  · intro m hm
    have eq := probe_output w z j hm
    rw [recomputed_rows_exact simple]
    change m.2 ∈ remaining (probe z j) (positive z) ∧
      Borrowed.stable (GuardImplicationTable.build (pinned (frame vs arcs) (positive 3)))
        (retained removed (protectedLong vs count)) (probe z j) (positive z) m = true
    rw [bridge_stable (locked_frame_binary vs arcs)]
    refine ⟨by rw [eq]; exact List.mem_filter.mpr ⟨by simp [probe],bne_iff_ne.mpr h6⟩,
      stable_of (by rw [eq]; exact locked_diagonal simple 6) ?_⟩
    intro r used _ a ha
    obtain ⟨x,rfl⟩ := row_positive (retained_mem.mp used).1 ha
    apply Or.inr
    rw [eq]
    obtain ⟨one,two⟩ := (locked_pair_exact simple x 6).mp (padding_fits simple x 6 (Or.inl rfl))
    exact (locked_pair_exact simple 6 x).mpr ⟨two,one⟩

private def witnessVertices (vs : List Nat) (removed : List Key) : List Nat :=
  vs.filter fun i => !removed.contains (hostRow i)

private def activeVertices (vs : List Nat) (removed : List Key) : List Nat :=
  (witnessVertices vs removed).filter fun i => !removed.contains (demand i)

private def candidateRepairs (vs : List Nat) (count : Nat) (removed : List Key) : List Plan :=
  (activeVertices vs removed).map recipe ++ ((witnessVertices vs removed).take 1).flatMap (fun w =>
    (guardHeads vs).flatMap fun z =>
      ((List.range count).filter fun j => !removed.contains (probe z j)).map (probeRecipe w z))

private theorem witness_mem {vs : List Nat} {removed : List Key} {i : Nat} :
    i ∈ witnessVertices vs removed ↔ i ∈ vs ∧ hostRow i ∉ removed := by
  simp [witnessVertices]

private theorem active_mem {vs : List Nat} {removed : List Key} {i : Nat} :
    i ∈ activeVertices vs removed ↔ i ∈ vs ∧ hostRow i ∉ removed ∧ demand i ∉ removed := by
  simp [activeVertices,witness_mem,and_assoc]

private theorem from_witness_vertices {vs : List Nat} {removed : List Key} {i : Nat}
    (used : i ∈ witnessVertices vs removed) : hostRow i ∈ retained removed (vs.map hostRow) := by
  obtain ⟨hi,keep⟩ := witness_mem.mp used
  exact retained_mem.mpr ⟨List.mem_map_of_mem hi,keep⟩

private theorem cover_probe {vs : List Nat} {count : Nat} {removed : List Key} {z j : Nat}
    (available : (witnessVertices vs removed).take 1 ≠ []) (hz : z ∈ guardHeads vs)
    (bound : j < count) (kept : probe z j ∉ removed) :
    ∃ q ∈ candidateRepairs vs count removed, target q = probe z j := by
  obtain ⟨w,hw⟩ : ∃ w, w ∈ (witnessVertices vs removed).take 1 := by
    generalize eq : (witnessVertices vs removed).take 1 = ws at available ⊢
    cases ws with
    | nil => exact (available rfl).elim
    | cons w rest => exact ⟨w,List.mem_cons_self⟩
  refine ⟨probeRecipe w z j,List.mem_append_right _ ?_,rfl⟩
  refine List.mem_flatMap.mpr ⟨w,hw,List.mem_flatMap.mpr ⟨z,hz,List.mem_map_of_mem ?_⟩⟩
  exact List.mem_filter.mpr ⟨List.mem_range.mpr bound,by simp [kept]⟩

private theorem candidate_class {vs : List Nat} {count : Nat} {removed : List Key} {q : Plan}
    (hq : q ∈ candidateRepairs vs count removed) :
    (∃ i ∈ activeVertices vs removed, q = recipe i) ∨
    ∃ w ∈ witnessVertices vs removed, ∃ z ∈ guardHeads vs, ∃ j < count,
      probe z j ∉ removed ∧ q = probeRecipe w z j := by
  rcases List.mem_append.mp hq with primary | auxiliary
  · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp primary
    exact Or.inl ⟨i,hi,rfl⟩
  · obtain ⟨w,hw,hit⟩ := List.mem_flatMap.mp auxiliary
    obtain ⟨z,hz,hit⟩ := List.mem_flatMap.mp hit
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hit
    obtain ⟨range,kept⟩ := List.mem_filter.mp hj
    exact Or.inr ⟨w,List.mem_of_mem_take hw,z,hz,j,List.mem_range.mp range,by simpa using kept,rfl⟩

private theorem candidate_output_positive {vs : List Nat} {count : Nat} {removed : List Key} {q : Plan}
    (hq : q ∈ candidateRepairs vs count removed) {m : Move} (hm : m ∈ [q.2.1,q.2.2]) :
    ∃ x, m.2 = positive x := by
  rcases candidate_class hq with ⟨i,_,rfl⟩ | ⟨w,_,z,_,j,_,_,rfl⟩
  · obtain ⟨x,eq,_⟩ := (locked_recipe_move hm).2
    exact ⟨x,eq⟩
  · exact ⟨6,probe_output w z j hm⟩

private theorem neutral_with_candidate {vs : List Nat} {arcs : List Arc} (simple : loopless arcs)
    {count : Nat} {removed : List Key} {q : Plan} (hq : q ∈ candidateRepairs vs count removed) (w z j : Nat) :
    Reachable.together (lockedOracle vs arcs) q (probeRecipe w z j) = true ∧
      Reachable.together (lockedOracle vs arcs) (probeRecipe w z j) q = true := by
  constructor <;> apply (Reachable.together_exact ..).mpr <;> apply Or.inr
  · intro a ha b hb _
    obtain ⟨x,eq⟩ := candidate_output_positive hq ha
    rw [eq,probe_output w z j hb]
    exact padding_fits simple x 6 (Or.inl rfl)
  · intro a ha b hb _
    obtain ⟨x,eq⟩ := candidate_output_positive hq hb
    rw [eq,probe_output w z j ha]
    obtain ⟨one,two⟩ := (locked_pair_exact simple x 6).mp (padding_fits simple x 6 (Or.inl rfl))
    exact (locked_pair_exact simple 6 x).mpr ⟨two,one⟩

theorem after_characterization {vs : List Nat} {arcs : List Arc} (simple : loopless arcs)
    {count : Nat} {removed : List Key} (budget : removed.length < count) :
    After (frame vs arcs) (protectedMixed vs count) removed ↔
      ∀ i ∈ activeVertices vs removed, ∀ j ∈ activeVertices vs removed, ¬ joined arcs i j := by
  change FeasibleWithout (pos vs arcs count removed) (lockedOracle vs arcs) [] ↔ _
  constructor
  · rintro ⟨ps,valid,covers,compatible⟩
    have required {i : Nat} (act : i ∈ activeVertices vs removed) : recipe i ∈ ps := by
      obtain ⟨hi,hKeep,dKeep⟩ := active_mem.mp act
      have plan := recomputed_prescribed_valid (count := count) simple hi dKeep hKeep
      obtain ⟨q,chosen,key⟩ := covers _ plan.selected (by simp) ⟨recipe i,plan,rfl⟩
      exact (recomputed_legal_main_unique simple budget hi (valid q chosen) key) ▸ chosen
    intro i hi j hj
    exact (locked_pair_preserves_graph simple i j).mp
      ((ready_exact ..).mp compatible _ (required hi) _ (required hj))
  · intro independent
    refine ⟨candidateRepairs vs count removed,?_,?_,?_⟩
    · intro q chosen
      rcases candidate_class chosen with ⟨i,act,rfl⟩ | ⟨w,wUsed,z,hz,j,bound,kept,rfl⟩
      · obtain ⟨hi,hKeep,dKeep⟩ := active_mem.mp act
        exact recomputed_prescribed_valid simple hi dKeep hKeep
      · apply probe_valid simple (from_witness_vertices wUsed) hz
        have inCopy : probe z j ∈ copies count z := List.mem_map_of_mem (List.mem_range.mpr bound)
        exact retained_mem.mpr ⟨List.mem_append_right _ (List.mem_flatMap.mpr ⟨z,hz,inCopy⟩),kept⟩
    · rintro r used _ ⟨q,hq,same⟩
      rw [recomputed_rows_exact simple] at used
      obtain ⟨long,keep⟩ := retained_mem.mp used
      rcases protected_shape long with ⟨i,hi,rfl⟩ | ⟨z,hz,j,bound,rfl⟩
      · have eq := recomputed_legal_main_unique simple budget hi hq same
        have host := hq.witness_selected
        rw [recomputed_rows_exact simple,eq] at host
        have hKeep : hostRow i ∉ removed := (retained_mem.mp host).2
        have act := active_mem.mpr ⟨hi,hKeep,keep⟩
        exact ⟨recipe i,List.mem_append_left _ (List.mem_map_of_mem act),rfl⟩
      · have host := hq.witness_selected
        rw [recomputed_rows_exact simple] at host
        obtain ⟨w,hw,eq⟩ := List.mem_map.mp (retained_mem.mp host).1
        have wKept : hostRow w ∉ removed := eq ▸ (retained_mem.mp host).2
        have wUsed : w ∈ witnessVertices vs removed := witness_mem.mpr ⟨hw,wKept⟩
        have avail : (witnessVertices vs removed).take 1 ≠ [] := by
          intro empty
          generalize h : witnessVertices vs removed = ws at wUsed empty
          cases ws with
          | nil => simp at wUsed
          | cons a rest => simp at empty
        exact cover_probe avail hz bound keep
    · apply (ready_exact ..).mpr
      intro q hq r hr
      rcases candidate_class hq with ⟨i,hi,rfl⟩ | ⟨w,_,z,_,j,_,_,rfl⟩
      · rcases candidate_class hr with ⟨j,hj,rfl⟩ | ⟨w,_,z,_,j,_,_,rfl⟩
        · exact (locked_pair_preserves_graph simple i j).mpr (independent i hi j hj)
        · exact (neutral_with_candidate simple hq w z j).1
      · exact (neutral_with_candidate simple hr w z j).2

private def matchesKey (r : Key) (i : Nat) : Bool := r == demand i || r == hostRow i

private theorem matches_unique {r : Key} {i j : Nat} (hi : matchesKey r i = true)
    (hj : matchesKey r j = true) : i = j := by
  simp only [matchesKey,Bool.or_eq_true_iff,beq_iff_eq] at hi hj
  rcases hi with d | h
  · rcases hj with e | k
    · have name : pivot i = pivot j := congrArg (fun s => (s.headD (positive 0)).1) (d.symm.trans e)
      unfold pivot at name
      omega
    · exact (by decide : (3 : Nat) ≠ 2) (congrArg List.length (d.symm.trans k)) |>.elim
  · rcases hj with e | k
    · exact (by decide : (3 : Nat) ≠ 2) (congrArg List.length (e.symm.trans h)) |>.elim
    · have name : mainHost i = mainHost j :=
        congrArg (fun s => (s.headD (positive 0)).1) (h.symm.trans k)
      unfold mainHost at name
      omega

/-- Charge either removed row of a vertex to its single original demand key. -/
def charged (vs : List Nat) (removed : List Key) : List Key :=
  removed.filterMap fun r => (vs.find? (matchesKey r)).map demand

theorem charged_length (vs : List Nat) (removed : List Key) : (charged vs removed).length ≤ removed.length :=
  List.length_filterMap_le _ _

private theorem present_of_uncharged {vs : List Nat} {removed : List Key} {i : Nat}
    (hi : i ∈ vs) (notCharged : demand i ∉ charged vs removed) : i ∈ activeVertices vs removed := by
  have notHit (r : Key) (hit : matchesKey r i = true) : r ∉ removed := by
    intro inRemoved
    cases found : vs.find? (matchesKey r) with
    | none =>
      have none := List.find?_eq_none.mp found i hi
      rw [hit] at none
      contradiction
    | some j =>
      have eq := matches_unique hit (List.find?_some found)
      subst j
      exact notCharged (List.mem_filterMap.mpr ⟨r,inRemoved,by simp [found]⟩)
  exact active_mem.mpr ⟨hi,notHit (hostRow i) (by simp [matchesKey]),
    notHit (demand i) (by simp [matchesKey])⟩

theorem rebudget_exact {vs : List Nat} {arcs : List Arc} (simple : loopless arcs)
    {k count : Nat} (covered : k < count) :
    (∃ removed : List Key, removed.length ≤ k ∧ After (frame vs arcs) (protectedMixed vs count) removed) ↔
      ∃ removed : List Key, removed.length ≤ k ∧ ready (oracle vs arcs) (survivorsOf (recipeList vs) removed) = true := by
  constructor
  · rintro ⟨removed,limit,after⟩
    have independent := (after_characterization simple (limit.trans_lt covered)).mp after
    refine ⟨charged vs removed,(charged_length ..).trans limit,(ready_exact ..).mpr ?_⟩
    intro q hq r hr
    obtain ⟨qPrimary,qKeep⟩ := List.mem_filter.mp hq
    obtain ⟨rPrimary,rKeep⟩ := List.mem_filter.mp hr
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp qPrimary
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp rPrimary
    have actI := present_of_uncharged hi (by simpa [target,recipe] using qKeep)
    have actJ := present_of_uncharged hj (by simpa [target,recipe] using rKeep)
    exact (prescribed_pair_exact simple i j).mpr (independent i actI j actJ)
  · rintro ⟨removed,limit,compatible⟩
    refine ⟨removed,limit,(after_characterization simple (limit.trans_lt covered)).mpr ?_⟩
    intro i hi j hj
    have kept {v : Nat} (hv : v ∈ activeVertices vs removed) :
        recipe v ∈ survivorsOf (recipeList vs) removed := by
      obtain ⟨seen,_,survives⟩ := active_mem.mp hv
      exact List.mem_filter.mpr ⟨List.mem_map_of_mem seen,by
        change (!removed.contains (demand v)) = true
        simp [survives]⟩
    exact (prescribed_pair_exact simple i j).mp ((ready_exact ..).mp compatible _ (kept hi) _ (kept hj))

theorem protected_row_count (vs : List Nat) (count : Nat) :
    (protectedMixed vs count).length = 2 * vs.length + (vs.length + 3) * count := by
  have flat (zs : List Nat) : (zs.flatMap (copies count)).length = zs.length * count := by
    induction zs with
    | nil => simp
    | cons z rest ih =>
      simp only [List.flatMap_cons,List.length_append,ih,copies,List.length_map,List.length_range,
        List.length_cons,Nat.add_mul]
      omega
  have headCount : (guardHeads vs).length = vs.length + 3 := by
    simp [guardHeads]
  simp only [protectedMixed,protectedLong,List.length_append,List.length_map,flat,headCount]
  omega


private def originalHeads (vs : List Nat) : List Nat := 5 :: vs.map badge

private theorem original_targets_split (vs : List Nat) :
    targetList vs = vs.map demand ++ (originalHeads vs).map guardRow := by
  simp [targetList,originalHeads,List.map_map,Function.comp_def]

private theorem original_head_mem {vs : List Nat} {z : Nat} (hz : z ∈ originalHeads vs) :
    z ∈ guardHeads vs := by
  rcases List.mem_cons.mp hz with rfl | tagged
  · exact List.mem_cons_self
  · exact List.mem_cons_of_mem _ (List.mem_append_left _ tagged)

private theorem original_head_old {vs : List Nat} {z : Nat} (hz : z ∈ originalHeads vs) : Old z := by
  rcases List.mem_cons.mp hz with rfl | tagged
  · exact old_small (by decide)
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp tagged
    exact old_badge i

theorem two_shared_rows_removed {vs : List Nat} {arcs : List Arc} (simple : loopless arcs) :
    (positionAfter (frame vs arcs) (mixedRows vs) lockRows).2 = (targetList vs,vs.map hostRow) := by
  have oldKept : retained lockRows (targetList vs) = targetList vs := by
    apply List.filter_eq_self.mpr
    intro r seen
    have miss : r ∉ lockRows := by
      intro removed
      obtain ⟨b,rfl⟩ : ∃ b, r = guardRow (lock b) := by
        rcases List.mem_pair.mp removed with rfl | rfl
        · exact ⟨false,rfl⟩
        · exact ⟨true,rfl⟩
      rw [original_targets_split] at seen
      rcases List.mem_append.mp seen with main | aux
      · obtain ⟨i,_,same⟩ := List.mem_map.mp main
        exact old_guard_differs (lock b) i same.symm
      · obtain ⟨z,hz,same⟩ := List.mem_map.mp aux
        exact original_head_old hz b (congrArg (fun r => (r.headD (positive 0)).1) same)
    simpa using miss
  have guardsRemoved : retained lockRows lockRows = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro r hr
    simp [hr]
  have shortKept : retained lockRows (vs.map hostRow) = vs.map hostRow := by
    apply List.filter_eq_self.mpr
    intro r used
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp used
    have miss : hostRow i ∉ lockRows := by
      intro h
      rcases List.mem_pair.mp h with eq | eq
      · exact (by decide : (2 : Nat) ≠ 3) (congrArg List.length eq)
      · exact (by decide : (2 : Nat) ≠ 3) (congrArg List.length eq)
    simpa using miss
  have formula : retained lockRows (mixedRows vs) = targetList vs ++ vs.map hostRow := by
    change retained lockRows ((targetList vs ++ lockRows) ++ vs.map hostRow) = _
    simp only [retained,List.filter_append] at oldKept shortKept guardsRemoved ⊢
    rw [oldKept,guardsRemoved,shortKept,List.append_nil]
  unfold positionAfter
  rw [formula]
  apply prepare_positive_split simple
  · intro r hr
    rcases shape_of_target hr with ⟨i,_,rfl⟩ | ⟨z,rfl,_,_⟩
    · exact ⟨pivot i,risky i,quiet i,rfl⟩
    · exact ⟨z,6,7,rfl⟩
  · intro r hr
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hr
    exact ⟨mainHost i,otherHost i,rfl⟩

theorem two_shared_rows_allow_alternate {vs : List Nat} {arcs : List Arc} (simple : loopless arcs)
    {i : Nat} (hi : i ∈ vs) :
    Valid (positionAfter (frame vs arcs) (mixedRows vs) lockRows) (alternative i) := by
  have prior := original_allows_alternative simple hi
  refine ⟨?_,?_,prior.small,?_⟩
  · rw [two_shared_rows_removed simple]
    exact List.mem_append_left _ (List.mem_map_of_mem hi)
  · rw [two_shared_rows_removed simple]
    exact List.mem_map_of_mem hi
  · intro m hm
    obtain ⟨kept,stable⟩ := prior.outputs m hm
    have hostOld : OldLit m.1 := by
      apply old_host (i := i)
      rcases List.mem_pair.mp hm with rfl | rfl <;> simp [hostRow,alternative]
    have outputOld : OldLit m.2 := old_demand (i := i) (List.mem_filter.mp kept).1
    have dropOld : OldLit (positive (risky i)) := old_demand (i := i) (by simp [demand])
    rw [old_rows_exact simple] at stable
    change Borrowed.stable (GuardImplicationTable.build (pinned (base vs arcs) (positive 3))) (targetList vs)
      (demand i) (positive (risky i)) m = true at stable
    rw [bridge_stable (binary_base vs arcs)] at stable
    rw [two_shared_rows_removed simple]
    change _ ∧ Borrowed.stable (GuardImplicationTable.build (pinned (frame vs arcs) (positive 3))) (targetList vs)
      (demand i) (positive (risky i)) m = true
    rw [bridge_stable (locked_frame_binary vs arcs)]
    change _ ∧ Cached.stable (lockedOracle vs arcs) (targetList vs) (demand i) (positive (risky i)) m = true
    rw [preserve_prior_stability simple dropOld hostOld outputOld]
    exact ⟨kept,stable⟩

private theorem two_shared_rows_keep_neutral {vs : List Nat} {arcs : List Arc} (simple : loopless arcs)
    {w z : Nat} (hw : w ∈ vs) (hz : z ∈ originalHeads vs) :
    Valid (positionAfter (frame vs arcs) (mixedRows vs) lockRows) (neutral w z) := by
  have good := neutral_valid simple hw (original_head_mem hz)
  refine ⟨?_,?_,good.small,?_⟩
  · rw [two_shared_rows_removed simple,original_targets_split]
    exact List.mem_append_right _ (List.mem_map_of_mem hz)
  · rw [two_shared_rows_removed simple]
    exact List.mem_map_of_mem hw
  · intro m hm
    obtain ⟨kept,stable⟩ := locked_output simple good hm
    have spec := (stable_def ..).mp stable
    rw [two_shared_rows_removed simple]
    change _ ∧ Borrowed.stable (GuardImplicationTable.build (pinned (frame vs arcs) (positive 3))) (targetList vs)
      (guardRow z) (positive z) m = true
    rw [bridge_stable (locked_frame_binary vs arcs)]
    exact ⟨kept,(stable_def ..).mpr ⟨spec.1,fun r hr => spec.2 r (List.mem_append_left _ hr)⟩⟩

private def withoutLockMenu (vs : List Nat) : List Plan :=
  vs.map alternative ++ (vs.take 1).flatMap (fun w => (originalHeads vs).map (neutral w))

private theorem without_lock_class {vs : List Nat} {q : Plan} (seen : q ∈ withoutLockMenu vs) :
    (∃ i ∈ vs, q = alternative i) ∨ ∃ w ∈ vs, ∃ z ∈ originalHeads vs, q = neutral w z := by
  rcases List.mem_append.mp seen with main | aux
  · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp main
    exact Or.inl ⟨i,hi,rfl⟩
  · obtain ⟨w,hw,used⟩ := List.mem_flatMap.mp aux
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp used
    exact Or.inr ⟨w,List.mem_of_mem_take hw,z,hz,rfl⟩

private theorem without_lock_output {vs : List Nat} {q : Plan} (seen : q ∈ withoutLockMenu vs)
    {m : Move} (hm : m ∈ [q.2.1,q.2.2]) : m.2 = positive 6 ∨ ∃ i, m.2 = positive (pivot i) := by
  rcases without_lock_class seen with ⟨i,_,rfl⟩ | ⟨w,_,z,_,rfl⟩
  · exact Or.inr ⟨i,by rcases List.mem_pair.mp hm with rfl | rfl <;> rfl⟩
  · exact Or.inl (neutral_output w z hm)

theorem two_shared_rows_bypass {vs : List Nat} {arcs : List Arc} (simple : loopless arcs) :
    After (frame vs arcs) (mixedRows vs) lockRows := by
  change FeasibleWithout (positionAfter (frame vs arcs) (mixedRows vs) lockRows) (lockedOracle vs arcs) []
  refine ⟨withoutLockMenu vs,?_,?_,?_⟩
  · intro q hq
    rcases without_lock_class hq with ⟨i,hi,rfl⟩ | ⟨w,hw,z,hz,rfl⟩
    · exact two_shared_rows_allow_alternate simple hi
    · exact two_shared_rows_keep_neutral simple hw hz
  · rintro r listed _ ⟨p,valid,_⟩
    rw [two_shared_rows_removed simple,original_targets_split] at listed
    rcases List.mem_append.mp listed with main | aux
    · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp main
      exact ⟨alternative i,List.mem_append_left _ (List.mem_map_of_mem hi),rfl⟩
    · obtain ⟨z,hz,rfl⟩ := List.mem_map.mp aux
      have witness := valid.witness_selected
      rw [two_shared_rows_removed simple] at witness
      cases vs with
      | nil => simp at witness
      | cons w rest =>
        exact ⟨neutral w z,List.mem_append_right _
          (List.mem_flatMap.mpr ⟨w,by simp,List.mem_map_of_mem hz⟩),rfl⟩
  · apply (ready_exact ..).mpr
    intro q hq r hr
    apply (Reachable.together_exact ..).mpr
    apply Or.inr
    intro m hm n hn _
    rcases without_lock_output hq hm with m6 | ⟨i,mi⟩
    · rcases without_lock_output hr hn with n6 | ⟨j,nj⟩
      · rw [m6,n6]
        exact locked_diagonal simple 6
      · rw [m6,nj]
        obtain ⟨one,two⟩ := (locked_pair_exact simple (pivot j) 6).mp (padding_fits simple (pivot j) 6 (Or.inl rfl))
        exact (locked_pair_exact simple 6 (pivot j)).mpr ⟨two,one⟩
    · rcases without_lock_output hr hn with n6 | ⟨j,nj⟩
      · rw [mi,n6]
        exact padding_fits simple (pivot i) 6 (Or.inl rfl)
      · have prior (v : Nat) : OldLit (positive (pivot v)) := old_demand (i := v) (by simp [demand])
        rw [mi,nj,old_match simple (prior i) (prior j)]
        exact safePivot simple (pivot i) j

#print axioms two_shared_rows_removed
#print axioms two_shared_rows_allow_alternate
#print axioms two_shared_rows_bypass


#print axioms a_copy_survives
#print axioms padding_name_is_neutral
#print axioms recomputed_rows_exact
#print axioms recomputed_legal_main_unique
#print axioms recomputed_prescribed_valid
#print axioms after_characterization
#print axioms charged_length
#print axioms rebudget_exact
#print axioms protected_row_count

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed
