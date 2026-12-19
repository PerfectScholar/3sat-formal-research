import ResidualOppositeBinarySeparatedRoundOffer

namespace CanonicalResidual.OppositeBinaryBalance.Separated

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.PhaseJoin
open AffineRows (Equations)
open AffineDenialFusion (Query)
open ConditionalPartitionParity.Transversal.Range (activeEdge phaseInput)
open AffineRelativeBasis (holds_append)
open Feedback (Target Pending catalogue catalogue_exact offer queryWith)

set_option maxRecDepth 8500
set_option maxHeartbeats 2500000

private theorem local_names (b : Bool) (u : Nat) :
    u ∈ (localRows b).vars ↔ u = (activeEdge b).1 ∨ u = (activeEdge b).2 := by
  cases b <;> simp [localRows,activeEdge,CNF.vars] <;> tauto

private theorem locate_name {q : Query} (outer : located (other low) q) {u : Nat}
    (used : u ∈ q.2.vars) : 5 ≤ u := by
  obtain ⟨r,member,s,lit⟩ := CNF.mem_vars.mp used
  simpa [low,other] using outer.2 r member (u,s) lit

theorem catalogue_partition {b : Bool} {q : Query} (outer : located (other low) q)
    {u v : Nat} {s : Bool} (listed : ((u,v),s) ∈ catalogue (localRows b ++ q.2)) :
    (u,v) = activeEdge b ∨
      (u < 5 ∧ u ≠ 0 ∧ 5 ≤ v ∧ v ∈ q.2.distinctVars) ∨ (5 ≤ u ∧ 5 ≤ v) := by
  have vars (n : Nat) : n ∈ (localRows b ++ q.2).distinctVars ↔
      n ∈ (localRows b).vars ∨ n ∈ q.2.vars := by
    simp only [CNF.mem_distinctVars,CNF.vars,List.map_append,List.flatten_append,List.mem_append]
  obtain ⟨xu,xv,ordered⟩ := catalogue_exact.mp listed
  have ord : u < v := ordered
  obtain ⟨lo,hi,noLo,noHi,edgeOrd⟩ := active_edge_geometry b
  rcases (vars u).mp xu with inside | outside
  · have ports := (local_names b u).mp inside
    rcases (vars v).mp xv with endInside | endOutside
    · have ends := (local_names b v).mp endInside
      left
      rcases ports with rfl | rfl <;> rcases ends with rfl | rfl
      all_goals first | exact Prod.eta _ | omega
    · refine .inr (.inl ⟨?_,?_,locate_name outer endOutside,CNF.mem_distinctVars.mpr endOutside⟩)
      · rcases ports with rfl | rfl
        · exact lo
        · exact hi
      · rcases ports with rfl | rfl
        · exact noLo
        · exact noHi
  · have start := locate_name outer outside
    exact .inr (.inr ⟨start,by omega⟩)

def outerRetain (q : Query) (pool : Pending) : Pending :=
  pool.filter fun t => !offer (q,t)

def rebuildRound (shared pool : Pending) : Pending :=
  pool.filter fun t =>
    if 5 ≤ t.1.1 then shared.contains t else
    if 5 ≤ t.1.2 then true else t.2

structure RoundSplit (b : Bool) (outer base : Query) (bank pending : Pending) : Prop where
  localBoard : ∃ L : Equations, ShellFrame b L ∧ boardEq (queryWith (base,pending)).1 (L ++ outer.1)
  rows : base.2 = localRows b ++ outer.2
  listed : pending ⊆ catalogue base.2
  cover : ∀ t ∈ pending, 5 ≤ t.1.1 → t ∈ bank

theorem rebuildRound_exact {b : Bool} {q base : Query} {bank pending : Pending}
    (outer : located (other low) q) (gate : exteriorOpen q = true)
    (split : RoundSplit b q base bank pending) :
    rebuildRound (outerRetain q bank) pending = Feedback.step base pending := by
  obtain ⟨L,ok,board⟩ := split.localBoard
  have rows : (queryWith (base,pending)).2 = localRows b ++ q.2 := split.rows
  unfold rebuildRound Feedback.step
  apply List.filter_congr
  intro t used
  obtain ⟨⟨u,v⟩,s⟩ := t
  have listed := split.listed used
  rw [split.rows] at listed
  rcases catalogue_partition outer listed with shellPair | ⟨hu,away,hv,was⟩ | ⟨hu,hv⟩
  · have sameU := congrArg Prod.fst shellPair
    have sameV := congrArg Prod.snd shellPair
    change u = (activeEdge b).1 at sameU
    change v = (activeEdge b).2 at sameV
    subst u
    subst v
    obtain ⟨hu,hv,_⟩ := active_edge_geometry b
    simp only [show ¬ 5 ≤ (activeEdge b).1 by omega,
      show ¬ 5 ≤ (activeEdge b).2 by omega,ite_false,open_shell_offer ok outer gate board rows,Bool.not_not]
  · have off : ¬ 5 ≤ u := by omega
    simp only [off,hv,ite_false,ite_true,
      open_mixed_offer ok outer gate board rows hu away hv was,Bool.not_false]
  · have present := split.cover _ used hu
    simp only [hu,ite_true,exterior_offer_exact ok outer board rows hu hv]
    apply Bool.eq_iff_iff.mpr
    rw [List.contains_iff_mem,outerRetain,List.mem_filter]
    exact ⟨And.right,fun yes => ⟨present,yes⟩⟩

theorem open_round_preserves_mixed {b : Bool} {q base : Query} {bank pending : Pending}
    (outer : located (other low) q) (gate : exteriorOpen q = true)
    (split : RoundSplit b q base bank pending)
    {t : Target} (cross : crosses t) :
    t ∈ Feedback.step base pending ↔ t ∈ pending := by
  obtain ⟨hu,hv⟩ := cross
  have off : ¬ 5 ≤ t.1.1 := Nat.not_le_of_lt hu
  rw [← rebuildRound_exact outer gate split,rebuildRound,List.mem_filter]
  simp [off,hv]

theorem closed_round_has_no_model {b : Bool} {q base : Query} {bank pending : Pending}
    (gate : exteriorOpen q = false) (split : RoundSplit b q base bank pending) :
    ¬ ∃ a : Assignment, AffineUnitPropagation.Holds (queryWith (base,pending)) a := by
  rintro ⟨a,model,body⟩
  obtain ⟨_,_,board⟩ := split.localBoard
  have rows : (queryWith (base,pending)).2 = localRows b ++ q.2 := split.rows
  rw [rows,CNF.eval_append,Bool.and_eq_true] at body
  exact exteriorOpen_refutes gate ⟨a,((holds_append ..).mp ((board a).mp model)).2,body.2⟩

abbrev RoundBanks := Pending × (Pending × Pending)

def sharedRound (p : Query × RoundBanks) : Option (Pending × Pending) :=
  if exteriorOpen p.1 then
    let shared := outerRetain p.1 p.2.1
    some (rebuildRound shared p.2.2.1,rebuildRound shared p.2.2.2)
  else none

theorem sharedRound_exact {q f g : Query} {bank first second : Pending}
    (outer : located (other low) q) (left : RoundSplit false q f bank first)
    (right : RoundSplit true q g bank second) :
    sharedRound (q,(bank,(first,second))) =
      if exteriorOpen q then some (Feedback.step f first,Feedback.step g second) else none := by
  unfold sharedRound
  split
  · rename_i gate
    change some (rebuildRound (outerRetain q bank) first,rebuildRound (outerRetain q bank) second) = _
    rw [rebuildRound_exact outer gate left,rebuildRound_exact outer gate right]
  · rfl

theorem initial_round_split (q : Query) (b : Bool) :
    let base := joined (localShell b) q
    RoundSplit b q base (catalogue q.2) (catalogue base.2) := by
  let base := joined (localShell b) q
  refine ⟨⟨(localShell b).1,base_shell_frame b,?_⟩,rfl,fun _ h => h,?_⟩
  · rw [Feedback.initial_exact]
    exact fun _ => Iff.rfl
  · rintro ⟨⟨u,v⟩,s⟩ used hu
    change 5 ≤ u at hu
    have ⟨xu,xv,ord⟩ := catalogue_exact.mp used
    have order : u < v := ord
    have out (n : Nat) (hv : 5 ≤ n) (listed : n ∈ base.2.distinctVars) : n ∈ q.2.distinctVars := by
      have splits : n ∈ (localRows b).vars ∨ n ∈ q.2.vars := by
        simpa only [CNF.mem_distinctVars,base,joined,localShell,CNF.vars,List.map_append,List.flatten_append,
          List.mem_append] using listed
      rcases splits with shellName | ext
      · obtain ⟨lo,hi,_⟩ := active_edge_geometry b
        rcases (local_names b n).mp shellName with rfl | rfl <;> omega
      · exact CNF.mem_distinctVars.mpr ext
    exact catalogue_exact.mpr ⟨out u hu xu,out v (hu.trans (Nat.le_of_lt order)) xv,ord⟩

theorem sharedRound_initial (f : CNF Nat) :
    let q := exteriorOnly f
    let l := phaseInput f false
    let r := phaseInput f true
    let x := catalogue l.2
    let y := catalogue r.2
    sharedRound (q,(catalogue q.2,(x,y))) =
      if exteriorOpen q then some (Feedback.step l x,Feedback.step r y) else none := by
  dsimp only
  rw [shell_phase_product f false,shell_phase_product f true]
  exact sharedRound_exact (exterior_located f)
    (initial_round_split (exteriorOnly f) false) (initial_round_split (exteriorOnly f) true)

end CanonicalResidual.OppositeBinaryBalance.Separated
