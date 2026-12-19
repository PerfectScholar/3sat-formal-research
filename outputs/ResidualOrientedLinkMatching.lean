import ResidualOrientedLinkBatchNative
import ResidualChainMatchingLayoutNative
import CslibFrontier.Computability.Complexity.Problems.BipartitePerfectMatching.Membership

namespace CanonicalResidual.OrientedLinkBatch.Matching

open Cslib.Logic.PL Cslib.Complexity
open Cslib.Algorithms.Lean.MaxFlow (IsMatching)

set_option maxHeartbeats 1050000
set_option maxRecDepth 20000

abbrev Board := List Job × (CNF Nat × CNF Nat)
abbrev Address := Nat × Nat

def board (js : List Job) : Board :=
  (js,(js.map fun j => j.2.1).dedup,(js.map fun j => j.2.2).dedup)

def dimension (d : Board) : Nat := d.2.1.length + d.2.2.length

def read (d : Board) (e : Address) : Option Job :=
  if e.1 < d.2.1.length && e.2 < d.2.2.length then
    let p := d.2.1.getD e.1 []
    let n := d.2.2.getD e.2 []
    d.1.find? fun j => j.2.1 == p && j.2.2 == n
  else none

def word (d : Board) : List Bool :=
  let n := dimension d
  (List.range (n*n)).map fun k => (read d (k/n,k%n)).isSome

def addresses (d : Board) : List Address :=
  (BipartitePerfectMatching.maximumMatching (word d) (dimension d)).dedup

def pick (d : Board) : List Job := (addresses d).filterMap (read d)

def jobs (f : CNF Nat) : List Job :=
  if (selected f).length == (proposed f).length then selected f else pick (board (proposed f))

theorem read_fields {d : Board} {e : Address} {j : Job} (hit : read d e = some j) :
    j ∈ d.1 ∧ j.2.1 = d.2.1.getD e.1 [] ∧ j.2.2 = d.2.2.getD e.2 [] ∧
    e.1 < d.2.1.length ∧ e.2 < d.2.2.length := by
  unfold read at hit
  split at hit
  · rename_i bounds
    change d.1.find? (fun q => q.2.1 == d.2.1.getD e.1 [] &&
      q.2.2 == d.2.2.getD e.2 []) = some j at hit
    obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp bounds
    have props := List.find?_some (p := fun (q : Job) => q.2.1 == d.2.1.getD e.1 [] &&
      q.2.2 == d.2.2.getD e.2 []) hit
    obtain ⟨p,n⟩ := Bool.and_eq_true_iff.mp props
    exact ⟨List.mem_of_find?_eq_some hit,beq_iff_eq.mp p,beq_iff_eq.mp n,
      of_decide_eq_true left,of_decide_eq_true right⟩
  · contradiction

theorem read_exists {d : Board} {e : Address} (left : e.1 < d.2.1.length) (right : e.2 < d.2.2.length)
    {j : Job} (used : j ∈ d.1) (p : j.2.1 = d.2.1.getD e.1 []) (n : j.2.2 = d.2.2.getD e.2 []) :
    (read d e).isSome = true := by
  simp only [read,left,right,decide_true,Bool.and_self,ite_true]
  cases h : d.1.find? (fun q => q.2.1 == d.2.1.getD e.1 [] && q.2.2 == d.2.2.getD e.2 []) with
  | some k => rfl
  | none =>
    have no := List.find?_eq_none.mp h j used
    simp [p,n] at no

theorem word_cell (d : Board) (i j : Fin (dimension d)) :
    BipartitePerfectMatching.graph (word d) (dimension d) (i,j) = (read d (i.val,j.val)).isSome := by
  let n := dimension d
  have positive : 0 < n := Nat.zero_lt_of_lt i.isLt
  have index : j.val+n*i.val < n*n := (finProdFinEquiv (i,j)).isLt
  have size : (word d).length = n*n := by simp [word,n]
  have bound : j.val+n*i.val < (word d).length := size ▸ index
  rw [BipartitePerfectMatching.graph,BipartitePerfectMatching.adj,List.getD_eq_getElem _ _ bound]
  simp only [word,List.getElem_map,List.getElem_range]
  change (read d ((j.val+n*i.val)/n,(j.val+n*i.val)%n)).isSome = _
  rw [Nat.add_mul_div_left _ _ positive,Nat.div_eq_of_lt j.isLt,Nat.zero_add,
    Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt j.isLt]

private abbrev edgeSet (d : Board) :=
  BipartitePerfectMatching.edgeSet (dimension d) (addresses d)

private theorem edgeSet_mem {d : Board} {e : Fin (dimension d) × Fin (dimension d)} :
    e ∈ edgeSet d ↔ (e.1.val,e.2.val) ∈ addresses d :=
  BipartitePerfectMatching.mem_edgeSet

theorem addresses_maximum (d : Board) :
    Cslib.Algorithms.Lean.MaxFlow.IsMaxMatching (BipartitePerfectMatching.graph (word d) (dimension d))
      (edgeSet d) := by
  have unchanged : edgeSet d = BipartitePerfectMatching.edgeSet (dimension d)
      (BipartitePerfectMatching.maximumMatching (word d) (dimension d)) := by
    ext e
    simp only [edgeSet,addresses,List.mem_dedup,BipartitePerfectMatching.mem_edgeSet]
  rw [unchanged]
  exact BipartitePerfectMatching.isMaxMatching_maximumMatching ..

private theorem address_bounds {d : Board} {e : Address} (used : e ∈ addresses d) :
    e.1 < dimension d ∧ e.2 < dimension d :=
  BipartitePerfectMatching.lt_of_mem_maximumMatching (List.mem_dedup.mp used)

private def liftAddress (d : Board) (e : Address) (h : e.1 < dimension d ∧ e.2 < dimension d) :
    Fin (dimension d) × Fin (dimension d) := (⟨e.1,h.1⟩,⟨e.2,h.2⟩)

theorem address_read {d : Board} {e : Address} (used : e ∈ addresses d) : (read d e).isSome = true := by
  let a := liftAddress d e (address_bounds used)
  have yes := (addresses_maximum d).1.1 a (edgeSet_mem.mpr used)
  rw [word_cell] at yes
  exact yes

private theorem address_eq {d : Board} {e a : Address} (he : e ∈ addresses d) (ha : a ∈ addresses d)
    (shared : e.1 = a.1 ∨ e.2 = a.2) : e = a := by
  rcases e with ⟨i,j⟩
  rcases a with ⟨k,l⟩
  obtain ⟨hi,hj⟩ := address_bounds he
  obtain ⟨hk,hl⟩ := address_bounds ha
  have E : (⟨i,hi⟩,⟨j,hj⟩) ∈ edgeSet d := edgeSet_mem.mpr he
  have A : (⟨k,hk⟩,⟨l,hl⟩) ∈ edgeSet d := edgeSet_mem.mpr ha
  rcases shared with first | second
  · dsimp at first
    subst k
    exact Prod.ext rfl (congrArg Fin.val ((addresses_maximum d).1.2.1 _ _ _ E A))
  · dsimp at second
    subst l
    exact Prod.ext (congrArg Fin.val ((addresses_maximum d).1.2.2 _ _ _ E A)) rfl

private theorem source {d : Board} {j : Job} (used : j ∈ pick d) : j ∈ d.1 := by
  obtain ⟨e,_,hit⟩ := List.mem_filterMap.mp used
  exact (read_fields hit).1

private theorem getD_unique {xs : List (Clause Nat)} (unique : xs.Nodup) {i j : Nat}
    (hi : i < xs.length) (hj : j < xs.length) (same : xs.getD i [] = xs.getD j []) : i = j := by
  rw [List.getD_eq_getElem _ _ hi,List.getD_eq_getElem _ _ hj] at same
  exact unique.getElem_inj_iff.mp same

theorem separated {js : List Job} {j k : Job} (hj : j ∈ pick (board js)) (hk : k ∈ pick (board js))
    (share : j.2.1 = k.2.1 ∨ j.2.2 = k.2.2) : j = k := by
  obtain ⟨u,hu,hRead⟩ := List.mem_filterMap.mp hj
  obtain ⟨v,hv,kRead⟩ := List.mem_filterMap.mp hk
  obtain ⟨_,jp,jn,jl,jr⟩ := read_fields hRead
  obtain ⟨_,kp,kn,kl,kr⟩ := read_fields kRead
  have eq : u = v := address_eq hu hv (share.imp
    (fun h => getD_unique (List.nodup_dedup _) jl kl (jp.symm.trans (h.trans kp)))
    (fun h => getD_unique (List.nodup_dedup _) jr kr (jn.symm.trans (h.trans kn))))
  exact Option.some.inj (hRead.symm.trans (eq ▸ kRead))

theorem pick_nodup (js : List Job) : (pick (board js)).Nodup := by
  apply List.Nodup.filterMap _ (List.nodup_dedup _)
  intro u v j hu hv
  obtain ⟨_,lp,ln,lu,ru⟩ := read_fields (show read (board js) u = some j from hu)
  obtain ⟨_,rp,rn,lv,rv⟩ := read_fields (show read (board js) v = some j from hv)
  exact Prod.ext
    (getD_unique (List.nodup_dedup _) lu lv (lp.symm.trans rp))
    (getD_unique (List.nodup_dedup _) ru rv (ln.symm.trans rn))

theorem pick_count (d : Board) : (pick d).length = (addresses d).length := by
  have aux (xs : List Address) (live : ∀ e ∈ xs,(read d e).isSome = true) :
      (xs.filterMap (read d)).length = xs.length := by
    induction xs with
    | nil => rfl
    | cons e es ih =>
      have yes := live e List.mem_cons_self
      have tail := ih (fun p hp => live p (List.mem_cons_of_mem _ hp))
      cases hit : read d e with
      | none => simp [hit] at yes
      | some j => simp [hit,tail]
  exact aux _ (fun _ => address_read)

private theorem edgeSet_count (d : Board) : (edgeSet d).card = (addresses d).length := by
  let drop : (Fin (dimension d) × Fin (dimension d)) ↪ Address :=
    ⟨fun e => (e.1.val,e.2.val),fun u v h =>
      Prod.ext (Fin.ext (congrArg Prod.fst h)) (Fin.ext (congrArg Prod.snd h))⟩
  have same : (edgeSet d).map drop = (addresses d).toFinset := by
    ext e
    constructor
    · intro used
      obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp used
      exact List.mem_toFinset.mpr (edgeSet_mem.mp ha)
    · intro used
      have yes := List.mem_toFinset.mp used
      exact Finset.mem_map.mpr ⟨liftAddress d e (address_bounds yes),edgeSet_mem.mpr yes,rfl⟩
  rw [← Finset.card_map drop,same]
  exact List.toFinset_card_of_nodup (show (addresses d).Nodup from List.nodup_dedup _)

/-- Every alternative batch using distinct premises has at most as many jobs as the matcher. -/
theorem pick_maximum {js alt : List Job} (available : alt ⊆ js)
    (left : (alt.map fun j => j.2.1).Nodup) (right : (alt.map fun j => j.2.2).Nodup) :
    alt.length ≤ (pick (board js)).length := by
  let d := board js
  let job (i : Fin alt.length) := alt[i.val]
  have inLeft (i : Fin alt.length) : (job i).2.1 ∈ d.2.1 :=
    List.mem_dedup.mpr (List.mem_map_of_mem (f := fun j => j.2.1) (available (List.getElem_mem i.isLt)))
  have inRight (i : Fin alt.length) : (job i).2.2 ∈ d.2.2 :=
    List.mem_dedup.mpr (List.mem_map_of_mem (f := fun j => j.2.2) (available (List.getElem_mem i.isLt)))
  let addr (i : Fin alt.length) : Address := (d.2.1.idxOf (job i).2.1,d.2.2.idxOf (job i).2.2)
  have boundLeft (i : Fin alt.length) : (addr i).1 < d.2.1.length := List.idxOf_lt_length_of_mem (inLeft i)
  have boundRight (i : Fin alt.length) : (addr i).2 < d.2.2.length := List.idxOf_lt_length_of_mem (inRight i)
  have getLeft (i : Fin alt.length) : d.2.1.getD (addr i).1 [] = (job i).2.1 := by
    rw [List.getD_eq_getElem _ _ (boundLeft i),List.getElem_idxOf]
  have getRight (i : Fin alt.length) : d.2.2.getD (addr i).2 [] = (job i).2.2 := by
    rw [List.getD_eq_getElem _ _ (boundRight i),List.getElem_idxOf]
  let edge (i : Fin alt.length) := liftAddress d (addr i)
    ⟨(boundLeft i).trans_le (Nat.le_add_right ..),(boundRight i).trans_le (Nat.le_add_left ..)⟩
  have leftUnique (i j : Fin alt.length) (eq : (edge i).1 = (edge j).1) : i = j := by
    have index : (addr i).1 = (addr j).1 := congrArg Fin.val eq
    have equal : (job i).2.1 = (job j).2.1 := (getLeft i).symm.trans (index ▸ getLeft j)
    apply Fin.ext
    exact (left.getElem_inj_iff (hi := by simpa only [List.length_map] using i.isLt)
      (hj := by simpa only [List.length_map] using j.isLt)).mp
      (by simpa [job] using equal)
  have rightUnique (i j : Fin alt.length) (eq : (edge i).2 = (edge j).2) : i = j := by
    have index : (addr i).2 = (addr j).2 := congrArg Fin.val eq
    have equal : (job i).2.2 = (job j).2.2 := (getRight i).symm.trans (index ▸ getRight j)
    apply Fin.ext
    exact (right.getElem_inj_iff (hi := by simpa only [List.length_map] using i.isLt)
      (hj := by simpa only [List.length_map] using j.isLt)).mp
      (by simpa [job] using equal)
  let alternative := (Finset.univ : Finset (Fin alt.length)).image edge
  have matching : IsMatching (BipartitePerfectMatching.graph (word d) (dimension d)) alternative := by
    refine ⟨?_,?_,?_⟩
    · intro e used
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp used
      rcases h : edge i with ⟨p,q⟩
      rw [word_cell]
      have yes := read_exists (boundLeft i) (boundRight i) (available (List.getElem_mem i.isLt))
        (getLeft i).symm (getRight i).symm
      have same := congrArg (fun z : Fin (dimension d) × Fin (dimension d) => (z.1.val,z.2.val)) h
      exact same ▸ yes
    · intro a p q hp hq
      obtain ⟨i,_,leftCoord⟩ := Finset.mem_image.mp hp
      obtain ⟨j,_,rightCoord⟩ := Finset.mem_image.mp hq
      have eq := leftUnique i j ((congrArg Prod.fst leftCoord).trans (congrArg Prod.fst rightCoord).symm)
      exact congrArg Prod.snd (leftCoord.symm.trans (eq ▸ rightCoord))
    · intro p q a hp hq
      obtain ⟨i,_,leftCoord⟩ := Finset.mem_image.mp hp
      obtain ⟨j,_,rightCoord⟩ := Finset.mem_image.mp hq
      have eq := rightUnique i j ((congrArg Prod.snd leftCoord).trans (congrArg Prod.snd rightCoord).symm)
      exact congrArg Prod.fst (leftCoord.symm.trans (eq ▸ rightCoord))
  have cap := (addresses_maximum d).2 alternative matching
  have count : alternative.card = alt.length := by
    change (Finset.univ.image edge).card = _
    rw [Finset.card_image_of_injective _ (fun i j eq => leftUnique i j (congrArg Prod.fst eq))]
    simp
  rw [count,edgeSet_count] at cap
  simpa only [pick_count] using cap

theorem jobs_maximum {f : CNF Nat} {alt : List Job} (available : alt ⊆ proposed f)
    (left : (alt.map fun j => j.2.1).Nodup) (right : (alt.map fun j => j.2.2).Nodup) :
    alt.length ≤ (jobs f).length := by
  unfold jobs
  split
  · rename_i same
    rw [beq_iff_eq.mp same]
    exact (left.of_map _).length_le_of_subset available
  · exact pick_maximum available left right

private theorem pick_valid (f : CNF Nat) : ValidBatch f (pick (board (proposed f))) := by
  have ready : ∀ j ∈ pick (board (proposed f)), Ready f j := fun _ h => proposed_ready (source h)
  refine ⟨ready,?_⟩
  intro j k hj hk names
  have sizes := (ready j hj).2.2
  have other := (ready k hk).2.2
  have notSame : j ≠ k := fun eq => names (congrArg Prod.fst eq).symm
  have touchOff (r : Clause Nat) (inF : r ∈ f) (noP : r ≠ k.2.1) (noN : r ≠ k.2.2) :
      incident k.1 r = false :=
    Bool.eq_false_of_not_eq_true (fun hit => (sides_only (ready k hk) inF hit).elim noP noN)
  have inLeft : j.2.1 ∈ f :=
    (side_mem.mp ((ready j hj).1.symm ▸ List.mem_singleton_self _)).1
  have inRight : j.2.2 ∈ f :=
    (side_mem.mp ((ready j hj).2.1.symm ▸ List.mem_singleton_self _)).1
  refine ⟨touchOff _ inLeft (fun eq => notSame (separated hj hk (.inl eq))) ?_,
    touchOff _ inRight ?_ (fun eq => notSame (separated hj hk (.inr eq)))⟩
  · intro h
    have same := congrArg List.length h
    omega
  · intro h
    have same := congrArg List.length h
    omega

theorem jobs_valid (f : CNF Nat) : ValidBatch f (jobs f) := by
  unfold jobs
  split
  · exact selected_valid f
  · exact pick_valid f

theorem jobs_nodup (f : CNF Nat) : (jobs f).Nodup := by
  unfold jobs
  split
  · exact selected_nodup f
  · exact pick_nodup _

def reduceMatched (f : CNF Nat) : CNF Nat := applyJobs f (jobs f)

theorem reduceMatched_exact (f : CNF Nat) (a : Nat → Bool) :
    (reduceMatched f).eval a = true ↔
      ∃ b : Nat → Bool, f.eval b = true ∧ ∀ v, (∀ j ∈ jobs f,j.1 ≠ v) → b v = a v :=
  applyJobs_exact (jobs_valid f) a

theorem reduceMatched_sat (f : CNF Nat) : (reduceMatched f).Satisfiable ↔ f.Satisfiable :=
  applyJobs_sat (jobs_valid f)

theorem reduceMatched_width {f : CNF Nat} (small : ∀ r ∈ f,r.length ≤ 3) :
    ∀ r ∈ reduceMatched f,r.length ≤ 3 :=
  applyJobs_width (jobs_valid f) small

theorem reduceMatched_length (f : CNF Nat) :
    (reduceMatched f).length + (jobs f).length ≤ f.length :=
  applyJobs_length (jobs_valid f) (jobs_nodup f)

def prepare (f : CNF Nat) : CNF Nat :=
  ChainMatching.Layout.layout (ChainMatching.Layout.clean
    (CompanionCollapse.collapse (CompanionCollapse.collapse (reduceMatched (CompanionCollapse.collapse f)))))

theorem prepare_sat (f : CNF Nat) : (prepare f).Satisfiable ↔ f.Satisfiable := by
  unfold prepare
  have layoutSat (g : CNF Nat) : (ChainMatching.Layout.layout g).Satisfiable ↔ g.Satisfiable :=
    exists_congr (fun a => by rw [ChainMatching.Layout.layout_exact])
  have cleanSat (g : CNF Nat) : (ChainMatching.Layout.clean g).Satisfiable ↔ g.Satisfiable :=
    exists_congr (ChainMatching.Layout.clean_exact g)
  simp only [layoutSat,cleanSat,CompanionCollapse.collapse_sat,reduceMatched_sat]

def run (f : CNF Nat) : Option Bool :=
  let g := prepare f
  if ChainMatching.reject g then some false
  else if Reduction.binary g then some (TwoSAT.solve g) else ChainMatching.Layout.run f

theorem run_exact {f : CNF Nat} {b : Bool} (hit : run f = some b) : b = true ↔ f.Satisfiable := by
  change (if ChainMatching.reject (prepare f) then some false
    else if Reduction.binary (prepare f) then some (TwoSAT.solve (prepare f))
    else ChainMatching.Layout.run f) = some b at hit
  split at hit
  · rename_i rejects
    obtain rfl := (Option.some.inj hit).symm
    have no := (ChainMatching.reject_sound rejects)
    simpa using fun yes => no ((prepare_sat f).mpr yes)
  · split at hit
    · rename_i yes
      obtain rfl := (Option.some.inj hit).symm
      have thin : ∀ r ∈ prepare f,r.length ≤ 2 := fun r used =>
        of_decide_eq_true (List.all_eq_true.mp yes r used)
      exact ((TwoSAT.solve_eq_true_iff _).trans (and_iff_right thin)).trans (prepare_sat f)
    · exact ChainMatching.Layout.run_exact hit

theorem run_retains {f : CNF Nat} {b : Bool} (old : ChainMatching.Layout.run f = some b) :
    run f = some b := by
  cases result : run f with
  | some c =>
    have eq : c = b := Bool.eq_iff_iff.mpr ((run_exact result).trans (ChainMatching.Layout.run_exact old).symm)
    rw [eq]
  | none =>
    simp only [run] at result
    split at result
    · contradiction
    · split at result
      · contradiction
      · simp [old] at result

end CanonicalResidual.OrientedLinkBatch.Matching
