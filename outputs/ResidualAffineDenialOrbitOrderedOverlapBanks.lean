import ResidualAffineDenialOrbitOrderedOverlap
import ResidualAffineDenialOrbitTwoKernelRecognition

namespace CanonicalResidual.PhaseJoin.AffineDenialOrbit.Cells.OrderedOverlap

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open AffineRows (Equations)
open AffineCoverLeaf (Query SAT)
open AffineClauseVolume (Bits Covered extend worlds mem_worlds nonempty_worlds)
open AffineRelativeBasis (holds_append)
open GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome
open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors

set_option maxRecDepth 15000
set_option maxHeartbeats 3500000

def group (q : Query) (ds : List Equations) (pivot : Equations) : Query :=
  (q.1, ds.filter fun d => Parallels.parallel (q.1 ++ pivot) (q.1 ++ d))

def attempts (q : Query) : List (Option Table) :=
  let ds := liveDenials q
  ds.map fun pivot => Cells.compile (group q ds pivot)

def compileBanks (q : Query) : List Table :=
  ((attempts q).filterMap id).dedup

def precision (tabs : List Table) : Nat :=
  2 * (tabs.map fun t => t.1.length).sum

def singleMass (cap : Nat) (base : Equations) (t : Table) : Nat :=
  t.2.length * TwoKernels.weight cap base t.1

def jointMass (cap : Nat) (base : Equations) (t u : Table) : Nat :=
  let tags := TwoKernels.marked (base,(t,u))
  TwoKernels.joined tags.1 tags.2 * TwoKernels.weight cap base (t.1 ++ u.1)

def matrix (base : Equations) (tabs : List Table) : Matrix :=
  let cap := precision tabs
  (2^cap,tabs.map (singleMass cap base),tabs.map fun t => tabs.map (jointMass cap base t))

def run (q : Query) : Option Bool :=
  if XORSAT.solve q.1 then tally (matrix q.1 (compileBanks q)) else some false

private theorem group_compiles (q : Query) (ds : List Equations) (pivot : Equations) :
    ∃ t, Cells.compile (group q ds pivot) = some t := by
  apply TwoKernels.compile_uniform
  intro a ha b hb
  exact TwoKernels.sameKernel_trans
    (TwoKernels.sameKernel_symm (List.mem_filter.mp (live_mem.mp ha).1).2)
    (List.mem_filter.mp (live_mem.mp hb).1).2

theorem compiled_from {q : Query} {t : Table} :
    t ∈ compileBanks q ↔
      ∃ p ∈ liveDenials q, Cells.compile (group q (liveDenials q) p) = some t := by
  simp [compileBanks,attempts,List.mem_filterMap]

theorem banks_models {q : Query} {a : Assignment} (fit : q.1.Holds a) :
    (∃ t ∈ compileBanks q, signature t.1 a ∈ t.2) ↔ ∃ d ∈ q.2,d.Holds a := by
  constructor
  · rintro ⟨⟨key,words⟩,ht,bad⟩
    obtain ⟨p,_,done⟩ := compiled_from.mp ht
    obtain ⟨d,hd,sat⟩ := (Cells.compile_models done fit).mp bad
    exact ⟨d,(live_mem.mp (List.mem_filter.mp hd).1).1,sat⟩
  · rintro ⟨d,hd,bad⟩
    have uses := live_mem.mpr ⟨hd,⟨a,(holds_append ..).mpr ⟨fit,bad⟩⟩⟩
    have self := (Parallels.parallel_exact (q.1 ++ d) (q.1 ++ d)).mpr (fun _ => Iff.rfl)
    obtain ⟨⟨key,words⟩,done⟩ := group_compiles q (liveDenials q) d
    refine ⟨(key,words),compiled_from.mpr ⟨d,uses,done⟩,?_⟩
    exact (Cells.compile_models done fit).mpr ⟨d,List.mem_filter.mpr ⟨uses,self⟩,bad⟩

theorem bank_shape {q : Query} (live : XORSAT.Satisfiable q.1) {t : Table}
    (ht : t ∈ compileBanks q) :
    t.2.Nodup ∧ ∀ w ∈ t.2, w.length = t.1.length ∧
      XORSAT.Satisfiable (TwoKernels.leftRegion q.1 t.1 w) := by
  obtain ⟨key,words⟩ := t
  obtain ⟨p,_,done⟩ := compiled_from.mp ht
  obtain ⟨nd,_,width⟩ := Cells.compile_sparse done
  refine ⟨nd,fun w hw => ⟨width w hw,?_⟩⟩
  obtain ⟨a,fit,obs⟩ := Cells.compile_surjective done live (width w hw)
  exact ⟨a,(holds_append ..).mpr ⟨fit,(TwoKernels.pinned_exact (width w hw) _).mpr obs⟩⟩

private theorem cap_bound {tabs : List Table} {t : Table} (ht : t ∈ tabs) :
    t.1.length ≤ (tabs.map fun t => t.1.length).sum :=
  List.le_sum_of_mem (List.mem_map_of_mem ht)

private theorem matrix_loss (base : Equations) (tabs : List Table) (i : Nat) (hi : i < tabs.length) :
    loss (matrix base tabs) i = singleMass (precision tabs) base tabs[i] := by
  simp [loss,matrix,List.getD_eq_getElem?_getD,hi]

private theorem matrix_pair (base : Equations) (tabs : List Table) (j i : Nat)
    (hj : j < tabs.length) (hi : i < tabs.length) :
    pair (matrix base tabs) j i = jointMass (precision tabs) base tabs[j] tabs[i] := by
  simp [pair,matrix,List.getD_eq_getElem?_getD,hi,hj]


attribute [local irreducible] compileBanks liveDenials matrix

noncomputable def tableEvent (s : Finset Nat) (base : Equations) (tabs : List Table)
    (i : Nat) : Finset (Bits s) :=
  TwoKernels.events s base (tabs.getD i ([],[]))

noncomputable def eventAt (s : Finset Nat) (q : Query) (i : Nat) : Finset (Bits s) :=
  tableEvent s q.1 (compileBanks q) i

theorem compiled_scope {s : Finset Nat} {q : Query} {t : Table}
    (all : ∀ d ∈ q.2, Covered s d) (used : t ∈ compileBanks q) : Covered s t.1 := by
  obtain ⟨p,_,done⟩ := compiled_from.mp used
  let a := group q (liveDenials q) p
  have compiled : Cells.compile a = some t := done
  have contents : t.1 = chart a.1 (liveDenials a) := by
    unfold Cells.compile assemble at compiled
    dsimp only at compiled
    split at compiled
    · exact (congrArg Prod.fst (Option.some.inj compiled)).symm
    · contradiction
  rw [contents]
  have headScope : Covered s ((liveDenials a).headD []) := by
    cases seen : liveDenials a with
    | nil => simp [AffineClauseVolume.Covered]
    | cons d ds =>
      have dMem : d ∈ liveDenials a := seen ▸ List.mem_cons_self
      have prev : d ∈ (liveDenials q).filter (fun r => Parallels.parallel (q.1 ++ p) (q.1 ++ r)) :=
        (live_mem.mp dMem).1
      exact all d (live_mem.mp (List.mem_filter.mp prev).1).1
  intro f hf v hv
  unfold chart at hf
  have src := List.mem_reverse.mp ((AffineRelativeBasis.select_sublist ..).subset hf)
  obtain ⟨orig,ho,rfl⟩ := List.mem_map.mp src
  exact headScope orig ho v hv

theorem table_measures {base : Equations} {tabs : List Table} {s : Finset Nat}
    (live : XORSAT.Satisfiable base) (baseScope : Covered s base)
    (chartScope : ∀ t ∈ tabs, Covered s t.1)
    (shape : ∀ t ∈ tabs, t.2.Nodup ∧ ∀ w ∈ t.2, w.length = t.1.length ∧
      XORSAT.Satisfiable (TwoKernels.leftRegion base t.1 w)) :
    Measures (matrix base tabs) (2^(precision tabs)) (worlds s base) (tableEvent s base tabs) := by
  classical
  let cap := precision tabs
  let e := tableEvent s base tabs
  change Measures (matrix base tabs) (2^cap) (worlds s base) e
  have indexLen : (matrix base tabs).2.1.length = tabs.length := by simp [matrix]
  have atTable (i : Nat) (hi : i < tabs.length) : tabs.getD i ([],[]) = tabs[i] := by
    simp [List.getD_eq_getElem?_getD,hi]
  have memEvent (i : Nat) (hi : i < tabs.length) (w : Bits s) :
      w ∈ e i ↔ w ∈ worlds s base ∧ signature tabs[i].1 (extend s w) ∈ tabs[i].2 := by
    change w ∈ TwoKernels.events s base (tabs.getD i ([],[])) ↔ _
    rw [atTable i hi]
    exact Finset.mem_filter.trans (and_congr_right fun _ => List.mem_toFinset)
  exact {
    positive := Nat.pow_pos (by decide)
    capacity := by simp [cap,matrix]
    subset := fun i hi w hw => ((memEvent i (indexLen ▸ hi) w).mp hw).1
    single := fun i hi => by
      have h := indexLen ▸ hi
      obtain ⟨nd,fit⟩ := shape _ (List.getElem_mem h)
      have leCap : tabs[i].1.length ≤ cap := by
        have hb := cap_bound (List.getElem_mem h)
        unfold cap precision
        omega
      simp only [e,tableEvent,atTable i h,matrix_loss base tabs i h]
      exact TwoKernels.bank_mass baseScope (chartScope _ (List.getElem_mem h)) leCap nd fit
    double := fun j hj i hi => by
      have hj' := indexLen ▸ hj
      have hi' := lt_trans hi hj'
      obtain ⟨ndj,fitj⟩ := shape _ (List.getElem_mem hj')
      obtain ⟨ndi,fiti⟩ := shape _ (List.getElem_mem hi')
      have leCap : tabs[j].1.length + tabs[i].1.length ≤ cap := by
        have hcj := cap_bound (List.getElem_mem hj')
        have hci := cap_bound (List.getElem_mem hi')
        unfold cap precision
        omega
      simp only [e,tableEvent,atTable j hj',atTable i hi',matrix_pair base tabs j i hj' hi']
      exact TwoKernels.shared_mass leCap baseScope (chartScope _ (List.getElem_mem hj'))
        (chartScope _ (List.getElem_mem hi')) ndj ndi fitj (fun w hw => (fiti w hw).1)
    live := Finset.card_pos.mpr ((nonempty_worlds baseScope).mpr live) }

private theorem matrix_measures (q : Query) {s : Finset Nat} (live : XORSAT.Satisfiable q.1)
    (baseScope : Covered s q.1) (chartScope : ∀ t ∈ compileBanks q, Covered s t.1) :
    Measures (matrix q.1 (compileBanks q)) (2^(precision (compileBanks q)))
      (worlds s q.1) (eventAt s q) :=
  table_measures live baseScope chartScope (fun _ => bank_shape live)

noncomputable def survivors (s : Finset Nat) (q : Query) : Finset (Bits s) := by
  classical
  exact (worlds s q.1).filter fun a => ∀ d ∈ q.2, ¬ d.Holds (extend s a)

theorem mem_survivors {s : Finset Nat} {q : Query} {a : Bits s} :
    a ∈ survivors s q ↔ q.1.Holds (extend s a) ∧ ∀ d ∈ q.2, ¬ d.Holds (extend s a) := by
  classical
  simp [survivors,mem_worlds]

theorem remaining_exact (q : Query) {s : Finset Nat} (live : XORSAT.Satisfiable q.1)
    (baseScope : Covered s q.1) (denialsScope : ∀ d ∈ q.2, Covered s d) {n : Nat}
    (ok : remainingMass (matrix q.1 (compileBanks q)) = some n) :
    n * (worlds s q.1).card = 2^(precision (compileBanks q)) * (survivors s q).card := by
  classical
  let tabs := compileBanks q
  have measure := matrix_measures q live baseScope (fun _ ht => compiled_scope denialsScope ht)
  have idx : (matrix q.1 tabs).2.1.length = tabs.length := by simp [matrix]
  have hits (a : Bits s) (fit : a ∈ worlds s q.1) :
      a ∈ union (List.range tabs.length) (eventAt s q) ↔
        ∃ d ∈ q.2, d.Holds (extend s a) := by
    rw [← banks_models (q := q) (mem_worlds.mp fit),mem_union]
    constructor
    · rintro ⟨i,hi,used⟩
      have hi' := List.mem_range.mp hi
      have lookup : tabs.getD i ([],[]) = tabs[i] := by simp [List.getD_eq_getElem?_getD,hi']
      change a ∈ TwoKernels.events s q.1 (tabs.getD i ([],[])) at used
      rw [lookup] at used
      exact ⟨_,List.getElem_mem hi',List.mem_toFinset.mp (Finset.mem_filter.mp used).2⟩
    · rintro ⟨t,ht,bad⟩
      obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp ht
      change i < tabs.length at hi
      have lookup : tabs.getD i ([],[]) = tabs[i] := by simp [List.getD_eq_getElem?_getD,hi]
      refine ⟨i,List.mem_range.mpr hi,?_⟩
      change a ∈ TwoKernels.events s q.1 (tabs.getD i ([],[]))
      rw [lookup]
      exact Finset.mem_filter.mpr ⟨fit,List.mem_toFinset.mpr bad⟩
  have same :
      (worlds s q.1) \ union (List.range tabs.length) (eventAt s q) = survivors s q := by
    ext a
    rw [Finset.mem_sdiff,mem_survivors,← (mem_worlds (s := s) (F := q.1) (a := a))]
    constructor
    · rintro ⟨fit,no⟩
      exact ⟨fit,fun d hd bad => no ((hits a fit).mpr ⟨d,hd,bad⟩)⟩
    · rintro ⟨fit,avoid⟩
      exact ⟨fit,fun hit => by obtain ⟨d,hd,bad⟩ := (hits a fit).mp hit; exact avoid d hd bad⟩
  have eq := remainingMass_exact measure ok
  change n * (worlds s q.1).card = 2 ^ precision tabs * (survivors s q).card
  rwa [idx,same] at eq

theorem matrix_exact (q : Query) (live : XORSAT.Satisfiable q.1) {b : Bool}
    (ok : tally (matrix q.1 (compileBanks q)) = some b) : b = true ↔ SAT q := by
  classical
  let tabs := compileBanks q
  let base := q.1
  let joined := base ++ tabs.flatMap Prod.fst
  let s := (XORSAT.labels joined).toFinset
  let e := eventAt s q
  have allScope : Covered s joined := fun f hf v hv =>
    List.mem_toFinset.mpr (XORSAT.mem_labels.mpr ⟨f,hf,hv⟩)
  have baseScope : Covered s base := fun f hf => allScope f (List.mem_append_left _ hf)
  have chartScope (t : Table) (ht : t ∈ tabs) : Covered s t.1 := fun f hf =>
    allScope f (List.mem_append_right _ (List.mem_flatMap.mpr ⟨t,ht,hf⟩))
  have indexLen : (matrix base tabs).2.1.length = tabs.length := by simp [matrix]
  have atTable (i : Nat) (hi : i < tabs.length) : tabs.getD i ([],[]) = tabs[i] := by
    simp [List.getD_eq_getElem?_getD,hi]
  have memEvent (i : Nat) (hi : i < tabs.length) (w : Bits s) :
      w ∈ e i ↔ w ∈ worlds s base ∧ signature tabs[i].1 (extend s w) ∈ tabs[i].2 := by
    change w ∈ TwoKernels.events s base (tabs.getD i ([],[])) ↔ _
    rw [atTable i hi]
    exact Finset.mem_filter.trans (and_congr_right fun _ => List.mem_toFinset)
  have m := matrix_measures q live baseScope chartScope
  rw [tally_exact m ok]
  constructor
  · rintro ⟨w,hw,absence⟩
    have fit := mem_worlds.mp hw
    refine ⟨extend s w,fit,?_⟩
    intro d hd bad
    obtain ⟨t,ht,used⟩ := (banks_models fit).mpr ⟨d,hd,bad⟩
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp ht
    exact absence i (indexLen.symm ▸ hi) ((memEvent i hi w).mpr ⟨hw,used⟩)
  · rintro ⟨a,fit,clear⟩
    let w : Bits s := fun v => a v
    have hw : w ∈ worlds s base := by
      apply mem_worlds.mpr
      intro f hf
      have same : f.vars.map (extend s w) = f.vars.map a := by
        apply List.map_congr_left
        intro v hv
        simp [extend,w,baseScope f hf v hv]
      change (f.vars.map (extend s w)).sum = f.rhs
      rw [same]
      exact fit f hf
    refine ⟨w,hw,fun i hi used => ?_⟩
    have h := indexLen ▸ hi
    have bad := ((memEvent i h w).mp used).2
    have seen : signature tabs[i].1 a ∈ tabs[i].2 := by
      simpa only [w,TwoKernels.scope_signature (chartScope _ (List.getElem_mem h))] using bad
    obtain ⟨d,hd,sat⟩ := (banks_models fit).mp ⟨_,List.getElem_mem h,seen⟩
    exact clear d hd sat

theorem run_exact {q : Query} {b : Bool} (ok : run q = some b) : b = true ↔ SAT q := by
  unfold run at ok
  split at ok
  · rename_i live
    exact matrix_exact q ((XORSAT.solve_eq_true_iff _).mp live) ok
  · rename_i no
    have h : b = false := (Option.some.inj ok).symm
    simp only [h,Bool.false_eq_true,false_iff]
    rintro ⟨a,ha,_⟩
    exact no ((XORSAT.solve_eq_true_iff _).mpr ⟨a,ha⟩)

#print axioms banks_models
#print axioms table_measures
#print axioms remaining_exact
#print axioms matrix_exact
#print axioms run_exact
end CanonicalResidual.PhaseJoin.AffineDenialOrbit.Cells.OrderedOverlap
