import ResidualNAEQuadraticCliqueSymmetricPairRootDebit
import ResidualNAEQuadraticCliqueSymmetricPairMatrixEntry
import ResidualProbeSharedSeedPairComponents

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.RootDebit

open DensePairs.SoftLock.PairBand (endpoints)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover
open ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.IncidentEquality.Batch
  (aliases lookup representative)
open Iteration (Feasible)

set_option maxHeartbeats 3000000

def graph (es : List Coupling) (ps : List Key) : List (Nat × Nat) :=
  ((pairs ps).filter (fun pq => bias es pq.1 pq.2 != 0)).map (fun pq => (pq.1.1,pq.2.1))

def identifiers (ps : List Key) (table : List (Nat × Nat)) : List Nat :=
  (ps.map (fun p => lookup table p.1)).eraseDups

def blockFor (ps : List Key) (table : List (Nat × Nat)) (label : Nat) : List Key :=
  ps.filter (fun p => lookup table p.1 == label)

def branches (es : List Coupling) (ps : List Key) : List (List Key) :=
  let table := aliases (graph es ps)
  (identifiers ps table).map (blockFor ps table)

private theorem one_bucket {keys : List Nat} (nd : keys.Nodup) {k : Nat} (seen : k ∈ keys) (v : Int) :
    (keys.map (fun i => if k == i then v else 0)).sum = v := by
  induction keys with
  | nil => simp at seen
  | cons j tail ih =>
    obtain ⟨fresh,clean⟩ := List.nodup_cons.mp nd
    rcases List.mem_cons.mp seen with first | rest
    · subst j
      have blanks : tail.map (fun i => if k == i then v else 0) = tail.map (fun _ => (0 : Int)) := by
        apply List.map_congr_left
        intro i hi
        have off : k ≠ i := fun eq => fresh (by rwa [eq])
        simp [off]
      rw [List.map_cons,List.sum_cons,blanks]
      simp
    · have off : k ≠ j := fun eq => fresh (by rwa [← eq])
      simpa [off] using ih clean rest

private theorem sum_buckets (xs : List α) (label : α → Nat) (f : α → Int) {keys : List Nat}
    (nd : keys.Nodup) (cover : ∀ p ∈ xs, label p ∈ keys) :
    (xs.map f).sum =
      (keys.map (fun k => ((xs.filter (fun x => label x == k)).map f).sum)).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons]
    rw [ih (fun p hp => cover p (List.mem_cons_of_mem _ hp))]
    have terms : (keys.map (fun k => (((x::xs).filter (fun p => label p == k)).map f).sum)) =
        keys.map (fun k => (if label x == k then f x else 0) +
          ((xs.filter (fun p => label p == k)).map f).sum) := by
      apply List.map_congr_left
      intro k _
      by_cases eq : label x = k <;> simp [eq]
    rw [terms,List.sum_map_add,one_bucket nd (cover x List.mem_cons_self)]

theorem pairs_filter (ps : List α) (test : α → Bool) :
    pairs (ps.filter test) = (pairs ps).filter (fun pq => test pq.1 && test pq.2) := by
  induction ps with
  | nil => simp [pairs,tails]
  | cons p tail ih =>
    cases h : test p
    · simp [h,List.filter_append,List.filter_map,Function.comp_def,ih]
    · simp [h,List.filter_append,List.filter_map,Function.comp_def,ih]

theorem sum_zero_outside (xs : List α) (f : α → Int) (u v : α → Bool)
    (zero : ∀ x ∈ xs, u x = true → v x = false → f x = 0) :
    ((xs.filter u).map f).sum = ((xs.filter (fun x => u x && v x)).map f).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have tail := ih (fun y hy => zero y (List.mem_cons_of_mem x hy))
    cases h : u x <;> cases j : v x
    · simpa [h,j] using tail
    · simpa [h,j] using tail
    · simpa [h,j,zero x List.mem_cons_self h j] using tail
    · simp [h,j,tail]

private theorem component_bonds (es : List Coupling) (ps : List Key) (a : Nat → Bool) :
    ((pairs ps).map (fun pq => cross es pq.1 a pq.2)).sum =
      ((branches es ps).map (fun qs => ((pairs qs).map (fun pq => cross es pq.1 a pq.2)).sum)).sum := by
  let table := aliases (graph es ps)
  let label := fun p : Key => lookup table p.1
  let keys := identifiers ps table
  have cover (p : Key) (h : p ∈ ps) : label p ∈ keys :=
    List.mem_eraseDups.mpr (List.mem_map_of_mem h)
  let f := fun pq : Key × Key => cross es pq.1 a pq.2
  have eq := sum_buckets (pairs ps) (fun pq => label pq.1) f (List.nodup_eraseDups (ps.map label))
    (fun pq hp => cover pq.1 (pair_members hp).1)
  change ((pairs ps).map f).sum =
    (((keys.map (blockFor ps table)).map (fun qs => ((pairs qs).map f).sum))).sum
  rw [eq,List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro k _
  change (((pairs ps).filter (fun pq => label pq.1 == k)).map f).sum =
    ((pairs (blockFor ps table k)).map f).sum
  rw [blockFor,pairs_filter]
  apply sum_zero_outside
  intro pq hp first second
  have left := beq_iff_eq.mp first
  by_contra nonzero
  have bias_ne : bias es pq.1 pq.2 ≠ 0 := fun hz => nonzero (by simp [f,cross,hz])
  have used : (pq.1.1,pq.2.1) ∈ graph es ps :=
    List.mem_map.mpr ⟨pq,List.mem_filter.mpr ⟨hp,by simpa using bias_ne⟩,rfl⟩
  have same : label pq.1 = label pq.2 := Components.edge_labels used
  have yes : (label pq.2 == k) = true := beq_iff_eq.mpr (same.symm.trans left)
  rw [yes] at second
  cases second

private theorem component_nodes (es : List Coupling) (ps : List Key) (f : Key → Int) :
    (ps.map f).sum = ((branches es ps).map (fun qs => (qs.map f).sum)).sum := by
  let table := aliases (graph es ps)
  let label := fun p : Key => lookup table p.1
  have eq := sum_buckets ps label f (List.nodup_eraseDups (ps.map label))
    (fun p h => List.mem_eraseDups.mpr (List.mem_map_of_mem h))
  simpa only [branches,identifiers,blockFor,List.map_map,Function.comp_def] using eq

theorem branch_partition (es : List Coupling) (root : Key) (ps : List Key) (a : Nat → Bool) :
    branchEnergy es root ps a = ((branches es ps).map (fun qs => branchEnergy es root qs a)).sum := by
  have parts := component_bonds es ps a
  have unary := component_nodes es ps (fun p => -2*lock es p*(difference a p)^2)
  have linked := component_nodes es ps (cross es root a)
  change ((pairs ps).map (fun pq => 2*bias es pq.1 pq.2*difference a pq.1*difference a pq.2)).sum = _ at parts
  unfold branchEnergy defectEnergy
  rw [unary,parts,linked]
  simp only [cross,List.sum_map_add]

theorem branch_endpoints {es : List Coupling} {ps qs : List Key} (hit : qs ∈ branches es ps)
    (nd : (endpoints ps).Nodup) : (endpoints qs).Nodup := by
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp hit
  exact nd.sublist (List.filter_sublist.flatMap _)

def symmetricBias (es : List Coupling) (ps : List Key) : Bool :=
  ps.all (fun p => ps.all (fun q => bias es p q == bias es q p))

private theorem pair_sum_perm {xs ys : List α} (perm : xs.Perm ys) (f : α × α → Int)
    (sym : ∀ x y, f (x,y) = f (y,x)) : ((pairs xs).map f).sum = ((pairs ys).map f).sum := by
  induction perm with
  | nil => rfl
  | cons p k ih =>
    simp only [pairs_cons,List.map_append,List.sum_append,List.map_map,Function.comp_def,ih]
    rw [(k.map (fun q => f (p,q))).sum_eq]
  | swap x y l =>
    simp only [pairs_cons,List.map_append,List.map_cons,List.sum_append,List.sum_cons,List.map_map,
      Function.comp_def,sym y x]
    ring
  | trans _ _ a b => exact a.trans b

theorem defect_perm {es : List Coupling} {ps qs : List Key} (perm : ps.Perm qs)
    (symmetry : symmetricBias es ps = true) (a : Nat → Bool) : defectEnergy es ps a = defectEnergy es qs a := by
  let f := fun pq : Key × Key => cross es pq.1 a pq.2
  let g := fun pq : Key × Key => f pq + f (pq.2,pq.1)
  have sym {p q : Key} (hp : p ∈ ps) (hq : q ∈ ps) : f (p,q) = f (q,p) := by
    have eq := beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp symmetry p hp) q hq)
    unfold f cross
    rw [eq]
    ring
  have paired (us : List Key) (sub : us ⊆ ps) :
      ((pairs us).map g).sum = ((pairs us).map f).sum + ((pairs us).map f).sum := by
    unfold g
    rw [List.sum_map_add]
    congr 1
    apply congrArg List.sum
    apply List.map_congr_left
    intro pq h
    obtain ⟨left,right⟩ := pair_members h
    exact sym (sub right) (sub left)
  have equal := pair_sum_perm perm g (fun p q => add_comm _ _)
  rw [paired ps (fun _ h => h),paired qs (fun _ h => perm.mem_iff.mpr h)] at equal
  have unary := (perm.map (fun p => -2*lock es p*(difference a p)^2)).sum_eq
  change (ps.map (fun p => -2*lock es p*(difference a p)^2)).sum + ((pairs ps).map f).sum =
    (qs.map (fun p => -2*lock es p*(difference a p)^2)).sum + ((pairs qs).map f).sum
  omega

def acceptRoot (es : List Coupling) (ps : List Key) (root : Key) : Bool :=
  let debits := (branches es (ps.erase root)).map (debit es root)
  debits.all Option.isSome && decide ((debits.map (fun v => v.getD 0)).sum ≤ penalty es root)

private theorem accept_root_sound {es : List Coupling} {ps : List Key} {root : Key}
    (nd : (endpoints ps).Nodup) (seen : root ∈ ps) (sym : symmetricBias es ps = true)
    (ok : acceptRoot es ps root = true) (a : Nat → Bool) : 0 ≤ defectEnergy es ps a := by
  let rest := ps.erase root
  let bs := branches es rest
  let db := bs.map (debit es root)
  have clean : (endpoints rest).Nodup := nd.sublist (List.erase_sublist.flatMap _)
  obtain ⟨known,afford⟩ := Bool.and_eq_true_iff.mp ok
  have limit : (db.map (fun v => v.getD 0)).sum ≤ penalty es root := of_decide_eq_true afford
  let s := (difference a root)^2
  have lower : (bs.map (fun qs => -((debit es root qs).getD 0)*s)).sum ≤
      (bs.map (fun qs => branchEnergy es root qs a)).sum := by
    apply sum_pointwise
    intro qs hq
    have some := List.all_eq_true.mp known (debit es root qs) (List.mem_map_of_mem hq)
    cases h : debit es root qs with
    | none => simp [h] at some
    | some m =>
      rw [Option.getD_some]
      exact debit_sound es root (branch_endpoints hq clean) h a
  have factor (cs : List (List Key)) : (cs.map (fun qs => -((debit es root qs).getD 0)*s)).sum =
      -((cs.map (fun qs => (debit es root qs).getD 0)).sum)*s := by
    induction cs with
    | nil => simp
    | cons q tail ih =>
      simp only [List.map_cons,List.sum_cons,ih]
      ring
  have rooted := defect_perm (List.perm_cons_erase seen) sym a
  change defectEnergy es ps a = defectEnergy es (root::rest) a at rooted
  rw [rooted,root_decomposition,branch_partition]
  rw [factor] at lower
  have mergeMap : db.map (fun v => v.getD 0) = bs.map (fun qs => (debit es root qs).getD 0) :=
    List.map_map
  rw [← mergeMap] at lower
  have paid := mul_nonneg (sub_nonneg.mpr limit) (sq_nonneg (difference a root))
  change 0 ≤ (penalty es root)*s + _
  change 0 ≤ (penalty es root - (db.map (fun v => v.getD 0)).sum)*s at paid
  rw [sub_mul] at paid
  linarith only [paid,lower]

def rootCheck (es : List Coupling) (ps : List Key) : Bool :=
  symmetricBias es ps && ps.any (acceptRoot es ps)

theorem root_check_sound (es : List Coupling) (ps : List Key) (nd : (endpoints ps).Nodup)
    (ok : rootCheck es ps = true) (a : Nat → Bool) : 0 ≤ defectEnergy es ps a := by
  obtain ⟨symmetric,found⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨p,hp,accept⟩ := List.any_eq_true.mp found
  exact accept_root_sound nd hp symmetric accept a

def combinedRootCheck (es : List Coupling) (ps : List Key) : Bool :=
  MatrixGuard.combinedCheck es ps || rootCheck es ps

def recognizeByRoot := recognizeWith combinedRootCheck

theorem recognize_by_root_exact {e q : Energy} (hit : recognizeByRoot e = some q) :
    Feasible q ↔ Feasible e := by
  apply recognize_with_exact _ hit
  intro es ps nd good a
  rcases Bool.or_eq_true_iff.mp good with earlier | root
  · rcases Bool.or_eq_true_iff.mp earlier with matrix | cut
    · exact MatrixGuard.check_sound es ps matrix a
    · exact support_check_sound es nd cut a
  · exact root_check_sound es ps nd root a

#print axioms branch_partition
#print axioms root_check_sound
#print axioms recognize_by_root_exact

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.RootDebit
