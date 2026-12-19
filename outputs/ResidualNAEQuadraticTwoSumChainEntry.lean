import ResidualNAEQuadraticTwoSumChainEnergy

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.ClassCounts.TwoSum.Chain

open TernaryProfile (Spin)
open DensePairs.SoftLock.PairBand (endpoints)
open RootDebit (symmetricBias)

set_option maxHeartbeats 1350000

def compiled (es : List Coupling) (l : Layout) (ps : List Key) : Profile :=
  table (indexing ps.length) (sites es l ps) 0

def reaches (es : List Coupling) (l : Layout) (ps : List Key) (t : Int) : Bool :=
  (compiled es l ps).any fun row => row.2.elim false (fun cost => decide (core l row.1.1+cost ≤ t))

theorem compiled_rows (es : List Coupling) (l : Layout) (ps : List Key) :
    (compiled es l ps).length ≤ 3*(2*ps.length+1)^2 := by
  have count := table_rows (indexing ps.length) (sites es l ps) 0
  rw [indexing_size] at count
  exact count.trans (max_le (Nat.succ_le_of_lt (by positivity)) le_rfl)

theorem reaches_iff {es : List Coupling} {l : Layout} {ps : List Key} (nd : ps.Nodup) (t : Int) :
    reaches es l ps t = true ↔ ∃ z,
      let a := evaluate es l z 0 ps
      core l a.1.1+a.2 ≤ t := by
  constructor
  · intro h
    obtain ⟨⟨u,c⟩,seen,bound⟩ := List.any_eq_true.mp h
    cases c with
    | none => cases bound
    | some v =>
      obtain ⟨z,eq⟩ := run_realized nd (table_attained (row_lookup seen))
      exact ⟨z,by simpa [eq] using (of_decide_eq_true bound : core l u.1+v ≤ t)⟩
  · rintro ⟨z,h⟩
    let a := evaluate es l z 0 ps
    have source := evaluate_runs es l z 0 ps
    obtain ⟨low,seen,price⟩ := table_dominates (n := ps.length) source (by simp)
    change core l a.1.1 + a.2 ≤ t at h
    have cheaper : low ≤ a.2 := price
    have total : core l a.1.1+low ≤ t := by omega
    exact List.any_eq_true.mpr ⟨(a.1,some low),lookup_some seen,decide_eq_true total⟩

private theorem sum_as_energy {es : List Coupling} {l : Layout} {ps : List Key}
    (fit : Fits es l ps) (z : Key → Spin) (a : Nat → Bool)
    (read : ∀ p ∈ ps, TernaryProfile.signed (z p) = difference a p) :
    core l (evaluate es l z 0 ps).1.1+(evaluate es l z 0 ps).2 = defectEnergy es ps a := by
  rw [path_energy fit]
  unfold defectEnergy pairSum
  have unary : (ps.map fun p => penalty es p*(TernaryProfile.signed (z p))^2) =
      ps.map (fun p => -2*lock es p*(difference a p)^2) :=
    List.map_congr_left (fun p hp => by rw [read p hp]; rfl)
  have bond : ((pairs ps).map fun pq => 2*bias es pq.1 pq.2*TernaryProfile.signed (z pq.1)*TernaryProfile.signed (z pq.2)) =
      (pairs ps).map (fun pq => 2*bias es pq.1 pq.2*difference a pq.1*difference a pq.2) :=
    List.map_congr_left (fun pq hp => by rw [read _ (pair_members hp).1,read _ (pair_members hp).2])
  rw [unary,bond]

theorem reaches_exact {es : List Coupling} {l : Layout} {ps : List Key}
    (nd : (endpoints ps).Nodup) (fit : Fits es l ps) (t : Int) :
    reaches es l ps t = true ↔ ∃ a, defectEnergy es ps a ≤ t := by
  rw [reaches_iff (roster_nodup nd)]
  constructor
  · rintro ⟨z,h⟩
    let jobs := ps.map fun p => (p,z p)
    have clean : (endpoints (jobs.map Prod.fst)).Nodup := by
      simpa [jobs,List.map_map,Function.comp_def] using nd
    let witness := ExceptionSet.Joint.override jobs (fun _ => false)
    have read (p : Key) (hp : p ∈ ps) : TernaryProfile.signed (z p) = difference witness p :=
      (ExceptionSet.Joint.override_read clean (List.mem_map_of_mem hp) _).symm
    exact ⟨witness,(sum_as_energy fit z witness read) ▸ h⟩
  · rintro ⟨a,h⟩
    let z := fun p => TernaryProfile.toSpin (difference a p)
    have read (p : Key) (_ : p ∈ ps) : TernaryProfile.signed (z p) = difference a p := by
      rcases difference_values a p with eq | eq | eq <;> norm_num [z,TernaryProfile.toSpin,TernaryProfile.signed,eq]
    exact ⟨z,by dsimp only; rwa [sum_as_energy fit z a read]⟩

def decidePath (es : List Coupling) (l : Layout) (ps : List Key) (t : Int) : Option Bool :=
  if pathFit es l ps then some (reaches es l ps t) else none

theorem decide_path_exact {es : List Coupling} {l : Layout} {ps : List Key} {t : Int} {out : Bool}
    (nd : (endpoints ps).Nodup) (h : decidePath es l ps t = some out) :
    out = true ↔ ∃ a, defectEnergy es ps a ≤ t := by
  unfold decidePath at h
  split at h
  next ok =>
    obtain rfl := Option.some.inj h
    exact reaches_exact nd ((path_fit_iff es l ps).mp ok) t
  next => cases h

def allDistinct (ps : List Key) : Bool := (pairs ps).all (fun p => p.1 != p.2)

private theorem distinct_iff (ps : List Key) : allDistinct ps = true ↔ ps.Nodup := by
  induction ps with
  | nil => simp [allDistinct,pairs,tails]
  | cons p ps ih =>
    have eq : allDistinct (p::ps) =
        (ps.all (fun q => p != q) && allDistinct ps) := by
      simp only [allDistinct,pairs_cons,List.all_append,List.all_map,Function.comp_def]
    rw [eq,Bool.and_eq_true_iff,ih,List.nodup_cons]
    simp only [List.all_eq_true,bne_iff_ne]
    exact and_congr_left (fun _ => ⟨fun h mem => h _ mem rfl,fun h q mem eq => h (eq ▸ mem)⟩)

def orderCheck (ps qs : List Key) : Bool :=
  allDistinct qs && (ps.all qs.contains && qs.all ps.contains)

theorem order_check_iff {ps qs : List Key} (nd : ps.Nodup) :
    orderCheck ps qs = true ↔ ps.Perm qs := by
  simp only [orderCheck,Bool.and_eq_true_iff,distinct_iff,List.all_eq_true,List.contains_iff_mem]
  constructor
  · rintro ⟨clean,lr,rl⟩
    exact (List.perm_ext_iff_of_nodup nd clean).mpr (fun p => ⟨lr p,rl p⟩)
  · intro h
    exact ⟨h.nodup_iff.mp nd,fun _ => h.mem_iff.mp,fun _ => h.mem_iff.mpr⟩

def decideOrdered (es : List Coupling) (l : Layout) (ps qs : List Key) (t : Int) : Option Bool :=
  if symmetricBias es ps && orderCheck ps qs then decidePath es l qs t else none

theorem decide_ordered_exact {es : List Coupling} {l : Layout} {ps qs : List Key} {t : Int} {out : Bool}
    (nd : (endpoints ps).Nodup) (h : decideOrdered es l ps qs t = some out) :
    out = true ↔ ∃ a, defectEnergy es ps a ≤ t := by
  unfold decideOrdered at h
  split at h
  next ok =>
    obtain ⟨sym,order⟩ := Bool.and_eq_true_iff.mp ok
    have perm := (order_check_iff (roster_nodup nd)).mp order
    have ep : (endpoints ps).Perm (endpoints qs) := perm.flatMap (fun _ _ => List.Perm.refl _)
    simpa only [← RootDebit.defect_perm perm sym] using decide_path_exact (ep.nodup_iff.mp nd) h
  next => cases h

theorem decide_ordered_complete {es : List Coupling} {l : Layout} {ps qs : List Key}
    (nd : ps.Nodup) (sym : symmetricBias es ps = true) (h : ps.Perm qs) (fit : Fits es l qs) (t : Int) :
    ∃ out, decideOrdered es l ps qs t = some out := by
  exact ⟨reaches es l qs t,by
    simp [decideOrdered,decidePath,sym,(order_check_iff nd).mpr h,(path_fit_iff es l qs).mpr fit]⟩

#print axioms compiled_rows
#print axioms reaches_exact
#print axioms decide_ordered_exact
#print axioms decide_ordered_complete

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.ClassCounts.TwoSum.Chain
