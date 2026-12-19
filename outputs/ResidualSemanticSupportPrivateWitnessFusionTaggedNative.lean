import ResidualSemanticSupportPrivateWitnessFusionTaggedBatch

namespace CanonicalResidual.SemanticSupport.PrivateWitness.Phases.Connector.Join.Sparse.Peak.Tagged

open Join (Board Factor Satisfiable encBoard encFactor encNames)
open Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 1950000
set_option maxRecDepth 18500
attribute [local irreducible] ComputableInPolyTime

abbrev Prepared := Job × Cell
abbrev Input := State × List Job

def jobKeys (ps : List Job) : List Nat := ps.flatMap fun p => [p.1.2,p.2.2]

theorem mem_job_keys {k : Nat} {ps : List Job} :
    k ∈ jobKeys ps ↔ ∃ p ∈ ps, k = p.1.2 ∨ k = p.2.2 := by
  simp [jobKeys,List.mem_flatMap]

theorem job_keys_exact (ps : List Job) :
    (jobKeys ps).Nodup ↔ ps.Pairwise Apart ∧ ∀ p ∈ ps, p.1.2 ≠ p.2.2 := by
  induction ps with
  | nil => simp [jobKeys]
  | cons p ps ih =>
    have split : jobKeys (p :: ps) = p.1.2 :: p.2.2 :: jobKeys ps := rfl
    rw [split,List.nodup_cons,List.nodup_cons,List.pairwise_cons,ih]
    constructor
    · rintro ⟨before,second,pairwise,within⟩
      refine ⟨⟨?_,pairwise⟩,?_⟩
      · intro q hq
        have atL : q.1.2 ∈ jobKeys ps := mem_job_keys.mpr ⟨q,hq,Or.inl rfl⟩
        have atR : q.2.2 ∈ jobKeys ps := mem_job_keys.mpr ⟨q,hq,Or.inr rfl⟩
        have noL : p.1.2 ∉ jobKeys ps := fun s => before (List.mem_cons_of_mem _ s)
        exact ⟨fun e => noL (e ▸ atL),fun e => second (e ▸ atL),
          fun e => noL (e ▸ atR),fun e => second (e ▸ atR)⟩
      · intro q hq
        rcases List.mem_cons.mp hq with rfl | other
        · exact fun eq => before (List.mem_cons.mpr (Or.inl eq))
        · exact within q other
    · rintro ⟨⟨cross,pairwise⟩,within⟩
      have absentL : p.1.2 ∉ jobKeys ps := by
        intro member
        obtain ⟨q,hq,left | right⟩ := mem_job_keys.mp member
        · exact (cross q hq).1 left.symm
        · exact (cross q hq).2.2.1 right.symm
      have absentR : p.2.2 ∉ jobKeys ps := by
        intro member
        obtain ⟨q,hq,left | right⟩ := mem_job_keys.mp member
        · exact (cross q hq).2.1 left.symm
        · exact (cross q hq).2.2.2 right.symm
      exact ⟨fun h => (List.mem_cons.mp h).elim (within p List.mem_cons_self) absentL,
        absentR,pairwise,fun q hq => within q (List.mem_cons_of_mem _ hq)⟩

def unique (ks : List Nat) : Bool := ks.dedup.length == ks.length

theorem unique_exact {ks : List Nat} : unique ks = true ↔ ks.Nodup := by
  simp only [unique,beq_iff_eq]
  exact List.nodup_iff_length_dedup_eq.symm

def endpoints (ts : State) (p : Job) : Bool :=
  ts.contains p.1 && ts.contains p.2

def accepts (ts : State) (ps : List Job) : Bool :=
  unique (ts.map Prod.snd) && (unique (jobKeys ps) && ps.all (endpoints ts))

theorem accepts_exact {ts : State} {ps : List Job} : accepts ts ps = true ↔ Ready ts ts ps := by
  simp only [accepts,Bool.and_eq_true,unique_exact,job_keys_exact,List.all_eq_true,endpoints,List.contains_iff_mem]
  constructor
  · rintro ⟨board,⟨apart,distinct⟩,live⟩
    exact ⟨board,apart,fun p hp => ⟨⟨(live p hp).1,(live p hp).2,distinct p hp⟩,rfl⟩⟩
  · intro ready
    exact ⟨ready.1,⟨ready.2.1,fun p hp => (ready.2.2 p hp).1.2.2⟩,
      fun p hp => ⟨(ready.2.2 p hp).1.1,(ready.2.2 p hp).1.2.1⟩⟩

def prepare (root : State) (ps : List Job) : List Prepared :=
  ps.map fun p => (p,summary root p)

def nonGrowing (w : Prepared) : Bool := decide (weight w.2 ≤ removed w.1)

def schedule (work : List Prepared) : List Prepared :=
  (work.filter nonGrowing) ++ (work.filter fun w => !nonGrowing w)

theorem schedule_eq (root : State) (ps : List Job) :
    schedule (prepare root ps) = prepare root (ordered root ps) := by
  have sign (p : Job) : nonGrowing (p,summary root p) = decide (delta root p ≤ 0) := by
    apply Bool.eq_iff_iff.mpr
    change decide (weight (summary root p) ≤ removed p) = true ↔
      decide ((weight (summary root p) : Int) - (removed p : Int) ≤ 0) = true
    simp only [decide_eq_true_eq]
    exact Int.ofNat_le.symm.trans sub_nonpos.symm
  simp only [schedule,prepare,ordered,List.filter_map,List.map_append,Function.comp_def,sign]

def install (ts : State) (w : Prepared) : State := w.2 :: rest ts w.1

def realize (ts : State) (work : List Prepared) : State := work.foldl install ts

theorem realize_eq {root ts : State} {ps : List Job} (h : Ready root ts ps) :
    realize ts (prepare root ps) = run ts ps := by
  induction ps generalizing ts with
  | nil => rfl
  | cons p ps ih =>
    have same := (h.2.2 p List.mem_cons_self).2
    have built : install ts (p,summary root p) = replace ts p := by
      simp only [install,replace,summary,same]
    change realize (install ts (p,summary root p)) (prepare root ps) = run (replace ts p) ps
    rw [built]
    exact ih (ready_tail h)

def attempt (root : State) (ps : List Job) : Option State :=
  if accepts root ps then some (realize root (schedule (prepare root ps))) else none

theorem attempt_eq {root out : State} {ps : List Job} (hit : attempt root ps = some out) :
    Ready root root ps ∧ out = run root (ordered root ps) := by
  by_cases ok : accepts root ps = true
  · have ready := accepts_exact.mp ok
    have outEq : realize root (schedule (prepare root ps)) = out := by simpa [attempt,ok] using hit
    rw [schedule_eq,realize_eq (ready_perm ready (ordered_perm root ps).symm)] at outEq
    exact ⟨ready,outEq.symm⟩
  · simp [attempt,ok] at hit

theorem attempt_complete {root : State} {ps : List Job} (ready : Ready root root ps) :
    attempt root ps = some (run root (ordered root ps)) := by
  rw [attempt,ite_eq_left (accepts_exact.mpr ready),schedule_eq,
    realize_eq (ready_perm ready (ordered_perm root ps).symm)]

theorem attempt_exact {root out : State} {ps : List Job} (hit : attempt root ps = some out) :
    Satisfiable (eraseKeys out) ↔ Satisfiable (eraseKeys root) := by
  obtain ⟨ready,rfl⟩ := attempt_eq hit
  exact run_exact (ready_perm ready (ordered_perm root ps).symm)

theorem attempt_peak {root out : State} {ps qs : List Job} {cap : Nat} (hit : attempt root ps = some out)
    (same : ps.Perm qs) (fits : ∀ b ∈ prefixes root qs, bits b ≤ cap) :
    ∀ b ∈ prefixes root (ordered root ps), bits b ≤ cap :=
  optimal_peak (attempt_eq hit).1 same fits

theorem no_reordering_fits {root out : State} {ps qs : List Job} {cap : Nat}
    (hit : attempt root ps = some out) (tooLarge : cap < bits out) (same : ps.Perm qs) :
    ∃ b ∈ prefixes root qs, cap < bits b := by
  obtain ⟨ready,rfl⟩ := attempt_eq hit
  have identical := bits_perm
    (run_perm (ready_perm ready (ordered_perm root ps).symm) ((ordered_perm root ps).trans same))
  exact ⟨run root qs,final_mem_prefixes _ _, identical ▸ tooLarge⟩

private abbrev F := encFactor
private abbrev B := encBoard
private abbrev U := encUnary
private abbrev T := encCell
private abbrev S := encState
private abbrev J := encJob
private abbrev L := encList J
private abbrev C := encPair S L
private abbrev E := encPair S J
private abbrev W := encPair J T
private abbrev WL := encList W

theorem initial_poly : ComputableInPolyTime initial B S := zipIdx F
theorem erase_keys_poly : ComputableInPolyTime eraseKeys S B := map (fst F U)

private theorem cut_poly : ComputableInPolyTime (fun p : State × Nat => cut p.1 p.2)
    (encPair S U) S := by
  let context := fst (encPair S U) T
  let row := snd (encPair S U) T
  exact filterWithInput (fst S U) (bne row.snd' context.snd')

theorem rest_poly :
    ComputableInPolyTime (fun p : State × Job => rest p.1 p.2) E S := by
  let jobs := snd S J
  let left := cut_poly.comp ((fst S J).prod jobs.fst'.snd')
  exact cut_poly.comp (left.prod jobs.snd'.snd')

theorem frontier_poly :
    ComputableInPolyTime (fun p : State × Job => frontier p.1 p.2) E encNames := by
  let job := snd S J
  let scopes := listAppend' job.fst'.fst'.fst' job.snd'.fst'.fst'
  let merge := (AutarkyProfile.dedup_poly encNat).comp scopes
  exact Join.common_poly.comp (merge.prod (erase_keys_poly.comp rest_poly))

theorem summary_poly :
    ComputableInPolyTime (fun p : State × Job => summary p.1 p.2) E T := by
  let jobs := snd S J
  let contents := jobs.fst'.fst'.prod jobs.snd'.fst'
  exact (Sparse.fuse_poly.comp (frontier_poly.prod contents)).prod jobs.fst'.snd'

private theorem unique_poly : ComputableInPolyTime unique (encList U) encBool := by
  let size := length_list U
  exact beq (size.comp (AutarkyProfile.dedup_poly U)) size

theorem job_keys_poly : ComputableInPolyTime jobKeys L (encList U) := by
  let job := snd L J
  let item := cons' job.fst'.snd' (cons' job.snd'.snd' (const []))
  exact flatMapWithInput (f := fun (_ : List Job) p => [p.1.2,p.2.2]) id' item

private theorem endpoints_poly :
    ComputableInPolyTime (fun p : State × Job => endpoints p.1 p.2) E encBool :=
  bool_and' (contains (fst S J) (snd S J).fst') (contains (fst S J) (snd S J).snd')

theorem accepts_poly :
    ComputableInPolyTime (fun p : Input => accepts p.1 p.2) C encBool := by
  let state := fst S L
  let ps := snd S L
  let test := endpoints_poly.comp ((fst C J).fst'.prod (snd C J))
  let live := allWithInput (test := fun (p : Input) q => endpoints p.1 q) ps test
  let board := unique_poly.comp ((map (snd F U)).comp state)
  let plan := unique_poly.comp (job_keys_poly.comp ps)
  exact bool_and' board (bool_and' plan live)

theorem prepare_poly :
    ComputableInPolyTime (fun p : Input => prepare p.1 p.2) C WL := by
  let job := snd C J
  let value := summary_poly.comp ((fst C J).fst'.prod job)
  exact mapWithInput (f := fun (p : Input) q => (q,summary p.1 q)) (snd S L) (job.prod value)

private theorem weight_poly : ComputableInPolyTime weight T U :=
  unary_add' (unary_mul' (const 2) (encoding_length T)) (const 1)

private theorem nongrowing_poly : ComputableInPolyTime nonGrowing W encBool := by
  let job := fst J T
  let added := weight_poly.comp (snd J T)
  let removed := unary_add' (weight_poly.comp job.fst') (weight_poly.comp job.snd')
  exact unary_le' added removed

theorem schedule_poly : ComputableInPolyTime schedule WL WL :=
  listAppend' (filter nongrowing_poly) (filter (bool_not.comp nongrowing_poly))

private theorem install_poly :
    ComputableInPolyTime (fun p : State × Prepared => install p.1 p.2) (encPair S W) S := by
  let w := snd S W
  exact cons' w.snd' (rest_poly.comp ((fst S W).prod w.fst'))

theorem realize_poly :
    ComputableInPolyTime (fun p : State × List Prepared => realize p.1 p.2)
      (encPair S WL) S := by
  let state := encPair encBool S
  let step := install_poly.comp ((fst state W).snd'.prod (snd state W))
  apply foldlWith_of_bounded_growth (step := fun (_ : Bool) => install)
    (const false) (snd S WL) (fst S WL) step
    (PolyBounded.const 2 |>.mul PolyBounded.self |>.add (PolyBounded.const 1))
  intro source ts w seen
  have smaller := (length_le_encPair_right J T w).trans
    ((length_le_encList_of_mem W seen).trans (length_le_encPair_right S WL source))
  change bits (install ts w) ≤ bits ts + (2 * (encPair S WL source).length + 1)
  rw [install,bits_cons,weight]
  exact Nat.add_le_add (rest_bits_le ts w.1) (Nat.add_le_add_right (Nat.mul_le_mul_left 2 smaller) 1)

attribute [local irreducible] accepts prepare schedule realize in
theorem attempt_poly :
    ComputableInPolyTime (fun p : Input => attempt p.1 p.2) C (encOption S) := by
  let source := fst S L
  let sorted := schedule_poly.comp prepare_poly
  let result := (optionSome S).comp (realize_poly.comp (source.prod sorted))
  exact accepts_poly.ite result (const none)

end CanonicalResidual.SemanticSupport.PrivateWitness.Phases.Connector.Join.Sparse.Peak.Tagged
