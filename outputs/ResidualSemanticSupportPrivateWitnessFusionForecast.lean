import ResidualSemanticSupportPrivateWitnessFusionTaggedEntry

namespace CanonicalResidual.SemanticSupport.PrivateWitness.Phases.Connector.Join.Sparse.Peak.Tagged.Forecast

open Join (Factor encFactor encNames)
open TwoTerminal (Names)
open Turing.MultiTapeTM

set_option maxHeartbeats 1900000
set_option maxRecDepth 18500

abbrev Group := Names × List Names

def leftPart (visible scope : Names) : Names := Sparse.restrict visible scope
def rightPart (visible scope : Names) : Names := visible.filter fun v => !scope.contains v

private theorem restrict_idem (scope word : Names) :
    Sparse.restrict scope (Sparse.restrict scope word) = Sparse.restrict scope word := by
  apply Sparse.restrict_eq_iff.mpr
  intro v hv
  rw [Sparse.restrict_reads,List.contains_iff_mem.mpr hv,Bool.true_and]

private theorem filter_stitch_left (visible scope x y : Names) :
    (Sparse.stitch visible scope x y).filter scope.contains = Sparse.restrict (leftPart visible scope) x := by
  simp only [Sparse.stitch,leftPart,Sparse.restrict,List.filter_filter]
  apply List.filter_congr
  intro v _
  cases scope.contains v <;> simp

private theorem filter_stitch_right (visible scope x y : Names) :
    (Sparse.stitch visible scope x y).filter (fun v => !scope.contains v) =
      Sparse.restrict (rightPart visible scope) y := by
  simp only [Sparse.stitch,rightPart,Sparse.restrict,List.filter_filter]
  apply List.filter_congr
  intro v _
  cases scope.contains v <;> simp

private theorem stitch_restrict_right (visible scope x y : Names) :
    Sparse.stitch visible scope x (Sparse.restrict (rightPart visible scope) y) =
      Sparse.stitch visible scope x y := by
  apply List.filter_congr
  intro v hv
  by_cases own : scope.contains v = true
  · simp only [own,ite_true]
  · have off : v ∉ scope := fun h => own (List.contains_iff_mem.mpr h)
    have kept : (rightPart visible scope).contains v = true := by
      simp [rightPart,hv,off]
    rw [Sparse.restrict_reads,kept,Bool.true_and]

private theorem stitch_perm {visible scope x y : Names}
    (left : Sparse.restrict (leftPart visible scope) x = x)
    (right : Sparse.restrict (rightPart visible scope) y = y) :
    (Sparse.stitch visible scope x y).Perm (x ++ y) := by
  have parts := List.filter_append_perm scope.contains (Sparse.stitch visible scope x y)
  rw [filter_stitch_left,filter_stitch_right,left,right] at parts
  exact parts.symm

def leftSignatures (visible : Names) (p : Sparse.Pair) : List Sparse.Signature :=
  Sparse.fragments (Sparse.shared p.1 p.2) visible p.1

def rightSignatures (visible : Names) (p : Sparse.Pair) : List Sparse.Signature :=
  let remainder := rightPart visible p.1.1
  (Sparse.fragments (Sparse.shared p.1 p.2) visible p.2).map
    (fun q => (q.1,Sparse.restrict remainder q.2))

private theorem left_canonical {visible : Names} {p : Sparse.Pair} {k x : Names}
    (hx : (k,x) ∈ leftSignatures visible p) : Sparse.restrict (leftPart visible p.1.1) x = x := by
  obtain ⟨w,_,same⟩ := Sparse.fragment_exact.mp hx
  have projected : Sparse.restrict (leftPart visible p.1.1) w = x := congrArg Prod.snd same
  rw [← projected]
  exact restrict_idem _ _

private theorem right_canonical {visible : Names} {p : Sparse.Pair} {k y : Names}
    (hy : (k,y) ∈ rightSignatures visible p) : Sparse.restrict (rightPart visible p.1.1) y = y := by
  obtain ⟨g,_,same⟩ := List.mem_map.mp hy
  have projected : Sparse.restrict (rightPart visible p.1.1) g.2 = y := congrArg Prod.snd same
  rw [← projected]
  exact restrict_idem _ _

def words (fs : List Sparse.Signature) : List Names := (fs.map Prod.snd).dedup

def bucket (fs : List Sparse.Signature) (x : Names) : List Names :=
  (fs.filter (fun g => g.2 == x)).map Prod.fst

theorem mem_bucket {fs : List Sparse.Signature} {k x : Names} :
    k ∈ bucket fs x ↔ (k,x) ∈ fs := by
  simp only [bucket,List.mem_map,List.mem_filter,beq_iff_eq]
  constructor
  · rintro ⟨⟨a,b⟩,⟨live,hb⟩,ha⟩
    change b = x at hb
    change a = k at ha
    subst a
    subst b
    exact live
  · intro live
    exact ⟨(k,x),⟨live,rfl⟩,rfl⟩

def groups (fs : List Sparse.Signature) : List Group :=
  (words fs).map fun x => (x,bucket fs x)

private theorem group_shape {fs : List Sparse.Signature} {a : Group} (live : a ∈ groups fs) :
    a.2 = bucket fs a.1 := by
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp live
  rfl

def linked (l r : Group) : Bool := l.2.any r.2.contains

private def wordPairs (lg rg : List Group) : List (Names × Names) :=
  lg.flatMap fun l => (rg.filter (linked l)).map fun r => (l.1,r.1)

private theorem mem_word_pairs {fs gs : List Sparse.Signature} {x y : Names} :
    (x,y) ∈ wordPairs (groups fs) (groups gs) ↔ ∃ k, (k,x) ∈ fs ∧ (k,y) ∈ gs := by
  constructor
  · intro h
    obtain ⟨a,ha,more⟩ := List.mem_flatMap.mp h
    obtain ⟨b,found,eq⟩ := List.mem_map.mp more
    obtain ⟨hb,linked⟩ := List.mem_filter.mp found
    obtain ⟨k,ka,kb⟩ := List.any_eq_true.mp linked
    have left : a.1 = x := congrArg Prod.fst eq
    have right : b.1 = y := congrArg Prod.snd eq
    rw [group_shape ha,left] at ka
    rw [List.contains_iff_mem,group_shape hb,right] at kb
    exact ⟨k,mem_bucket.mp ka,mem_bucket.mp kb⟩
  · rintro ⟨k,hx,hy⟩
    have lx : x ∈ words fs := List.mem_dedup.mpr (List.mem_map.mpr ⟨(k,x),hx,rfl⟩)
    have ly : y ∈ words gs := List.mem_dedup.mpr (List.mem_map.mpr ⟨(k,y),hy,rfl⟩)
    refine List.mem_flatMap.mpr ⟨(x,bucket fs x),List.mem_map.mpr ⟨x,lx,rfl⟩,?_⟩
    refine List.mem_map.mpr ⟨(y,bucket gs y),List.mem_filter.mpr
      ⟨List.mem_map.mpr ⟨y,ly,rfl⟩,?_⟩,rfl⟩
    exact List.any_eq_true.mpr ⟨k,mem_bucket.mpr hx,List.contains_iff_mem.mpr (mem_bucket.mpr hy)⟩

private theorem groups_keys (fs : List Sparse.Signature) : ((groups fs).map Prod.fst).Nodup := by
  rw [groups,List.map_map]
  change ((words fs).map id).Nodup
  rw [List.map_id]
  exact List.nodup_dedup _

private theorem grouped_nodup (fs gs : List Sparse.Signature) :
    (wordPairs (groups fs) (groups gs)).Nodup := by
  apply List.nodup_flatMap.mpr
  refine ⟨?_,?_⟩
  · intro l _
    have support : ((groups gs).filter (linked l)).Sublist (groups gs) := List.filter_sublist
    have distinct := (groups_keys gs).sublist (support.map Prod.fst)
    simpa only [List.map_map,Function.comp_def] using
      distinct.map (fun _ _ h => congrArg Prod.snd h :
        Function.Injective (fun y : Names => (l.1,y)))
  · have diff := (List.pairwise_map.mp (groups_keys fs))
    apply diff.imp
    intro a b apart xy inA inB
    obtain ⟨r,_,hr⟩ := List.mem_map.mp inA
    obtain ⟨s,_,hs⟩ := List.mem_map.mp inB
    exact apart ((congrArg Prod.fst hr).trans (congrArg Prod.fst hs).symm)

private def outputWords (visible : Names) (p : Sparse.Pair) : List Names :=
  (wordPairs (groups (leftSignatures visible p)) (groups (rightSignatures visible p))).map
    (fun xy => Sparse.stitch visible p.1.1 xy.1 xy.2)

private theorem output_nodup (visible : Names) (p : Sparse.Pair) : (outputWords visible p).Nodup := by
  unfold outputWords
  apply List.Nodup.map_on _ (grouped_nodup _ _)
  rintro ⟨x,y⟩ h ⟨u,v⟩ g same
  obtain ⟨k,hx,hy⟩ := mem_word_pairs.mp h
  obtain ⟨j,hu,hv⟩ := mem_word_pairs.mp g
  have l := congrArg (List.filter p.1.1.contains) same
  have r := congrArg (List.filter (fun n => !p.1.1.contains n)) same
  rw [filter_stitch_left,filter_stitch_left,left_canonical hx,left_canonical hu] at l
  rw [filter_stitch_right,filter_stitch_right,right_canonical hy,right_canonical hv] at r
  exact Prod.ext l r

private theorem output_mem {visible w : Names} {p : Sparse.Pair} :
    w ∈ outputWords visible p ↔ w ∈ (Sparse.fuse visible p).2 := by
  rcases p with ⟨l,r⟩
  change w ∈ outputWords visible (l,r) ↔
    w ∈ Sparse.combine visible l.1 (Sparse.fragments (Sparse.shared l r) visible l)
      (Sparse.fragments (Sparse.shared l r) visible r)
  rw [Sparse.mem_combine]
  constructor
  · intro h
    obtain ⟨⟨x,y⟩,available,hw⟩ := List.mem_map.mp h
    obtain ⟨k,hx,hy⟩ := mem_word_pairs.mp available
    obtain ⟨original,live,converted⟩ := List.mem_map.mp hy
    have key := congrArg Prod.fst converted
    refine ⟨(k,x),hx,original,live,key,?_⟩
    have row : Sparse.restrict (rightPart visible l.1) original.2 = y := congrArg Prod.snd converted
    change Sparse.stitch visible l.1 x y = w at hw
    rw [← row,stitch_restrict_right] at hw
    exact hw
  · rintro ⟨⟨key,x⟩,hx,⟨k,y⟩,hy,agree,hw⟩
    change k = key at agree
    subst k
    have projected : (key,Sparse.restrict (rightPart visible l.1) y) ∈ rightSignatures visible (l,r) :=
      List.mem_map.mpr ⟨(key,y),hy,rfl⟩
    refine List.mem_map.mpr ⟨_,mem_word_pairs.mpr ⟨key,hx,projected⟩,?_⟩
    exact (stitch_restrict_right visible l.1 x y).trans hw

private theorem output_perm (visible : Names) (p : Sparse.Pair) :
    (outputWords visible p).Perm (Sparse.fuse visible p).2 :=
  (List.perm_ext_iff_of_nodup (output_nodup visible p) (List.nodup_dedup _)).mpr (fun _ => output_mem)

def pairMass (l r : Names) : Nat := 2 * ((encNames l).length + (encNames r).length) + 1

def crossMass (lg rg : List Group) : Nat :=
  (lg.map fun l => (rg.map fun r => if linked l r then pairMass l.1 r.1 else 0).sum).sum

private theorem sum_filter_zero {α : Type} (test : α → Bool) (weight : α → Nat) (xs : List α) :
    ((xs.filter test).map weight).sum = (xs.map fun x => if test x then weight x else 0).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases h : test x <;> simp [h,ih]

private theorem cross_pair_mass (lg rg : List Group) :
    crossMass lg rg = ((wordPairs lg rg).map fun xy => pairMass xy.1 xy.2).sum := by
  induction lg with
  | nil => rfl
  | cons l ls ih =>
    simp only [crossMass,List.map_cons,List.sum_cons,wordPairs,List.flatMap_cons,List.map_append,
      List.sum_append,List.map_map,Function.comp_def] at ih ⊢
    rw [← sum_filter_zero]
    simpa only [wordPairs] using congrArg (fun n => ((rg.filter (linked l)).map (fun r => pairMass l.1 r.1)).sum + n) ih

private theorem length_rows (ws : List Names) :
    (encList encNames ws).length = (ws.map fun w => 2 * (encNames w).length + 1).sum := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    simp only [encList_cons,List.length_append,length_frame,List.map_cons,List.sum_cons,ih]

def tableMass (visible : Names) (p : Sparse.Pair) : Nat :=
  crossMass (groups (leftSignatures visible p)) (groups (rightSignatures visible p))

theorem table_mass_exact (visible : Names) (p : Sparse.Pair) :
    tableMass visible p = (encList encNames (Sparse.fuse visible p).2).length := by
  have perm := (output_perm visible p).map (fun w => 2 * (encNames w).length + 1)
  rw [length_rows,← perm.sum_eq]
  unfold outputWords at *
  rw [List.map_map]
  unfold tableMass
  rw [cross_pair_mass]
  congr 1
  apply List.map_congr_left
  intro xy h
  obtain ⟨k,hx,hy⟩ := mem_word_pairs.mp (by simpa using h)
  have bits := (stitch_perm (left_canonical hx) (right_canonical hy)).map
    (fun v => 2 * (encNat v).length + 1)
  have sum := bits.sum_eq
  have enc (w : Names) : (encNames w).length = (w.map fun v => 2 * (encNat v).length + 1).sum := by
    induction w with
    | nil => rfl
    | cons a ws ih =>
      change (encList encNat (a :: ws)).length = _
      simp only [encList_cons,List.length_append,length_frame,List.map_cons,List.sum_cons]
      exact congrArg (fun n => 2 * (encNat a).length + 1 + n) ih
  change pairMass xy.1 xy.2 =
    2 * (encNames (Sparse.stitch visible p.1.1 xy.1 xy.2)).length + 1
  simp only [pairMass,enc]
  simp only [List.map_append,List.sum_append] at sum
  omega

def mergedWeight (ts : State) (p : Job) : Nat :=
  let visible := frontier ts p
  let table := tableMass visible (p.1.1,p.2.1)
  let factor := 2 * (encNames visible).length + 1 + table
  let cell := 2 * factor + 1 + (encUnary p.1.2).length
  2 * cell + 1

theorem merged_weight_exact (ts : State) (p : Job) :
    mergedWeight ts p = weight (summary ts p) := by
  dsimp only [mergedWeight,weight]
  rw [table_mass_exact]
  change _ = 2 * (encPair encFactor encUnary (summary ts p)).length + 1
  rw [length_encPair]
  change _ = 2 * (2 * (encPair encNames (encList encNames) (Sparse.fuse (frontier ts p) (p.1.1,p.2.1))).length +
      1 + (encUnary p.1.2).length) + 1
  rw [length_encPair]
  rfl

def scoredBits (ts : State) (p : Job) : Nat :=
  bits (rest ts p) + mergedWeight ts p

theorem scored_bits_exact (ts : State) (p : Job) :
    scoredBits ts p = bits (replace ts p) := by
  rw [replace,bits_cons,scoredBits,merged_weight_exact]

def batchScore (ts : State) (ps : List Job) : Nat :=
  bits (ts.filter (untouched ps)) + (ps.map (mergedWeight ts)).sum

private theorem append_bits (a b : State) : bits (a ++ b) = bits b + (a.map weight).sum := by
  induction a with
  | nil => simp
  | cons x xs ih =>
    simp only [List.cons_append,bits_cons,ih,List.map_cons,List.sum_cons]
    omega

theorem batch_score_exact {ts : State} {ps : List Job} (ready : Ready ts ts ps) :
    batchScore ts ps = bits (run ts ps) := by
  rw [run_decompose ready,append_bits,batchScore]
  have sum := ((List.reverse_perm (ps.map (summary ts))).map weight).sum_eq
  rw [sum,List.map_map]
  rw [show mergedWeight ts = weight ∘ summary ts from funext (merged_weight_exact ts)]

end CanonicalResidual.SemanticSupport.PrivateWitness.Phases.Connector.Join.Sparse.Peak.Tagged.Forecast
