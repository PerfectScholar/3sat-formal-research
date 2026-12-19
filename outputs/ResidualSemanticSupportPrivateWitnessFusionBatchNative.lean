import ResidualSemanticSupportPrivateWitnessFusionBatch

namespace CanonicalResidual.SemanticSupport.PrivateWitness.Phases.Connector.Join.Sparse.Peak.Batch

open Join (Board Factor Satisfiable encBoard encFactor encNames)
open Sparse (Pair)
open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 1900000
set_option maxRecDepth 18500
attribute [local irreducible] ComputableInPolyTime

abbrev Work := Pair × Factor
abbrev Input := Board × List Pair

def liveCheck (root : Board) (p : Pair) : Bool :=
  root.contains p.1 && (root.contains p.2 && Peak.eligible p)

def apartCheck (p q : Pair) : Bool :=
  (q.1 != p.1) && ((q.1 != p.2) && ((q.2 != p.1) && (q.2 != p.2)))

def safeCheck (root : Board) (p q : Pair) : Bool :=
  let scope := Sparse.boundary root p
  (scope != q.1.1) && (scope != q.2.1)

def crossCheck (root : Board) (p q : Pair) : Bool :=
  apartCheck p q && (safeCheck root p q && safeCheck root q p)

def checkAt (root : Board) (p q : Pair × Nat) : Bool :=
  if p.2 < q.2 then crossCheck root p.1 q.1 else true

def accepts (root : Board) (ps : List Pair) : Bool :=
  ps.all (liveCheck root) && ps.zipIdx.all (fun p => ps.zipIdx.all (checkAt root p))

theorem cross_check_exact {root : Board} {p q : Pair} :
    crossCheck root p q = true ↔ compatible root p q := by
  simp [crossCheck, apartCheck, safeCheck, compatible, Apart, ScopeOK]

theorem accepts_exact {root : Board} {ps : List Pair} :
    accepts root ps = true ↔
      ps.Pairwise (compatible root) ∧ ∀ p ∈ ps, Resident root root p := by
  simp only [accepts, Bool.and_eq_true, List.all_eq_true, liveCheck, List.contains_iff_mem]
  constructor
  · rintro ⟨live, scan⟩
    refine ⟨List.pairwise_iff_getElem.mpr ?_, fun p hp => ?_⟩
    · intro i j hi hj hij
      have inI : (ps[i],i) ∈ ps.zipIdx := List.mem_zipIdx_iff_getElem?.mpr (by simp [hi])
      have inJ : (ps[j],j) ∈ ps.zipIdx := List.mem_zipIdx_iff_getElem?.mpr (by simp [hj])
      exact cross_check_exact.mp (by simpa [checkAt, hij] using scan _ inI _ inJ)
    · obtain ⟨a,b,c⟩ := live p hp
      exact ⟨a,b,c,rfl,rfl,rfl⟩
  · rintro ⟨good, resident⟩
    refine ⟨fun p hp => ⟨(resident p hp).1,(resident p hp).2.1,(resident p hp).2.2.1⟩, ?_⟩
    rintro ⟨p,i⟩ iLive ⟨q,j⟩ jLive
    obtain ⟨hi, rp⟩ := List.mem_zipIdx' iLive
    obtain ⟨hj, rq⟩ := List.mem_zipIdx' jLive
    by_cases early : i < j
    · have scanned := List.pairwise_iff_getElem.mp good i j hi hj early
      simpa [checkAt, early, rp, rq] using cross_check_exact.mpr scanned
    · simp [checkAt, early]

def prepare (root : Board) (ps : List Pair) : List Work :=
  ps.map fun p => (p, summary root p)

def nonGrowing (root : Board) (w : Work) : Bool :=
  decide (weight w.2 ≤ removedCost root w.1)

def schedule (root : Board) (work : List Work) : List Work :=
  (work.filter (nonGrowing root)) ++ (work.filter (fun w => !nonGrowing root w))

theorem schedule_eq (root : Board) (ps : List Pair) :
    schedule root (prepare root ps) = prepare root (ordered root ps) := by
  have sign (p : Pair) :
      nonGrowing root (p, summary root p) = decide (delta root p ≤ 0) := by
    apply Bool.eq_iff_iff.mpr
    change decide (weight (summary root p) ≤ removedCost root p) = true ↔
      decide ((weight (summary root p) : Int) - (removedCost root p : Int) ≤ 0) = true
    simp only [decide_eq_true_eq]
    exact Int.ofNat_le.symm.trans sub_nonpos.symm
  have complement (p : Pair) :
      (!decide (delta root p ≤ 0)) = decide (0 < delta root p) := by
    apply Bool.eq_iff_iff.mpr
    simp
  simp only [schedule, prepare, ordered, List.filter_map, List.map_append,
    Function.comp_def, sign, complement]

def install (ts : Board) (w : Work) : Board := w.2 :: Sparse.rest ts w.1

def realize (ts : Board) (work : List Work) : Board := work.foldl install ts

theorem realize_eq {root ts : Board} {ps : List Pair} (good : ps.Pairwise (compatible root))
    (live : ∀ p ∈ ps, Resident root ts p) :
    realize ts (prepare root ps) = run ts ps := by
  induction ps generalizing ts with
  | nil => rfl
  | cons p ps ih =>
    have first := live p List.mem_cons_self
    have front := first.2.2.2.1
    have built : install ts (p, summary root p) = Sparse.replace ts p := by
      simp only [install, summary, Sparse.replace, front]
    change realize (install ts (p, summary root p)) (prepare root ps) = run (Sparse.replace ts p) ps
    rw [built]
    apply ih good.tail
    intro q listed
    exact resident_after ((List.pairwise_cons.mp good).1 q listed) first
      (live q (List.mem_cons_of_mem _ listed))

def attempt (root : Board) (ps : List Pair) : Option Board :=
  if accepts root ps then some (realize root (schedule root (prepare root ps))) else none

theorem attempt_eq {root out : Board} {ps : List Pair} (hit : attempt root ps = some out) :
    accepts root ps = true ∧ out = run root (ordered root ps) := by
  by_cases ok : accepts root ps = true
  · obtain ⟨good, live⟩ := accepts_exact.mp ok
    have hp := ordered_perm root ps
    have ready : ∀ p ∈ ordered root ps, Resident root root p := fun p h => live p (hp.mem_iff.mp h)
    have inter := (hp.pairwise_iff (fun h => compatible_symm h)).mpr good
    have outEq : realize root (schedule root (prepare root ps)) = out := by simpa [attempt, ok] using hit
    exact ⟨ok, outEq.symm.trans ((congrArg (realize root) (schedule_eq root ps)).trans (realize_eq inter ready))⟩
  · simp [attempt, ok] at hit

theorem attempt_exact {root out : Board} {ps : List Pair} (hit : attempt root ps = some out) :
    Satisfiable out ↔ Satisfiable root := by
  obtain ⟨ok, rfl⟩ := attempt_eq hit
  obtain ⟨good, live⟩ := accepts_exact.mp ok
  have hp := ordered_perm root ps
  exact run_exact ((hp.pairwise_iff (fun h => compatible_symm h)).mpr good)
    (fun p h => live p (hp.mem_iff.mp h))

theorem attempt_optimal_peak {root out : Board} {ps qs : List Pair} (hit : attempt root ps = some out)
    (same : ps.Perm qs) {cap : Nat} (fits : ∀ b ∈ prefixes root qs, Peak.bits b ≤ cap) :
    ∀ b ∈ prefixes root (ordered root ps), Peak.bits b ≤ cap := by
  obtain ⟨good, live⟩ := accepts_exact.mp (attempt_eq hit).1
  exact optimal_peak good live same fits

private abbrev B := encBoard
private abbrev F := encFactor
private abbrev P := encPair F F
private abbrev L := encList P
private abbrev W := encPair P F
private abbrev WL := encList W
private abbrev C := encPair B L
private abbrev S := encPair B P
private abbrev U := encUnary
private abbrev Z := encPair P U

private theorem live_poly :
    ComputableInPolyTime (fun p : Board × Pair => liveCheck p.1 p.2) S encBool := by
  let root := fst B P
  let pair := snd B P
  exact bool_and' (contains root pair.fst') (bool_and' (contains root pair.snd') (Peak.eligible_poly.comp pair))

private theorem apart_poly :
    ComputableInPolyTime (fun p : Pair × Pair => apartCheck p.1 p.2) (encPair P P) encBool := by
  let left := fst P P
  let right := snd P P
  exact bool_and' (bne right.fst' left.fst') (bool_and' (bne right.fst' left.snd')
    (bool_and' (bne right.snd' left.fst') (bne right.snd' left.snd')))

private theorem safe_poly :
    ComputableInPolyTime (fun p : (Board × Pair) × Pair => safeCheck p.1.1 p.1.2 p.2)
      (encPair S P) encBool := by
  let boundary := Sparse.boundary_poly.comp (fst S P)
  let target := snd S P
  exact bool_and' (bne boundary target.fst'.fst') (bne boundary target.snd'.fst')

private theorem cross_poly :
    ComputableInPolyTime (fun p : (Board × Pair) × Pair => crossCheck p.1.1 p.1.2 p.2)
      (encPair S P) encBool := by
  let earlier := fst S P
  let later := snd S P
  let flipped := (earlier.fst'.prod later).prod earlier.snd'
  exact bool_and' (apart_poly.comp (earlier.snd'.prod later))
    (bool_and' safe_poly (safe_poly.comp flipped))

private theorem check_at_poly :
    ComputableInPolyTime (fun p : (Board × (Pair × Nat)) × (Pair × Nat) =>
      checkAt p.1.1 p.1.2 p.2) (encPair (encPair B Z) Z) encBool := by
  let input := fst (encPair B Z) Z
  let q := snd (encPair B Z) Z
  let early := unary_lt' input.snd'.snd' q.snd'
  let data := (input.fst'.prod input.snd'.fst').prod q.fst'
  exact (early.ite (cross_poly.comp data) (const true)).of_enc_eq (fun p => by
    by_cases h : p.1.2.2 < p.2.2 <;> simp [checkAt, h, Function.comp_apply])

theorem accepts_poly : ComputableInPolyTime (fun p : Input => accepts p.1 p.2) C encBool := by
  let source := fst B L
  let pairs := snd B L
  let indexed := (zipIdx P).comp pairs
  let x := fst C P
  let live := allWithInput (test := fun (p : Input) q => liveCheck p.1 q)
    pairs (live_poly.comp (x.fst'.prod (snd C P)))
  let context := fst (encPair C Z) Z
  let scan := check_at_poly.comp
    ((context.fst'.fst'.prod context.snd').prod (snd (encPair C Z) Z))
  let inner := allWithInput (test := fun (p : Input × (Pair × Nat)) q =>
    checkAt p.1.1 p.2 q) (indexed.comp (fst C Z)) scan
  exact bool_and' live (allWithInput indexed inner)

theorem prepare_poly : ComputableInPolyTime (fun p : Input => prepare p.1 p.2) C WL := by
  let input := fst C P
  let pair := snd C P
  let frontier := Sparse.boundary_poly.comp (input.fst'.prod pair)
  let make := Sparse.fuse_poly.comp (frontier.prod pair)
  exact mapWithInput (f := fun (s : Input) p => (p, summary s.1 p)) (snd B L) (pair.prod make)

private theorem weight_poly : ComputableInPolyTime weight F U :=
  unary_add' (unary_mul' (const 2) (encoding_length F)) (const 1)

private theorem removed_cost_poly :
    ComputableInPolyTime (fun p : Board × Pair => removedCost p.1 p.2) S U := by
  let ts := fst B P
  let pair := snd B P
  let l := unary_mul' (countWithInput ts pair.fst') (weight_poly.comp pair.fst')
  let r := unary_mul' (countWithInput ts pair.snd') (weight_poly.comp pair.snd')
  exact unary_add' l r

private theorem non_growing_poly :
    ComputableInPolyTime (fun p : Board × Work => nonGrowing p.1 p.2) (encPair B W) encBool := by
  let w := snd B W
  let room := removed_cost_poly.comp ((fst B W).prod w.fst')
  exact unary_le' (weight_poly.comp w.snd') room

theorem schedule_poly :
    ComputableInPolyTime (fun p : Board × List Work => schedule p.1 p.2)
      (encPair B WL) WL := by
  let args := fst (encPair B WL) W
  let keep := non_growing_poly.comp (args.fst'.prod (snd (encPair B WL) W))
  exact listAppend' (filterWithInput (snd B WL) keep)
    (filterWithInput (snd B WL) (bool_not.comp keep))

private theorem install_poly :
    ComputableInPolyTime (fun p : Board × Work => install p.1 p.2) (encPair B W) B := by
  let w := snd B W
  exact cons' w.snd' (Sparse.rest_poly.comp ((fst B W).prod w.fst'))

theorem realize_poly :
    ComputableInPolyTime (fun p : Board × List Work => realize p.1 p.2)
      (encPair B WL) B := by
  let state := encPair encBool B
  let step := install_poly.comp ((fst state W).snd'.prod (snd state W))
  apply foldlWith_of_bounded_growth (step := fun (_ : Bool) => install)
    (const false) (snd B WL) (fst B WL) step
    (PolyBounded.const 2 |>.mul PolyBounded.self |>.add (PolyBounded.const 1))
  intro source ts w seen
  have frame := length_le_encList_of_mem W seen
  have part := length_le_encPair_right P F w
  have listed := length_le_encPair_right B WL source
  change Peak.bits (install ts w) ≤ Peak.bits ts + (2 * (encPair B WL source).length + 1)
  rw [install, bits_cons, weight]
  have small := part.trans (frame.trans listed)
  exact Nat.add_le_add (rest_bits_le ts w.1)
    (Nat.add_le_add_right (Nat.mul_le_mul_left 2 small) 1)

attribute [local irreducible] accepts prepare schedule realize in
theorem attempt_poly :
    ComputableInPolyTime (fun p : Input => attempt p.1 p.2) C (encOption B) := by
  let source := fst B L
  let ordered := schedule_poly.comp (source.prod prepare_poly)
  let selected := (optionSome B).comp (realize_poly.comp (source.prod ordered))
  exact accepts_poly.ite selected (const none)

end CanonicalResidual.SemanticSupport.PrivateWitness.Phases.Connector.Join.Sparse.Peak.Batch
