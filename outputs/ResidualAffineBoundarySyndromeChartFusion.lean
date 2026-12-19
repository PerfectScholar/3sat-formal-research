import ResidualAffineBoundarySyndromeChartNormalizeNative

/-! Collapse two overlapping denial tables when their union admits a common observation. -/
namespace CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded.Boundary.Cover.Raw.Discovery.Partial.Syndrome.Repair.Charts.Prune.Normalize.Fusion

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open AffineRows (Equations)
open BinaryTorsoPath.TwoCut.ScopedFlips (Scope words words_complete bit bit_tabulate tabulate shift permits
  permits_iff equation_exact local_annihilator)

local notation "observe" => BinaryTorsoPath.TwoCut.ScopedFlips.restrict
local notation "translate" => FlipNormalization.xor

set_option maxHeartbeats 1750000

def PairBlocks (l r : Entry) (a : Assignment) : Prop := BlocksAt l a ∨ BlocksAt r a

def positive (F : Equations) (l r : Entry) (s : Scope) (w : Observation) : Bool :=
  hit true F l s w || hit true F r s w

def neither (F : Equations) (l r : Entry) (s : Scope) (w : Observation) : Bool :=
  words.any fun u => words.any fun v =>
    !bit l.2 u && !bit r.2 v && compatible F (l.1,r.1,s) (u,v,w)

theorem positive_exact (F : Equations) (l r : Entry) (s : Scope) (w : Observation) :
    positive F l r s w = true ↔ ∃ a : Assignment, F.Holds a ∧ observe s a = w ∧ PairBlocks l r a := by
  simp only [positive,Bool.or_eq_true,hit_exact,PairBlocks,BlocksAt]
  constructor
  · rintro (⟨a,ha,seen,left⟩ | ⟨a,ha,seen,right⟩)
    · exact ⟨a,ha,seen,Or.inl left⟩
    · exact ⟨a,ha,seen,Or.inr right⟩
  · rintro ⟨a,ha,seen,left | right⟩
    · exact Or.inl ⟨a,ha,seen,left⟩
    · exact Or.inr ⟨a,ha,seen,right⟩

theorem neither_exact (F : Equations) (l r : Entry) (s : Scope) (w : Observation) :
    neither F l r s w = true ↔ ∃ a : Assignment, F.Holds a ∧ observe s a = w ∧ ¬ PairBlocks l r a := by
  simp only [neither,List.any_eq_true,Bool.and_eq_true,Bool.not_eq_true',Bool.eq_false_iff,compatible_exact,
    PairBlocks,BlocksAt,not_or]
  constructor
  · rintro ⟨u,_,v,_,⟨⟨offL,offR⟩,a,ha,left,right,seen⟩⟩
    refine ⟨a,ha,seen,?_,?_⟩
    · simpa only [left] using offL
    · simpa only [right] using offR
  · rintro ⟨a,ha,seen,offL,offR⟩
    exact ⟨_,words_complete _,_,words_complete _,⟨⟨offL,offR⟩,a,ha,rfl,rfl,seen⟩⟩

def fits (F : Equations) (l r : Entry) (s : Scope) : Bool :=
  words.all fun w => !(positive F l r s w && neither F l r s w)

def Determined (F : Equations) (l r : Entry) (s : Scope) : Prop :=
  ∀ a b : Assignment, F.Holds a → F.Holds b → observe s a = observe s b →
    (PairBlocks l r a ↔ PairBlocks l r b)

theorem fits_exact (F : Equations) (l r : Entry) (s : Scope) :
    fits F l r s = true ↔ Determined F l r s := by
  simp only [fits,List.all_eq_true,Bool.not_eq_true',Bool.eq_false_iff]
  constructor
  · intro safe a b ha hb same
    have carry {x y : Assignment} (hx : F.Holds x) (hy : F.Holds y)
        (agree : observe s x = observe s y) (yes : PairBlocks l r x) : PairBlocks l r y := by
      by_contra no
      exact safe (observe s x) (words_complete _) (Bool.and_eq_true_iff.mpr
        ⟨(positive_exact ..).mpr ⟨x,hx,rfl,yes⟩,(neither_exact ..).mpr ⟨y,hy,agree.symm,no⟩⟩)
    exact ⟨carry ha hb same,carry hb ha same.symm⟩
  · intro determined w _ clash
    obtain ⟨hit,miss⟩ := Bool.and_eq_true_iff.mp clash
    obtain ⟨a,ha,wa,yes⟩ := (positive_exact ..).mp hit
    obtain ⟨b,hb,wb,no⟩ := (neither_exact ..).mp miss
    exact no ((determined a b ha hb (wa.trans wb.symm)).mp yes)

def combine (F : Equations) (l r : Entry) (s : Scope) : Entry := (s,tabulate (positive F l r s))

theorem combine_witness (F : Equations) (l r : Entry) (s : Scope) (w : Observation) :
    bit (combine F l r s).2 w = true ↔ ∃ a : Assignment, F.Holds a ∧ observe s a = w ∧ PairBlocks l r a := by
  simp only [combine,bit_tabulate,positive_exact]

theorem combine_exact {F : Equations} {l r : Entry} {s : Scope} {a : Assignment}
    (found : fits F l r s = true) (base : F.Holds a) : BlocksAt (combine F l r s) a ↔ PairBlocks l r a := by
  rw [BlocksAt,combine_witness]
  constructor
  · rintro ⟨b,hb,atW,yes⟩
    exact ((fits_exact ..).mp found b a hb base atW).mp yes
  · intro yes
    exact ⟨a,base,rfl,yes⟩

def fuse (F : Equations) (ss : List Scope) (l r : Entry) : Option Entry :=
  (ss.find? (fits F l r)).map (combine F l r)

theorem fuse_spec {F : Equations} {ss : List Scope} {l r e : Entry} (h : fuse F ss l r = some e) :
    ∃ s ∈ ss, fits F l r s = true ∧ e = combine F l r s := by
  unfold fuse at h
  cases hFind : ss.find? (fits F l r) with
  | none => simp [hFind] at h
  | some s => exact ⟨s,List.mem_of_find?_eq_some hFind,List.find?_some hFind,
      (by simpa only [hFind,Option.map_some,Option.some.injEq] using h : combine F l r s = e).symm⟩

theorem fuse_complete {F : Equations} {ss : List Scope} {l r : Entry} :
    fuse F ss l r = none ↔ ∀ s ∈ ss, ¬ Determined F l r s := by
  rw [fuse,Option.map_eq_none_iff,List.find?_eq_none]
  exact forall_congr' fun s => forall_congr' fun _ => by
    exact not_congr (fits_exact ..)

abbrev Indexed := Entry × Nat
abbrev Choice := (Nat × Nat) × Entry

def right (F : Equations) (ss : List Scope) (l : Entry) (rs : List Entry) : Option (Nat × Entry) :=
  rs.zipIdx.findSome? fun r => (fuse F ss l r.1).map (fun z => (r.2,z))

def atLeft (F : Equations) (ss : List Scope) (es : List Entry) (p : Indexed) : Option Choice :=
  (right F ss p.1 (es.drop (p.2+1))).map (fun z => ((p.2,z.1),z.2))

def pick (F : Equations) (ss : List Scope) (es : List Entry) : Option Choice :=
  es.zipIdx.findSome? (atLeft F ss es)

def withoutPair (es : List Entry) (i j : Nat) : List Entry :=
  let rs := es.drop (i+1)
  es.take i ++ (rs.take j ++ rs.drop (j+1))

def step (F : Equations) (ss : List Scope) (es : List Entry) : List Entry :=
  (pick F ss es).elim es (fun p => p.2 :: withoutPair es p.1.1 p.1.2)

private theorem split_at {xs : List Entry} {i : Nat} {e : Entry} (hit : xs[i]? = some e) :
    xs = xs.take i ++ e :: xs.drop (i+1) := by
  induction xs generalizing i with
  | nil => simp at hit
  | cons x xs ih =>
    cases i with
    | zero => simpa using hit
    | succ n =>
      have tail := ih (by simpa using hit : xs[n]? = some e)
      exact congrArg (List.cons x) tail

theorem pick_spec {F : Equations} {ss : List Scope} {es : List Entry} {p : Choice}
    (h : pick F ss es = some p) :
    ∃ l r, es[p.1.1]? = some l ∧ (es.drop (p.1.1+1))[p.1.2]? = some r ∧ fuse F ss l r = some p.2 := by
  obtain ⟨⟨l,i⟩,hl,atI⟩ := List.exists_of_findSome?_eq_some h
  unfold atLeft at atI
  cases hRight : right F ss l (es.drop (i+1)) with
  | none => simp [hRight] at atI
  | some jz =>
    obtain rfl : (((i,jz.1),jz.2) : Choice) = p := by
      simpa only [hRight,Option.map_some,Option.some.injEq] using atI
    obtain ⟨⟨r,j⟩,hr,atJ⟩ := List.exists_of_findSome?_eq_some hRight
    cases hFuse : fuse F ss l r with
    | none => simp [hFuse] at atJ
    | some z =>
      obtain rfl : ((j,z) : Nat × Entry) = jz := by
        simpa only [hFuse,Option.map_some,Option.some.injEq] using atJ
      exact ⟨l,r,List.mk_mem_zipIdx_iff_getElem?.mp hl,List.mk_mem_zipIdx_iff_getElem?.mp hr,hFuse⟩

theorem pick_none {F : Equations} {ss : List Scope} {es : List Entry} :
    pick F ss es = none ↔ ∀ l : Indexed, l ∈ es.zipIdx →
      ∀ r ∈ es.drop (l.2+1), fuse F ss l.1 r = none := by
  rw [pick,List.findSome?_eq_none_iff]
  refine forall_congr' fun l => forall_congr' fun _ => ?_
  simp only [atLeft,Option.map_eq_none_iff,right,List.findSome?_eq_none_iff]
  constructor
  · intro h r hr
    obtain ⟨j,got⟩ := List.mem_iff_getElem?.mp hr
    exact h (r,j) (List.mk_mem_zipIdx_iff_getElem?.mpr got)
  · intro h r hr
    exact h r.1 (List.mem_iff_getElem?.mpr ⟨r.2,List.mem_zipIdx_iff_getElem?.mp hr⟩)

theorem withoutPair_sublist (es : List Entry) (i j : Nat) : (withoutPair es i j).Sublist es := by
  have skip (xs : List Entry) (n : Nat) : (xs.take n ++ xs.drop (n+1)).Sublist xs := by
    have out := (List.drop_sublist_drop_left xs (by omega : n ≤ n+1)).append_left (xs.take n)
    rw [List.take_append_drop] at out
    exact out
  exact (((skip (es.drop (i+1)) j).append_left (es.take i))).trans (skip es i)

private theorem split_pair {es : List Entry} {i j : Nat} {l r : Entry}
    (left : es[i]? = some l) (right : (es.drop (i+1))[j]? = some r) :
    ∀ e : Entry, e ∈ es ↔ e = l ∨ e = r ∨ e ∈ withoutPair es i j := by
  intro e
  have all := split_at left
  have endPart := split_at right
  show e ∈ es ↔ _
  conv_lhs => rw [all,endPart]
  simp only [withoutPair,List.mem_append,List.mem_cons]
  tauto

theorem step_exact {F : Equations} {a : Assignment} (base : F.Holds a) (ss : List Scope) (es : List Entry) :
    BlocksAny (step F ss es) a ↔ BlocksAny es a := by
  cases h : pick F ss es with
  | none => simp [step,h]
  | some p =>
    obtain ⟨l,r,left,right,result⟩ := pick_spec h
    obtain ⟨s,_,ok,eq⟩ := fuse_spec result
    have union : BlocksAt p.2 a ↔ PairBlocks l r a := eq.symm ▸ combine_exact ok base
    simp only [step,h,Option.elim_some,BlocksAny,List.mem_cons,split_pair left right,PairBlocks] at ⊢ union
    constructor
    · rintro ⟨e,rfl | keep,deny⟩
      · rcases union.mp deny with got | got
        · exact ⟨l,Or.inl rfl,got⟩
        · exact ⟨r,Or.inr (Or.inl rfl),got⟩
      · exact ⟨e,Or.inr (Or.inr keep),deny⟩
    · rintro ⟨e,rfl | rfl | keep,deny⟩
      · exact ⟨p.2,Or.inl rfl,union.mpr (Or.inl deny)⟩
      · exact ⟨p.2,Or.inl rfl,union.mpr (Or.inr deny)⟩
      · exact ⟨e,Or.inr keep,deny⟩

theorem step_short {F : Equations} {ss : List Scope} {es : List Entry} {p : Choice}
    (found : pick F ss es = some p) : (step F ss es).length + 1 = es.length := by
  obtain ⟨l,r,left,right,_⟩ := pick_spec found
  have first := congrArg List.length (split_at left)
  have second := congrArg List.length (split_at right)
  simp only [List.length_append,List.length_cons] at first second
  simp only [step,found,Option.elim_some,withoutPair,List.length_append,List.length_cons]
  omega

theorem step_length (F : Equations) (ss : List Scope) (es : List Entry) :
    (step F ss es).length ≤ es.length := by
  cases h : pick F ss es with
  | none => simp [step,h]
  | some p => have n := step_short h; omega

theorem step_fixed_iff (F : Equations) (ss : List Scope) (es : List Entry) :
    step F ss es = es ↔ pick F ss es = none := by
  constructor
  · intro same
    cases h : pick F ss es with
    | none => rfl
    | some p => have n := step_short h; rw [same] at n; omega
  · intro h
    simp [step,h]

def close (F : Equations) (ss : List Scope) (es : List Entry) : List Entry := (step F ss)^[es.length] es

theorem iterate_exact {F : Equations} {a : Assignment} (base : F.Holds a) (ss : List Scope)
    (n : Nat) (es : List Entry) :
    BlocksAny ((step F ss)^[n] es) a ↔ BlocksAny es a := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply',step_exact base,ih]

theorem close_exact {F : Equations} {a : Assignment} (base : F.Holds a) (ss : List Scope) (es : List Entry) :
    BlocksAny (close F ss es) a ↔ BlocksAny es a := iterate_exact base ss _ es

private theorem fixed_after (F : Equations) (ss : List Scope) (es : List Entry) (n : Nat)
    (budget : es.length ≤ n) : step F ss ((step F ss)^[n] es) = (step F ss)^[n] es := by
  induction n generalizing es with
  | zero =>
    change step F ss es = es
    rw [step_fixed_iff]
    cases h : pick F ss es with
    | none => rfl
    | some p => have n := step_short h; omega
  | succ n ih =>
    by_cases fixed : step F ss es = es
    · rw [Function.iterate_fixed fixed,fixed]
    · rw [Function.iterate_succ_apply]
      cases h : pick F ss es with
      | none => exact (fixed ((step_fixed_iff ..).mpr h)).elim
      | some p => exact ih _ (by have length := step_short h; omega)

theorem close_fixed (F : Equations) (ss : List Scope) (es : List Entry) :
    pick F ss (close F ss es) = none :=
  (step_fixed_iff ..).mp (fixed_after F ss es _ le_rfl)

end CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded.Boundary.Cover.Raw.Discovery.Partial.Syndrome.Repair.Charts.Prune.Normalize.Fusion
