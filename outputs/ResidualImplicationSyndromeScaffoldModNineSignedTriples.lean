import ResidualImplicationSyndromeScaffoldModNinePairHull

/-! Match signed zero sums in the saturated affine signatures. Each pair of
oriented forms has one complementary key, computed before the third lookup. -/
namespace CanonicalResidual.ImplicationSyndrome.SharedFrame.LeafMessages.History.Scaffold.Periods.Counting.Nine.Projection.Closure.PairHull.SignedTriples

open Cslib.Logic.PL
open ModThreeDense (F dot)
open CanonicalResidual.ImplicationSyndrome.SharedFrame.LeafMessages.History.Scaffold.Periods.Counting.Differences (Entry)
open CanonicalResidual.ImplicationSyndrome.SharedFrame.LeafMessages.History.Scaffold.Periods.Counting.Differences
open CanonicalResidual.ProjectionWidth

set_option maxHeartbeats 1800000
set_option maxRecDepth 15000

abbrev Row := ModThreeDense.Row
abbrev Oriented := Literal Nat × Row

def complement (r : Row) : Row := ⟨r.coeffs.map Neg.neg,-r.rhs-1⟩

def target (x y : Row) : Row := ⟨(ZeroSums.plus x.coeffs y.coeffs).map Neg.neg,-(x.rhs+y.rhs)⟩

private theorem dot_neg (xs a : List F) : dot (xs.map Neg.neg) a = -dot xs a := by
  induction xs generalizing a with
  | nil => simp [dot]
  | cons x xs ih =>
    cases a with
    | nil => simp [dot]
    | cons b bs =>
      simp only [List.map_cons,dot,ih]
      ring

theorem complement_value (r : Row) (seed : List F) :
    ModThreeDense.value (complement r) seed = 1 - ModThreeDense.value r seed := by
  simp only [complement,ModThreeDense.value,dot_neg]
  ring

theorem target_value {x y : Row} (same : x.coeffs.length = y.coeffs.length) (seed : List F) :
    ModThreeDense.value (target x y) seed = -(ModThreeDense.value x seed + ModThreeDense.value y seed) := by
  simp only [target,ModThreeDense.value,dot_neg,ZeroSums.dot_plus same]
  ring

private theorem neg_key {xs ys : List F} (len : xs.length = ys.length)
    (zero : (ZeroSums.plus xs ys).all (· == 0) = true) : xs.map Neg.neg = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons x xs ih =>
    cases ys with
    | nil => simp at len
    | cons y ys =>
      simp only [ZeroSums.plus,List.zip_cons_cons,List.map_cons,List.all_cons,Bool.and_eq_true,
        beq_iff_eq] at zero
      have head : -x = y := by linear_combination -zero.1
      have tail := ih (by simpa using len) (by simpa only [ZeroSums.plus] using zero.2)
      simp [head,tail]

theorem match_exact {x y z : Row} (xy : x.coeffs.length = y.coeffs.length)
    (xz : x.coeffs.length = z.coeffs.length) :
    target x y = z ↔ ∀ a : List F,a.length = x.coeffs.length →
      ModThreeDense.value x a + ModThreeDense.value y a + ModThreeDense.value z a = 0 := by
  constructor
  · rintro rfl a _
    rw [target_value xy]
    ring
  · intro all
    have zero := (ZeroSums.zeroSum_exact xy xz).mpr all
    have ⟨cs,rs⟩ := Bool.and_eq_true_iff.mp zero
    have same : (ZeroSums.plus x.coeffs y.coeffs).length = z.coeffs.length :=
      (ZeroSums.plus_length xy).trans xz
    have coeffs := neg_key same cs
    have rhs : -(x.rhs+y.rhs) = z.rhs := by
      have eq := beq_iff_eq.mp rs
      linear_combination -eq
    cases z with
    | mk zc zr => exact congrArg₂ ModThreeDense.Row.mk coeffs rhs

def variants (e : Entry) : List Oriented := [((e.1,false),e.2),((e.1,true),complement e.2)]

def polarities (bank : List Entry) : List Oriented := bank.flatMap variants

def emit (x : Nat) (y z : Literal Nat) : CNF Nat :=
  CommonQuotient.rows x y.1 y.2 ++ CommonQuotient.rows x z.1 z.2

def link (x : Nat) (y : Literal Nat) (key : Row) (z : Oriented) : CNF Nat :=
  if Decidable.decide (y.1 < z.1.1) && (key == z.2) then emit x y z.1 else []

def fromPair (zs : List Oriented) (x : Entry) (y : Oriented) : CNF Nat :=
  if Decidable.decide (x.1 < y.1.1) then
    let key := target x.2 y.2
    zs.flatMap (link x.1 y.1 key)
  else []

def links (bank : List Entry) : CNF Nat :=
  let zs := polarities bank
  (bank.flatMap fun x => zs.flatMap (fromPair zs x)).dedup

private theorem emit_width (x : Nat) (y z : Literal Nat) {r : Clause Nat} (h : r ∈ emit x y z) :
    r.length ≤ 2 := by
  simp [emit,CommonQuotient.rows] at h
  rcases h with rfl | rfl | rfl | rfl <;> simp

theorem links_width (bank : List Entry) : ∀ r ∈ links bank,r.length ≤ 2 := by
  intro r used
  obtain ⟨x,_,outer⟩ := List.mem_flatMap.mp (List.mem_dedup.mp used)
  obtain ⟨y,_,middle⟩ := List.mem_flatMap.mp outer
  unfold fromPair at middle
  split at middle
  · obtain ⟨z,_,inner⟩ := List.mem_flatMap.mp middle
    unfold link at inner
    split at inner
    · exact emit_width _ _ _ inner
    · simp at inner
  · simp at middle

private theorem flips : ∀ (b flip : Bool),
    (if flip then 1-fromBool b else fromBool b) =
      fromBool (SignedPropagationSubstitution.signedValue b flip) := by decide +kernel

private theorem sum_equal : ∀ (a b c : Bool),fromBool a+fromBool b+fromBool c = 0 → a = b ∧ a = c := by
  decide +kernel

private theorem polar_read {bank : List Entry} {a : Nat → Bool} {seed : List F}
    (read : ∀ e ∈ bank,e.2.coeffs.length = seed.length ∧ ModThreeDense.value e.2 seed = fromBool (a e.1))
    {e : Oriented} (used : e ∈ polarities bank) :
    e.2.coeffs.length = seed.length ∧
      ModThreeDense.value e.2 seed = fromBool (SignedPropagationSubstitution.signedValue (a e.1.1) e.1.2) := by
  obtain ⟨x,hx,row⟩ := List.mem_flatMap.mp used
  simp only [variants,List.mem_cons,List.not_mem_nil,or_false] at row
  have ⟨len,val⟩ := read x hx
  rcases row with rfl | rfl
  · exact ⟨len,val⟩
  · refine ⟨by simpa [complement] using len,?_⟩
    rw [complement_value,val]
    exact flips (a x.1) true

theorem links_sound {bank : List Entry} {a : Nat → Bool} {seed : List F}
    (read : ∀ e ∈ bank,e.2.coeffs.length = seed.length ∧ ModThreeDense.value e.2 seed = fromBool (a e.1)) :
    (links bank).eval a = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r used
  obtain ⟨x,hx,outer⟩ := List.mem_flatMap.mp (List.mem_dedup.mp used)
  obtain ⟨y,hy,middle⟩ := List.mem_flatMap.mp outer
  unfold fromPair at middle
  split at middle
  · obtain ⟨z,hz,inner⟩ := List.mem_flatMap.mp middle
    unfold link at inner
    split at inner
    · rename_i accept
      have same := beq_iff_eq.mp (Bool.and_eq_true_iff.mp accept).2
      have ⟨lx,vx⟩ := read x hx
      have ⟨ly,vy⟩ := polar_read read hy
      have ⟨lz,vz⟩ := polar_read read hz
      have total := (match_exact (lx.trans ly.symm) (lx.trans lz.symm)).mp same seed lx.symm
      rw [vx,vy,vz] at total
      apply (CNF.eval_eq_true_iff ..).mp _ r inner
      rw [emit,CNF.eval_append,Bool.and_eq_true,CommonQuotient.rows_eval,CommonQuotient.rows_eval]
      exact sum_equal _ _ _ total
    · simp at inner
  · simp at middle

theorem discovered_links_sound {f : CNF Nat} {a : Nat → Bool} {bank : List Entry}
    (found : discover f = some bank) (model : f.eval a = true) : (links bank).eval a = true := by
  obtain ⟨labels,q,hit,len,width,holds⟩ := discover_materializes model
  rw [Option.some.inj (found.symm.trans hit)]
  apply links_sound (seed := labels.map (fromBool ∘ a))
  intro e used
  refine ⟨?_,Projection.entry_value len width a holds used⟩
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp used
  rw [ModThreeDense.Signatures.signature_exact,ModThreeDense.Signatures.normal_length,
    ModThreeDense.Signatures.trace_length,List.length_map,len]

def contract (bank : List Entry) (f : CNF Nat) : CNF Nat := contractRows (links bank) f

theorem contract_exact {f : CNF Nat} {bank : List Entry} (found : discover f = some bank) :
    (contract bank f).Satisfiable ↔ f.Satisfiable :=
  contractRows_exact (links_width bank) (fun _ model => discovered_links_sound found model)

def tryTriples (k cap : Nat) (f : CNF Nat) : Option Bool :=
  (discover f).elim (some false) fun bank =>
    let h := links bank
    if h.isEmpty then none else PairHull.decideCNF k cap (contractRows h f)

theorem tryTriples_exact {k cap : Nat} {f : CNF Nat} {b : Bool}
    (hit : tryTriples k cap f = some b) : b = true ↔ f.Satisfiable := by
  cases looked : discover f with
  | none =>
    have eq : false = b := by simpa [tryTriples,looked] using hit
    subst b
    exact iff_of_false Bool.false_ne_true (fun ⟨a,ha⟩ => by
      obtain ⟨_,seen,_⟩ := discover_sound ha
      simp [looked] at seen)
  | some bank =>
    by_cases empty : links bank = []
    · simp [tryTriples,looked,empty] at hit
    · exact (PairHull.decideCNF_exact (by simpa [tryTriples,looked,empty,contract] using hit)).trans (contract_exact looked)

def decideCNF (k cap : Nat) (f : CNF Nat) : Option Bool :=
  (tryTriples k cap f).orElse fun _ => PairHull.decideCNF k cap f

theorem decideCNF_exact {k cap : Nat} {f : CNF Nat} {b : Bool} (hit : decideCNF k cap f = some b) :
    b = true ↔ f.Satisfiable := by
  cases first : tryTriples k cap f with
  | none => exact PairHull.decideCNF_exact (by simpa [decideCNF,first] using hit)
  | some answer =>
    have eq : answer = b := by simpa [decideCNF,first] using hit
    subst b
    exact tryTriples_exact first

theorem decideCNF_retains {k cap : Nat} {f : CNF Nat} {b : Bool} (old : PairHull.decideCNF k cap f = some b) :
    decideCNF k cap f = some b := by
  cases first : tryTriples k cap f with
  | none => simpa [decideCNF,first] using old
  | some a =>
    have eq : a = b := Bool.eq_iff_iff.mpr ((tryTriples_exact first).trans (PairHull.decideCNF_exact old).symm)
    simp [decideCNF,first,eq]

end CanonicalResidual.ImplicationSyndrome.SharedFrame.LeafMessages.History.Scaffold.Periods.Counting.Nine.Projection.Closure.PairHull.SignedTriples
