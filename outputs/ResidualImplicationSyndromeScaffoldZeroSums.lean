import ResidualImplicationSyndromeScaffoldDifferences
import ResidualPhaseCommonQuotient
import ResidualChoiceFrontierMajorityValueSplitTerminalCutOptionFrontierLayerCutBinaryTrimRelPivotProjectedSignedQuotient

/-! A ternary modular zero sum implies Boolean equality, even when none of the
three pairwise differences is fixed. Discover these sums before contracting the CNF. -/
namespace CanonicalResidual.ImplicationSyndrome.SharedFrame.LeafMessages.History.Scaffold.Periods.Counting.Differences.ZeroSums

open Cslib.Logic.PL Cslib.Complexity
open Barrier (Triple)
open ModThreeDense (F)
open ModThreeDense.Signatures (Trace)
open CanonicalResidual.ProjectionWidth
open CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.BinaryTrim.RelPivot
open CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.BinaryTrim.RelPivot.Projected

set_option maxHeartbeats 1800000
set_option maxRecDepth 14500

def plus (xs ys : List F) : List F := (xs.zip ys).map fun p => p.1 + p.2

theorem plus_length {xs ys : List F} (len : xs.length = ys.length) :
    (plus xs ys).length = xs.length := by simp [plus,List.length_zip,len]

theorem dot_plus {xs ys : List F} (len : xs.length = ys.length) (a : List F) :
    ModThreeDense.dot (plus xs ys) a = ModThreeDense.dot xs a + ModThreeDense.dot ys a := by
  induction xs generalizing ys a with
  | nil => cases ys <;> simp_all [plus,ModThreeDense.dot]
  | cons x xs ih =>
    cases ys with
    | nil => simp at len
    | cons y ys =>
      cases a with
      | nil => simp [ModThreeDense.dot,plus]
      | cons b bs =>
        have tail : xs.length = ys.length := by simpa using len
        change (x+y)*b + ModThreeDense.dot (plus xs ys) bs =
          (x*b + ModThreeDense.dot xs bs) + (y*b + ModThreeDense.dot ys bs)
        rw [ih tail]
        ring

private theorem dot_zero {xs : List F} (zero : ∀ x ∈ xs,x = 0) (a : List F) :
    ModThreeDense.dot xs a = 0 := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih =>
    cases a with
    | nil => rfl
    | cons b bs =>
      simp [ModThreeDense.dot,zero x (by simp),ih (fun v hv => zero v (by simp [hv]))]

private theorem dot_zero_word (xs : List F) (n : Nat) :
    ModThreeDense.dot xs (List.replicate n 0) = 0 := by
  induction xs generalizing n with
  | nil => rfl
  | cons x xs ih => cases n <;> simp [List.replicate_succ,ModThreeDense.dot,ih]

private theorem dot_forces_zero (xs : List F)
    (annihilates : ∀ a : List F,a.length = xs.length → ModThreeDense.dot xs a = 0) :
    ∀ x ∈ xs,x = 0 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have head := annihilates (1 :: List.replicate xs.length 0) (by simp)
    simp only [ModThreeDense.dot, mul_one,dot_zero_word,add_zero] at head
    have tail := ih (fun a ha => by simpa [ModThreeDense.dot] using annihilates (0 :: a) (by simp [ha]))
    simpa using ⟨head,tail⟩

def zeroSum (x y z : ModThreeDense.Row) : Bool :=
  ((plus (plus x.coeffs y.coeffs) z.coeffs).all (· == 0)) && (x.rhs + y.rhs + z.rhs == 0)

theorem zeroSum_exact {x y z : ModThreeDense.Row}
    (xy : x.coeffs.length = y.coeffs.length) (xz : x.coeffs.length = z.coeffs.length) :
    zeroSum x y z = true ↔ ∀ a : List F,a.length = x.coeffs.length →
      ModThreeDense.value x a + ModThreeDense.value y a + ModThreeDense.value z a = 0 := by
  let cs := plus (plus x.coeffs y.coeffs) z.coeffs
  have lenXY := plus_length xy
  have len : cs.length = x.coeffs.length := (plus_length (lenXY.trans xz)).trans lenXY
  have value (a : List F) :
      ModThreeDense.value x a + ModThreeDense.value y a + ModThreeDense.value z a =
        ModThreeDense.dot cs a - (x.rhs + y.rhs + z.rhs) := by
    simp only [cs,dot_plus (lenXY.trans xz),dot_plus xy,ModThreeDense.value]
    ring
  simp only [zeroSum,Bool.and_eq_true,List.all_eq_true,beq_iff_eq]
  change (∀ c ∈ cs,c = 0) ∧ x.rhs + y.rhs + z.rhs = 0 ↔ _
  constructor
  · rintro ⟨zero,rhs⟩ a _
    simp [value,dot_zero zero,rhs]
  · intro invariant
    have rhs := invariant (List.replicate x.coeffs.length 0) (by simp)
    rw [value,dot_zero_word,zero_sub,neg_eq_zero] at rhs
    refine ⟨dot_forces_zero cs (fun a ha => ?_),rhs⟩
    simpa [value,rhs] using invariant a (ha.trans len)

theorem zeroSum_signatures_exact {n : Nat} {sys : ModThreeDense.System}
    (width : ModThreeDense.Width n sys) (feasible : ModThreeDense.Satisfiable n sys)
    {x y z : ModThreeDense.Row}
    (lx : x.coeffs.length = n) (ly : y.coeffs.length = n) (lz : z.coeffs.length = n) :
    let ps := ModThreeDense.Signatures.trace n sys
    zeroSum (ModThreeDense.Signatures.signature ps x)
        (ModThreeDense.Signatures.signature ps y) (ModThreeDense.Signatures.signature ps z) = true ↔
      ∀ a : List F,a.length = n → ModThreeDense.Holds sys a →
        ModThreeDense.value x a + ModThreeDense.value y a + ModThreeDense.value z a = 0 := by
  open ModThreeDense.Signatures in
  simp only [signature_exact]
  let ps := ModThreeDense.Signatures.trace n sys
  have len (e : ModThreeDense.Row) : (ModThreeDense.Signatures.normal ps e).coeffs.length = n :=
    (ModThreeDense.Signatures.normal_length ..).trans (ModThreeDense.Signatures.trace_length ..)
  rw [zeroSum_exact ((len x).trans (len y).symm) ((len x).trans (len z).symm)]
  constructor
  · intro all a ha model
    rw [← ModThreeDense.Signatures.normal_value width lx ha model,
      ← ModThreeDense.Signatures.normal_value width ly ha model,
      ← ModThreeDense.Signatures.normal_value width lz ha model]
    exact all a (ha.trans (len x).symm)
  · intro all seeds hs
    have length := hs.trans (len x)
    obtain ⟨a,ha,model,free⟩ := ModThreeDense.Signatures.choose_free width feasible length
    have same (e : ModThreeDense.Row) (he : e.coeffs.length = n) :
        ModThreeDense.value (ModThreeDense.Signatures.normal ps e) seeds =
          ModThreeDense.value e a := by
      rw [← ModThreeDense.Signatures.normal_value width he ha model]
      rw [ModThreeDense.Signatures.normal_mask,← free,← ModThreeDense.Signatures.normal_mask]
    simpa only [same x lx,same y ly,same z lz] using all a ha model

theorem entry_value {ts : List Triple} {a : Nat → F} (model : Models ts a) {e : Entry}
    (he : e ∈ entries (columns ts)
      (ModThreeDense.Signatures.trace (compile ts).width (compile ts).rows)) :
    ModThreeDense.value e.2 ((columns ts).map a) = a e.1 := by
  let cs := columns ts
  let values := cs.map a
  obtain ⟨⟨v,i⟩,indexed,rfl⟩ := List.mem_map.mp he
  obtain ⟨hi,eq⟩ := List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp indexed)
  change i < cs.length at hi
  change cs[i] = v at eq
  have len : values.length = (compile ts).width := List.length_map _
  have holds := (holds_compile ts a).mpr model
  have width : ModThreeDense.Width (compile ts).width (compile ts).rows := by
    intro r hr
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp hr
    exact List.length_map _
  rw [ModThreeDense.Signatures.signature_exact,
    ModThreeDense.Signatures.normal_value width (basis_width cs.length i) len holds]
  have fits : i < values.length := by simpa [values] using hi
  simpa [values,List.getElem_map,eq] using basis_value values i fits

private theorem entry_length {cs : List Nat} {ps : Trace} {e : Entry}
    (he : e ∈ entries cs ps) : e.2.coeffs.length = ps.length := by
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp he
  rw [ModThreeDense.Signatures.signature_exact]
  exact ModThreeDense.Signatures.normal_length ..

private theorem equal_bits : ∀ a b c : Bool,
    fromBool a + fromBool b + fromBool c = 0 → a = b ∧ a = c := by decide +kernel

def link (x y z : Entry) : CNF Nat :=
  if x.1 != y.1 && x.1 != z.1 && y.1 != z.1 && zeroSum x.2 y.2 z.2 then
    CommonQuotient.rows x.1 y.1 false ++ CommonQuotient.rows x.1 z.1 false
  else []

def links (bank : List Entry) : CNF Nat :=
  (bank.flatMap fun x => bank.flatMap fun y => bank.flatMap (link x y)).dedup

theorem link_width (x y z : Entry) {r : Clause Nat} (hr : r ∈ link x y z) :
    r.length ≤ 2 := by
  unfold link at hr
  split at hr
  · simp [CommonQuotient.rows] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> simp
  · simp at hr

theorem links_width (bank : List Entry) : ∀ r ∈ links bank,r.length ≤ 2 := by
  intro r hr
  obtain ⟨x,_,hx⟩ := List.mem_flatMap.mp (List.mem_dedup.mp hr)
  obtain ⟨y,_,hy⟩ := List.mem_flatMap.mp hx
  obtain ⟨z,_,hz⟩ := List.mem_flatMap.mp hy
  exact link_width x y z hz

theorem links_sound {ts : List Triple} {a : Nat → Bool} (model : Models ts (fromBool ∘ a)) :
    let q := compile ts
    (links (entries (columns ts) (ModThreeDense.Signatures.trace q.width q.rows))).eval a = true := by
  let q := compile ts
  let ps := ModThreeDense.Signatures.trace q.width q.rows
  let values := (columns ts).map (fromBool ∘ a)
  let bank := entries (columns ts) ps
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r hr
  obtain ⟨x,hx,usedX⟩ := List.mem_flatMap.mp (List.mem_dedup.mp hr)
  obtain ⟨y,hy,usedY⟩ := List.mem_flatMap.mp usedX
  obtain ⟨z,hz,hrow⟩ := List.mem_flatMap.mp usedY
  change x ∈ bank at hx
  change y ∈ bank at hy
  change z ∈ bank at hz
  unfold link at hrow
  split at hrow
  · rename_i tested
    have zero := (Bool.and_eq_true_iff.mp tested).2
    have len : values.length = x.2.coeffs.length := by
      rw [entry_length hx]
      exact (List.length_map _).trans (ModThreeDense.Signatures.trace_length ..).symm
    have sum := (zeroSum_exact ((entry_length hx).trans (entry_length hy).symm)
      ((entry_length hx).trans (entry_length hz).symm)).mp zero values len
    rw [entry_value model hx,entry_value model hy,entry_value model hz] at sum
    obtain ⟨left,right⟩ := equal_bits _ _ _ sum
    apply (CNF.eval_eq_true_iff ..).mp _ r hrow
    rw [CNF.eval_append,Bool.and_eq_true,CommonQuotient.rows_eval,CommonQuotient.rows_eval]
    exact ⟨left,right⟩
  · simp at hrow

def bankFor (f : CNF Nat) : Option (List Entry) :=
  let ts := recover f
  (ModThreeDense.Signatures.prepare (compile ts)).map (entries (columns ts))

theorem bank_units (f : CNF Nat) : (bankFor f).map units = learn f := by
  simp [bankFor,learn,Option.map_map,Function.comp_def]

theorem bank_links {f : CNF Nat} {bank : List Entry} (hit : bankFor f = some bank)
    {a : Nat → Bool} (model : f.eval a = true) : (links bank).eval a = true := by
  let ts := recover f
  have width : ModThreeDense.Width (compile ts).width (compile ts).rows := by
    intro r hr
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp hr
    exact List.length_map _
  have compatibleModel : compatible ts = true := (compatible_exact ts).mpr ⟨_,recover_sound model⟩
  change ModThreeDense.decide (compile ts) = true at compatibleModel
  change (ModThreeDense.Signatures.prepare (compile ts)).map (entries (columns ts)) = some bank at hit
  rw [ModThreeDense.Signatures.prepare_exact _ width,ite_eq_left compatibleModel,
    Option.map_some,Option.some.injEq] at hit
  rw [← hit]
  exact links_sound (recover_sound model)

def board (bank : List Entry) : Projected.State := (links bank,[])

def contract (bank : List Entry) (f : CNF Nat) : CNF Nat :=
  SignedQuotient.contract (SignedQuotient.buildPlan (board bank)) f

theorem contract_exact {f : CNF Nat} {bank : List Entry} (hit : bankFor f = some bank) :
    (contract bank f).Satisfiable ↔ f.Satisfiable := by
  let state := board bank
  have eval (a : Nat → Bool) : (contract bank f).eval a =
      f.eval (SignedPropagationSubstitution.restore (SignedQuotient.substitution state) a) := by
    rw [contract,SignedQuotient.contract,HornPair.clean_eval,SignedPropagationSubstitution.rewrite_eval]
    rfl
  constructor
  · rintro ⟨a,model⟩
    exact ⟨_,(eval a).symm ▸ model⟩
  · rintro ⟨a,model⟩
    refine ⟨a,(eval a).trans ((CNF.eval_congr fun v _ => ?_).trans model)⟩
    by_cases named : v ∈ Projected.keys state
    · exact (SignedQuotient.board_restores (s := state) (links_width bank) (bank_links hit model) named).symm
    · have no : (SignedQuotient.buildPlan state).find? (fun p => p.1 == v) = none := by
        apply List.find?_eq_none.mpr
        intro p hp
        obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hp
        have ne : x ≠ v := fun h => named (h ▸ hx)
        simp [ne]
      simp [SignedQuotient.substitution,CommonQuotient.lookup,no,SignedPropagationSubstitution.restore,
        SignedPropagationSubstitution.signedValue]

def finish (k cap : Nat) (f : CNF Nat) (bank : List Entry) : Option Bool :=
  (Periods.decideCNF k cap (contract bank f)).orElse fun _ =>
    Differences.finish k cap f (units bank)

def decideCNF (k cap : Nat) (f : CNF Nat) : Option Bool :=
  (bankFor f).elim (some false) (finish k cap f)

theorem decideCNF_exact {k cap : Nat} {f : CNF Nat} {b : Bool}
    (hit : decideCNF k cap f = some b) : b = true ↔ f.Satisfiable := by
  cases scan : bankFor f with
  | none =>
    have no : learn f = none := by rw [← bank_units,scan]; rfl
    have eq : false = b := by simpa [decideCNF,scan] using hit
    subst b
    exact iff_of_false Bool.false_ne_true (learn_none no)
  | some bank =>
    have unitsKnown : learn f = some (units bank) := by rw [← bank_units,scan]; rfl
    cases next : Periods.decideCNF k cap (contract bank f) with
    | none => exact Differences.finish_exact unitsKnown (by simpa [decideCNF,scan,finish,next] using hit)
    | some c =>
      have eq : c = b := by simpa [decideCNF,scan,finish,next] using hit
      subst b
      exact (Periods.decideCNF_exact next).trans (contract_exact scan)

theorem decideCNF_retains {k cap : Nat} {f : CNF Nat} {b : Bool}
    (old : Differences.decideCNF k cap f = some b) : decideCNF k cap f = some b := by
  cases scan : bankFor f with
  | none =>
    have no : learn f = none := by rw [← bank_units,scan]; rfl
    simpa [decideCNF,scan,Differences.decideCNF,no] using old
  | some bank =>
    have unitsKnown : learn f = some (units bank) := by rw [← bank_units,scan]; rfl
    cases next : Periods.decideCNF k cap (contract bank f) with
    | none => simpa [decideCNF,scan,finish,next,Differences.decideCNF,unitsKnown] using old
    | some c =>
      have same : c = b := Bool.eq_iff_iff.mpr (((Periods.decideCNF_exact next).trans
        (contract_exact scan)).trans (Differences.decideCNF_exact old).symm)
      simp [decideCNF,scan,finish,next,same]

end CanonicalResidual.ImplicationSyndrome.SharedFrame.LeafMessages.History.Scaffold.Periods.Counting.Differences.ZeroSums
