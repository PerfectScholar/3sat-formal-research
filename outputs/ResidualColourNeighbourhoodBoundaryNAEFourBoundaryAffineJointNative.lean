import ResidualColourNeighbourhoodBoundaryNAEFourBoundaryAffineJointSchedule

namespace CanonicalResidual.NAE.LowOccurrence.NeutralWires.FourBoundary.Affine.Joint

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime PhaseJoin
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)
open TwoTerminal (Names localRows_poly outsideRows_poly)
open ClosedComponentSqueeze (assignments_poly)
open SameScopeTrim (value_poly)

set_option maxRecDepth 21500
set_option maxHeartbeats 1550000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev R := encClause N
private abbrev C := encCNF
private abbrev K := encList N
private abbrev Ks := encList K
private abbrev E2 := encPair N N
private abbrev E3 := encPair N E2
private abbrev E := encPair N E3
private abbrev Q := encPair C E
private abbrev P := encPair B (encPair B B)
private abbrev Ps := encList P
private abbrev Specs := encList (encPair P B)
private abbrev F := encAffineEquation N
private abbrev G := XORSAT.encoding
private abbrev M := encPair G C
private abbrev J := encPair M E
private abbrev O := encOption M
private abbrev W := encList B
private abbrev ArmCode := encPair M K
private abbrev Arms := encList ArmCode
private abbrev Input := encPair E (encPair ArmCode (encPair B P))
private abbrev WithWord := encPair Input W
private abbrev Stack := encPair E Arms

private theorem xor_poly {α : Type} {enc : α ↪ List Bool} {f g : α → Bool}
    (a : ComputableInPolyTime f enc B) (b : ComputableInPolyTime g enc B) :
    ComputableInPolyTime (fun x => f x ^^ g x) enc B := bool_xor.comp (a.prod b)

private theorem affine_only_poly : ComputableInPolyTime affineOnly M K := by
  let s := fst M N
  let v := snd M N
  let raw := (CNF.computableInPolyTime_vars N).comp s.snd'
  have names := AffineRows.labels_poly.comp (fst G C)
  exact filterWithInput (test := fun (s : Board) v => !s.2.vars.contains v) names
    (bool_not.comp (contains raw v))

theorem normalize_poly : ComputableInPolyTime normalize M M := by
  exact (AffineRows.project_poly.comp ((fst G C).prod affine_only_poly)).prod (snd G C)

private theorem footprint_poly : ComputableInPolyTime footprint F R := by
  have mk : ComputableInPolyTime (fun v : Nat => (v,true)) N (encPair N B) :=
    id'.prod (const true)
  exact (map mk).comp (encAffineEquation_vars_polyTime N id')

theorem carrier_poly : ComputableInPolyTime carrier M C :=
  listAppend' (snd G C) ((map footprint_poly).comp (fst G C))

private theorem qry_poly : ComputableInPolyTime qry J Q :=
  (carrier_poly.comp (fst M E)).prod (snd M E)

private theorem eq_touches_poly :
    ComputableInPolyTime (fun p : Names × AffineEquation Nat => eqTouches p.1 p.2) (encPair K F) B := by
  let ctx := fst (encPair K F) N
  let v := snd (encPair K F) N
  exact anyWithInput (test := fun (p : Names × AffineEquation Nat) v => p.1.contains v)
    (encAffineEquation_vars_polyTime N (snd K F)) (contains ctx.fst' v)

private theorem local_board_poly :
    ComputableInPolyTime (fun d : Board × Names => localBoard d.1 d.2) (encPair M K) M := by
  let ctx := fst (encPair M K) F
  let test := eq_touches_poly.comp (ctx.snd'.prod (snd (encPair M K) F))
  let equations := filterWithInput (test := fun (p : Board × Names) e => eqTouches p.2 e)
    (fst M K).fst' test
  let raw := localRows_poly.comp ((fst M K).snd'.prod (snd M K))
  exact equations.prod raw

private theorem outside_board_poly :
    ComputableInPolyTime (fun d : Board × Names => outsideBoard d.1 d.2) (encPair M K) M := by
  let ctx := fst (encPair M K) F
  let test := eq_touches_poly.comp (ctx.snd'.prod (snd (encPair M K) F))
  let equations := filterWithInput (test := fun (p : Board × Names) e => !(eqTouches p.2 e))
    (fst M K).fst' (bool_not.comp test)
  let raw := outsideRows_poly.comp ((fst M K).snd'.prod (snd M K))
  exact equations.prod raw

private theorem prepare_poly :
    ComputableInPolyTime (fun d : Job × List Names => prepare d.1 d.2) (encPair J Ks) Arms := by
  let ctx := fst (encPair J Ks) K
  let ns := snd (encPair J Ks) K
  let part := local_board_poly.comp (ctx.fst'.fst'.prod ns)
  exact mapWithInput (snd J Ks) (part.prod ns)

private theorem equation_eval_poly {α : Type} {enc : α ↪ List Bool} {a : α → Nat → Bool}
    (read : ComputableInPolyTime (fun p : α × Nat => a p.1 p.2) (encPair enc N) B) :
    ComputableInPolyTime (fun p : α × AffineEquation Nat => decide (p.2.Holds (a p.1))) (encPair enc F) B := by
  let ctx := fst (encPair enc F) N
  let v := snd (encPair enc F) N
  let ls := encAffineEquation_vars_polyTime N (snd enc F)
  let bits := mapWithInput (f := fun (p : α × AffineEquation Nat) x => a p.1 x)
    ls (read.comp (ctx.fst'.prod v))
  let sum := XORSAT.computableInPolyTime_sum.comp (listToBits.comp bits)
  have code := beq sum (encAffineEquation_rhs_polyTime N (snd enc F))
  exact code.of_enc_eq (fun _ => by
    simp [AffineEquation.Holds,Bool.beq_eq_decide_eq,Function.comp_def]
    rfl)

private theorem word_poly :
    ComputableInPolyTime (fun d : (Pins × Arm × (Bool × Phase)) × List Bool =>
      wordAccepts d.1.1 d.1.2.1 d.1.2.2.1 d.1.2.2.2 d.2) WithWord B := by
  let base := fst WithWord N
  let frame := base.fst'
  let p := frame.fst'
  let arm := frame.snd'.fst'
  let sign := frame.snd'.snd'.fst'
  let b := frame.snd'.snd'.snd'
  let x := snd WithWord N
  let outer := (beq x p.fst').ite sign
    ((beq x p.snd'.fst').ite (xor_poly sign b.fst')
      ((beq x p.snd'.snd'.fst').ite (xor_poly sign b.snd'.fst') (xor_poly sign b.snd'.snd')))
  let belongs := bool_or' (bool_or' (beq x p.fst') (beq x p.snd'.fst'))
    (bool_or' (beq x p.snd'.snd'.fst') (beq x p.snd'.snd'.snd'))
  let ordinary := value_poly.comp ((arm.snd'.prod base.snd').prod x)
  have read : ComputableInPolyTime (fun d : ((Pins × Arm × (Bool × Phase)) × List Bool) × Nat =>
    assignment d.1.1.1 d.1.1.2.1.2 d.1.1.2.2.1 d.1.1.2.2.2 d.1.2 d.2) (encPair WithWord N) B :=
    (belongs.ite outer ordinary).of_enc_eq (fun _ => by
      simp [assignment,reference,pinNames,Bool.or_assoc,Bool.beq_eq_decide_eq])
  let s := (fst Input W).snd'.fst'.fst'
  let σ (d : (Pins × Arm × (Bool × Phase)) × List Bool) (x : Nat) :=
    assignment d.1.1 d.1.2.1.2 d.1.2.2.1 d.1.2.2.2 d.2 x
  let eval := equation_eval_poly (enc := WithWord) (a := σ) read
  let allEq := allWithInput (test := fun d r => decide (r.Holds (σ d))) s.fst' eval
  have yes := CNF.computableInPolyTime_eval (σ := σ) s.snd' read
  have no := CNF.computableInPolyTime_eval (σ := fun d x => !(σ d x)) s.snd' (bool_not.comp read)
  exact bool_and' allEq (bool_and' yes no)

private theorem arm_poly :
    ComputableInPolyTime (fun d : Pins × Arm × (Bool × Phase) =>
      armAccepts d.1 d.2.1 d.2.2.1 d.2.2.2) Input B := by
  let ns := (snd E (encPair ArmCode (encPair B P))).fst'.snd'
  exact anyWithInput ((assignments_poly 8).comp ns) word_poly

private theorem table_poly :
    ComputableInPolyTime (fun d : (Pins × List Arm) × Bool => table d.1.1 d.1.2 d.2)
      (encPair Stack B) Ps := by
  let main := encPair Stack B
  let base := fst main P
  let b := snd main P
  let sample := encPair main P
  let ctx := fst sample ArmCode
  let arm := snd sample ArmCode
  let pin := ctx.fst'.fst'.fst'
  let pass := arm_poly.comp (pin.prod (arm.prod (ctx.fst'.snd'.prod ctx.snd')))
  let possible := allWithInput (test := fun (d : ((Pins × List Arm) × Bool) × Phase) arm =>
    armAccepts d.1.1.1 arm d.1.2 d.2) base.fst'.snd' pass
  have check := filterWithInput (test := fun (d : (Pins × List Arm) × Bool) b => permits d.1.1 d.1.2 d.2 b)
    (const (encIn := main) (encOut := Ps) phases) possible
  exact check

private theorem matched_poly :
    ComputableInPolyTime (fun d : Pins × List Arm => matchedRows d.1 d.2) Stack (encOption Specs) := by
  let low := table_poly.comp (id'.prod (const false))
  let high := table_poly.comp (id'.prod (const true))
  let a := fst Ps Ps
  let b := snd Ps Ps
  let convert := (beq a b).ite (Affine.decode_poly.comp a) (const (encOut := encOption Specs) none)
  have code := convert.comp (low.prod high)
  exact code.of_enc_eq (fun _ => by simp [matchedRows])

private theorem ordered_poly : ComputableInPolyTime ordered E B := by
  let more := snd N E3
  exact bool_and' (bool_and' (binary_lt' (fst N E3) more.fst') (binary_lt' more.fst' more.snd'.fst'))
    (binary_lt' more.snd'.fst' more.snd'.snd')

private theorem private_poly : ComputableInPolyTime privateNames Ks K :=
  (AutarkyProfile.dedup_poly N).comp (flatten N)

private theorem render_poly :
    ComputableInPolyTime (fun d : Pins × List Spec => render d.1 d.2) (encPair E Specs) G := by
  let context := fst (encPair E Specs) (encPair P B)
  let p := context.fst'
  let r := snd (encPair E Specs) (encPair P B)
  let c := r.fst'
  let root := (xor_poly (xor_poly c.fst' c.snd'.fst') c.snd'.snd').ite
    (cons' p.fst' (const [])) (const (encOut := K) [])
  let second := c.fst'.ite (cons' p.snd'.fst' (const [])) (const (encOut := K) [])
  let third := c.snd'.fst'.ite (cons' p.snd'.snd'.fst' (const [])) (const (encOut := K) [])
  let fourth := c.snd'.snd'.ite (cons' p.snd'.snd'.snd' (const [])) (const (encOut := K) [])
  let names := listAppend' (listAppend' (listAppend' root second) third) fourth
  exact mapWithInput (snd E Specs) (encAffineEquation_mk_polyTime N names r.snd')

private theorem replace_poly :
    ComputableInPolyTime (fun d : (Job × Names) × List Spec => replace d.1.1 d.1.2 d.2)
      (encPair (encPair J K) Specs) M := by
  let ctx := fst (encPair J K) Specs
  let j := ctx.fst'
  let xs := ctx.snd'
  let code := snd (encPair J K) Specs
  let outside := outside_board_poly.comp (j.fst'.prod xs)
  let projected := render_poly.comp (j.snd'.prod code)
  exact (listAppend' outside.fst' projected).prod outside.snd'

private theorem inspect_chosen_poly :
    ComputableInPolyTime (fun d : Job × List Names => inspectChosen d.1 d.2) (encPair J Ks) O := by
  let arg := encPair J Ks
  let j := fst J Ks
  let ns := snd J Ks
  let xs := private_poly.comp ns
  let data := prepare_poly.comp (j.prod ns)
  let matched := (matched_poly.comp (j.snd'.prod data)).comp (fst arg K)
  let recovery := replace_poly.comp (((fst (encPair arg K) Specs).fst'.fst'.prod
    (fst (encPair arg K) Specs).snd').prod (snd (encPair arg K) Specs))
  let result := optionMapWithInput (f := fun (p : (Job × List Names) × Names) rows =>
    replace p.1.1 p.2 rows) matched recovery
  let scope := fst arg K
  let body := localRows_poly.comp (scope.fst'.fst'.snd'.prod (snd arg K))
  let keep := bool_not.comp ((listIsEmpty' R).comp body)
  let safe := bool_and' (ordered_poly.comp scope.fst'.snd') keep
  have code := (safe.ite result (const (encOut := O) none)).comp (id'.prod xs)
  exact code.of_enc_eq (fun _ => rfl)

theorem inspect_poly : ComputableInPolyTime inspect J O := by
  have code := inspect_chosen_poly.comp (id'.prod (FourBoundary.selected_poly.comp qry_poly))
  exact code.of_enc_eq (fun _ => rfl)

private theorem prioritized_poly (wantBinary : Bool) : ComputableInPolyTime (prioritized wantBinary) J O := by
  let j := fst J Ks
  let ns := snd J Ks
  let hidden := private_poly.comp ns
  let outside := outsideRows_poly.comp (j.fst'.snd'.prod hidden)
  have binary : ComputableInPolyTime binaryInput C B :=
    allWithInput (test := fun (_ : Formula) (r : Row) => decide (r.length ≤ 2)) (id' (encIn := C))
      ((unary_le' (length_list (encPair N B)) (const 2)).comp (snd C R))
  let ready := beq (binary.comp outside) (const wantBinary)
  have code := (ready.ite inspect_chosen_poly (const none)).comp
    (id'.prod (FourBoundary.selected_poly.comp qry_poly))
  exact code.of_enc_eq (fun _ => by simp [prioritized])

theorem step_poly : ComputableInPolyTime step M O := by
  let body := quadruples_poly.comp (snd G C)
  let best := findSome_poly (offer := fun s p => prioritized true (s,p)) body (prioritized_poly true)
  let rest := findSome_poly (offer := fun s p => prioritized false (s,p)) body (prioritized_poly false)
  have scanCode : ComputableInPolyTime scan M O :=
    (optionElimWithInput (body := fun (_ : Board) b => some b) best rest
      ((optionSome M).comp (snd M M))).of_enc_eq
      (fun s => by cases h : (quadruples s.2).findSome? (fun p => prioritized true (s,p)) <;> simp [scan,h])
  exact scanCode.comp normalize_poly

private theorem tick_poly : ComputableInPolyTime tick M M :=
  optionGetDWithInput step_poly id'

private def size (s : Board) : Nat :=
  (M s).length + (C (carrier s)).length + (carrier s).vars.length

private def rowBudget (s : Board) : Nat := 2*((size s+4)*(2*size s+1))+2

private def limit (s : Board) : Nat := 2*((17*size s)*(2*rowBudget s+1))+1+size s

private theorem size_poly : PolyBounded (fun s => (M s).length) size := by
  have core : PolyBounded (fun s : Board => (M s).length) (fun s => (M s).length) := PolyBounded.self
  have vars := ((length_list N).comp ((CNF.computableInPolyTime_vars N).comp carrier_poly)).polyBounded_length
  have varCount : PolyBounded (fun s : Board => (M s).length) (fun s => (carrier s).vars.length) := by
    simpa only [Function.comp_apply,encUnary_apply,List.length_replicate] using vars
  change PolyBounded (fun s : Board => (M s).length)
    (fun s => (M s).length + (C (carrier s)).length + (carrier s).vars.length)
  exact (core.add carrier_poly.polyBounded_length).add varCount

private theorem limit_poly : PolyBounded (fun s => (M s).length) limit := by
  have n := size_poly
  have stride := ((PolyBounded.const 2).mul n).add (PolyBounded.const 1)
  have names := (n.add (PolyBounded.const 4)).mul stride
  have row := ((PolyBounded.const 2).mul names).add (PolyBounded.const 2)
  exact (((PolyBounded.const 2).mul (((PolyBounded.const 17).mul n).mul
    (((PolyBounded.const 2).mul row).add (PolyBounded.const 1)))).add (PolyBounded.const 1)).add n

private structure Bound (seed : Board) (i : Nat) (s : Board) : Prop where
  raw : s.2.Sublist seed.2
  labels : (carrier s).vars ⊆ (carrier seed).vars
  count : s.1.length ≤ seed.1.length + 16*i
  width : ∀ e ∈ s.1, e.vars.length ≤ size seed + 4

private theorem input_width (s : Board) {e : AffineEquation Nat} (used : e ∈ s.1) :
    e.vars.length ≤ (M s).length := by
  have part : (K e.vars).length ≤ (F e).length := by
    rw [encAffineEquation_apply,length_encPair]
    change (K e.vars).length ≤ 2*(K e.vars).length+1+(B e.rhs).length
    omega
  exact (length_le_length_encList N e.vars).trans (part.trans
    ((length_le_encList_of_mem F used).trans (length_le_encPair_left G C s)))

private theorem bound_start (seed : Board) : Bound seed 0 seed := by
  refine ⟨List.Sublist.refl _,List.Subset.refl _,by simp,fun e used => ?_⟩
  have cap := input_width seed used
  unfold size
  omega

private theorem bound_next {seed s : Board} {i : Nat} (prior : Bound seed i s) :
    Bound seed (i+1) (tick s) := by
  cases h : step s with
  | none =>
    have count : s.1.length ≤ seed.1.length + 16*(i+1) := by have n := prior.count; omega
    simpa only [tick,h,Option.getD_none] using (show Bound seed (i+1) s from
      ⟨prior.raw,prior.labels,count,prior.width⟩)
  | some t =>
    obtain ⟨sub,_,count,each⟩ := step_size h
    have raw : t.2.vars ⊆ s.2.vars := (sub.flatten.map Prod.fst).subset
    have names : (carrier t).vars ⊆ (carrier seed).vars := by
      intro x used
      rcases carrier_vars.mp used with inRaw | inAffine
      · exact prior.labels (carrier_vars.mpr (.inl (raw inRaw)))
      · obtain ⟨e,he,hx⟩ := XORSAT.mem_labels.mp inAffine
        exact prior.labels ((each e he).2 hx)
    have cards : (XORSAT.labels s.1).length ≤ (carrier seed).vars.length :=
      (XORSAT.nodup_labels _).length_le_of_subset (fun _ used => prior.labels (carrier_vars.mpr (.inr used)))
    have cap : max 4 (XORSAT.labels s.1).length ≤ size seed + 4 := by unfold size; omega
    have next : Bound seed (i+1) t :=
      ⟨sub.trans prior.raw,names,by have n := prior.count; omega,fun e he => ((each e he).1).trans cap⟩
    simpa only [tick,h,Option.getD_some] using next

private theorem name_bits {seed : Board} {x : Nat} (used : x ∈ (carrier seed).vars) :
    (N x).length ≤ size seed := by
  obtain ⟨r,listed,b,inRow⟩ := CNF.mem_vars.mp used
  have atLit := length_le_encPair_left N B (x,b)
  have bits : (N x).length ≤ (C (carrier seed)).length :=
    atLit.trans ((length_le_encList_of_mem (encPair N B) inRow).trans
    (length_le_encList_of_mem R listed))
  exact bits.trans (by unfold size; omega)

private theorem row_bits {seed s : Board} {i : Nat} (bound : Bound seed i s) {e : AffineEquation Nat}
    (used : e ∈ s.1) : (F e).length ≤ rowBudget seed := by
  have each (x : Nat) (inRow : x ∈ e.vars) : (N x).length ≤ size seed :=
    name_bits (bound.labels (carrier_vars.mpr (.inr (XORSAT.mem_labels.mpr ⟨e,used,inRow⟩))))
  have names := (length_encList_le N e.vars each).trans (Nat.mul_le_mul_right _ (bound.width e used))
  change (K e.vars).length ≤ (size seed+4)*(2*size seed+1) at names
  rw [encAffineEquation_apply,length_encPair]
  change 2*(K e.vars).length+2 ≤ rowBudget seed
  unfold rowBudget
  omega

private theorem limit_bound (seed : Board) (i : Nat) (s : Board) (enough : i ≤ seed.2.length)
    (bound : Bound seed i s) : (M s).length ≤ limit seed := by
  have raw : (C s.2).length ≤ (C seed.2).length := length_encList_sublist R bound.raw
  have rc : seed.2.length ≤ (M seed).length :=
    (length_le_length_encList R _).trans (length_le_encPair_right G C seed)
  have ec : seed.1.length ≤ (M seed).length :=
    (length_le_length_encList F _).trans (length_le_encPair_left G C seed)
  have count : s.1.length ≤ 17*size seed := by have n := bound.count; unfold size; omega
  have eqSize : (G s.1).length ≤ (17*size seed)*(2*rowBudget seed+1) :=
    (length_encList_le F s.1 (fun _ used => row_bits bound used)).trans (Nat.mul_le_mul_right _ count)
  have right : (C seed.2).length ≤ (M seed).length := length_le_encPair_right G C seed
  rw [length_encPair]
  unfold limit
  have seedSize : (M seed).length ≤ size seed := by unfold size; omega
  omega

theorem close_poly : ComputableInPolyTime close M M := by
  have reps := (length_list R).comp (snd G C)
  have loop := (iterate_spec reps id' tick_poly Bound bound_start
    (fun _ _ _ _ h => bound_next h) limit_poly limit_bound).1
  exact loop.of_enc_eq (fun s => congrArg M (run_agrees _ _))

theorem solveBoard_poly : ComputableInPolyTime solveBoard M (encOption B) :=
  Affine.verdict_poly.comp close_poly

theorem solve_poly : ComputableInPolyTime solve C (encOption B) :=
  (optionElimWithInput (body := fun (_ : Formula) b => some b)
    (solveBoard_poly.comp ((const []).prod id')) Affine.solve_poly
    ((optionSome B).comp (snd C B))).of_enc_eq
    (fun f => by cases h : solveBoard ([],f) <;> simp [solve,h])

theorem localBoard_poly :
    ComputableInPolyTime (fun d : Board × Names => localBoard d.1 d.2) (encPair M K) M :=
  local_board_poly

theorem outsideBoard_poly :
    ComputableInPolyTime (fun d : Board × Names => outsideBoard d.1 d.2) (encPair M K) M :=
  outside_board_poly

theorem prepareArms_poly :
    ComputableInPolyTime (fun d : Job × List Names => prepare d.1 d.2) (encPair J Ks) Arms :=
  prepare_poly

theorem evalEquation_poly {α : Type} {enc : α ↪ List Bool} {a : α → Nat → Bool}
    (read : ComputableInPolyTime (fun p : α × Nat => a p.1 p.2) (encPair enc N) B) :
    ComputableInPolyTime (fun p : α × AffineEquation Nat => decide (p.2.Holds (a p.1))) (encPair enc F) B :=
  equation_eval_poly read

theorem phaseTable_poly :
    ComputableInPolyTime (fun d : (Pins × List Arm) × Bool => table d.1.1 d.1.2 d.2)
      (encPair Stack B) Ps :=
  table_poly

theorem renderEquations_poly :
    ComputableInPolyTime (fun d : Pins × List Spec => render d.1 d.2) (encPair E Specs) G :=
  render_poly

#print axioms normalize_poly
#print axioms carrier_poly
#print axioms inspect_poly
#print axioms step_poly
#print axioms close_poly
#print axioms solveBoard_poly
#print axioms solve_poly

end CanonicalResidual.NAE.LowOccurrence.NeutralWires.FourBoundary.Affine.Joint
