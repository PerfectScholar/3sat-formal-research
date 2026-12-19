import ResidualColourNeighbourhoodBoundaryNAEFourBoundaryAffineJointMixedSearch

namespace CanonicalResidual.NAE.LowOccurrence.NeutralWires.FourBoundary.Affine.Joint.Mixed

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime PhaseJoin
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)
open TwoTerminal (Names localRows_poly)
open Joint (Arm prepare table)

set_option maxRecDepth 22000
set_option maxHeartbeats 3000000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev L := encPair N B
private abbrev R := encClause N
private abbrev C := encCNF
private abbrev K := encList N
private abbrev Ks := encList K
private abbrev E3 := encPair N (encPair N N)
private abbrev E := encPair N E3
private abbrev P := encPair B (encPair B B)
private abbrev Ps := encList P
private abbrev Specs := encList (encPair P B)
private abbrev D := encPair P P
private abbrev Ds := encList D
private abbrev F := encAffineEquation N
private abbrev G := XORSAT.encoding
private abbrev M := encPair G C
private abbrev J := encPair M E
private abbrev O := encOption M
private abbrev Arms := encList (encPair M K)
private abbrev Stack := encPair E Arms

private theorem xor_poly {α : Type} {enc : α ↪ List Bool} {f g : α → Bool}
    (a : ComputableInPolyTime f enc B) (b : ComputableInPolyTime g enc B) :
    ComputableInPolyTime (fun x => f x ^^ g x) enc B := bool_xor.comp (a.prod b)

private theorem parity_poly : ComputableInPolyTime evenPhase P B := by
  let b := id' (encIn := P)
  exact bool_not.comp (xor_poly (xor_poly b.fst' b.snd'.fst') b.snd'.snd')

private theorem stars_poly : ComputableInPolyTime stars Ps (encOption Ds) := by
  let sample := fst Ps P
  let b := snd Ps P
  let missingCode := filterWithInput (test := fun (rel : List Phase) b => !rel.contains b)
    (const (encIn := Ps) (encOut := Ps) phases) (bool_not.comp (contains sample b))
  let ev := (filter parity_poly).comp missingCode
  let od := (filter (bool_not.comp parity_poly)).comp missingCode
  let groups := encPair Ps Ps
  let es := fst Ps Ps
  let os := snd Ps Ps
  let e := listHeadDWithInput es (const zeroForm)
  let o := listHeadDWithInput os (const zeroForm)
  let left := mapWithInput (f := fun (ctx : List Phase × List Phase) a => (a,ctx.2.headD zeroForm))
    ((listTail P).comp es) ((snd groups P).prod (o.comp (fst groups P)))
  let right := mapWithInput (f := fun (ctx : List Phase × List Phase) b => (ctx.1.headD zeroForm,b))
    ((listTail P).comp os) ((e.comp (fst groups P)).prod (snd groups P))
  let rows := cons' (e.prod o) (listAppend' left right)
  let empty := bool_or' ((listIsEmpty' P).comp es) ((listIsEmpty' P).comp os)
  let code := (empty.ite (const (encOut := encOption Ds) none) ((optionSome Ds).comp rows)).comp (ev.prod od)
  exact code.of_enc_eq (fun rel => by
    apply congrArg (encOption Ds)
    change stars rel = (if (evenMissing rel).isEmpty || (oddMissing rel).isEmpty then none else
      some (((evenMissing rel).headD zeroForm,(oddMissing rel).headD zeroForm) ::
        ((evenMissing rel).tail.map fun a => (a,(oddMissing rel).headD zeroForm)) ++
        ((oddMissing rel).tail.map fun b => ((evenMissing rel).headD zeroForm,b))))
    cases he : evenMissing rel <;> cases ho : oddMissing rel <;> simp [stars,he,ho])

private theorem edge_poly :
    ComputableInPolyTime (fun d : Pins × Edge => edgeRow d.1 d.2) (encPair E D) R := by
  let p := fst E D
  let ex := snd E D
  let a := ex.fst'
  let b := ex.snd'
  let d1 := xor_poly a.fst' b.fst'
  let d2 := xor_poly a.snd'.fst' b.snd'.fst'
  let d3 := xor_poly a.snd'.snd' b.snd'.snd'
  let second := bool_and' (bool_and' d1 (bool_not.comp d2)) (bool_not.comp d3)
  let third := bool_and' (bool_and' (bool_not.comp d1) d2) (bool_not.comp d3)
  let fourth := bool_and' (bool_and' (bool_not.comp d1) (bool_not.comp d2)) d3
  let x0 := p.fst'.prod (const (encOut := B) false)
  let x1 := p.snd'.fst'.prod a.fst'
  let x2 := p.snd'.snd'.fst'.prod a.snd'.fst'
  let x3 := p.snd'.snd'.snd'.prod a.snd'.snd'
  let nil := const (encIn := encPair E D) (encOut := R) []
  let code := second.ite (cons' x0 (cons' x2 (cons' x3 nil)))
    (third.ite (cons' x0 (cons' x1 (cons' x3 nil)))
      (fourth.ite (cons' x0 (cons' x1 (cons' x2 nil))) (cons' x1 (cons' x2 (cons' x3 nil)))))
  exact code.of_enc_eq (fun d => by
    rcases d with ⟨p,a,b⟩
    rcases a with ⟨a1,a2,a3⟩
    rcases b with ⟨b1,b2,b3⟩
    cases a1 <;> cases a2 <;> cases a3 <;> cases b1 <;> cases b2 <;> cases b3 <;> rfl)

theorem encodeProfile_poly :
    ComputableInPolyTime (fun d : Pins × List Phase => encode d.1 d.2) (encPair E Ps) O := by
  let input := encPair E Ps
  let starsCode := stars_poly.comp (snd E Ps)
  let es := snd input Ds
  let rendered := mapWithInput
    (f := fun (d : (Pins × List Phase) × List Edge) e => edgeRow d.1.1 e) es
    (edge_poly.comp ((fst (encPair input Ds) D).fst'.fst'.prod (snd (encPair input Ds) D)))
  let output : ComputableInPolyTime (fun d : (Pins × List Phase) × List Edge =>
      ([],renderEdges d.1.1 d.2)) (encPair input Ds) M :=
    ((const (encOut := G) []).prod rendered).of_enc_eq (fun _ => rfl)
  let raw := optionMapWithInput (f := fun d es => ([],renderEdges d.1 es)) starsCode output
  let affine : ComputableInPolyTime (fun d : (Pins × List Phase) × List Spec =>
      some (render d.1.1 d.2,[])) (encPair input Specs) O :=
    (optionSome M).comp
    ((Joint.renderEquations_poly.comp ((fst input Specs).fst'.prod (snd input Specs))).prod (const []))
  let code := optionElimWithInput (body := fun d specs => some (render d.1 specs,[])) (Affine.decode_poly.comp (snd E Ps)) raw affine
  exact code.of_enc_eq (fun d => by
    rcases d with ⟨p,rel⟩
    cases h : decode rel <;> simp [encode,h])

private theorem match_poly :
    ComputableInPolyTime (fun d : Pins × List Arm => matchProfile d.1 d.2) Stack O := by
  let low := Joint.phaseTable_poly.comp (id'.prod (const false))
  let high := Joint.phaseTable_poly.comp (id'.prod (const true))
  let p := fst E (encPair Ps Ps)
  let a := (snd E (encPair Ps Ps)).fst'
  let b := (snd E (encPair Ps Ps)).snd'
  let convert := (beq a b).ite (encodeProfile_poly.comp (p.prod a)) (const (encOut := O) none)
  exact (convert.comp ((fst E Arms).prod (low.prod high))).of_enc_eq (fun _ => by simp [matchProfile])

private theorem ordered_poly : ComputableInPolyTime ordered E B := by
  let more := snd N E3
  exact bool_and' (bool_and' (binary_lt' (fst N E3) more.fst') (binary_lt' more.fst' more.snd'.fst'))
    (binary_lt' more.snd'.fst' more.snd'.snd')

theorem acceptCode_poly :
    ComputableInPolyTime (fun d : (Job × Names) × Board => acceptCode d.1.1 d.1.2 d.2)
      (encPair (encPair J K) M) O := by
  let ctx := fst (encPair J K) M
  let next := snd (encPair J K) M
  let f := ctx.fst'.fst'
  let locals := localRows_poly.comp (f.snd'.prod ctx.snd')
  let out := Joint.outsideBoard_poly.comp (f.prod ctx.snd')
  let merged := (listAppend' out.fst' next.fst').prod (listAppend' out.snd' next.snd')
  let smaller := unary_lt' ((length_list R).comp next.snd') ((length_list R).comp locals)
  exact (smaller.ite ((optionSome M).comp merged) (const (encOut := O) none)).of_enc_eq
    (fun d => by simp [acceptCode,install,Function.comp_def])

theorem inspect_poly : ComputableInPolyTime inspect J O := by
  let query := (Joint.carrier_poly.comp (fst M E)).prod (snd M E)
  let selectedCode := FourBoundary.selected_poly.comp query
  let ns := (AutarkyProfile.dedup_poly N).comp (flatten N) |>.comp selectedCode
  let arms := Joint.prepareArms_poly.comp (id'.prod selectedCode)
  let data := encPair J K
  let ctx := fst J K
  let matched := (match_poly.comp ((snd M E).prod arms)).comp ctx
  let accept := optionElimWithInput (body := fun d next => acceptCode d.1 d.2 next) matched (const (encOut := O) none) acceptCode_poly
  let code := ((ordered_poly.comp ctx.snd').ite accept (const (encOut := O) none)).comp (id'.prod ns)
  exact code.of_enc_eq (fun j => by
    cases h : ordered j.2 <;> cases got : matchProfile j.2 (prepare j (selected (Joint.carrier j.1,j.2))) <;>
      simp [inspect,inspectChosen,h,got,Joint.qry,Function.comp_def,privateNames])

theorem step_poly : ComputableInPolyTime step M O := by
  have code : ComputableInPolyTime scan M O :=
    findSome_poly (offer := fun s p => inspect (s,p)) (quadruples_poly.comp (snd G C)) inspect_poly
  exact code.comp Joint.normalize_poly

private def size (s : Board) : Nat :=
  (M s).length + (C (Joint.carrier s)).length + (Joint.carrier s).vars.length

private def rowBudget (s : Board) : Nat := (size s+4)*(4*size s+5)+2

private def limit (s : Board) : Nat := (35*size s)*(2*rowBudget s+1)+1

private theorem size_poly : PolyBounded (fun s => (M s).length) size := by
  have core : PolyBounded (fun s : Board => (M s).length) (fun s => (M s).length) := PolyBounded.self
  have vars := ((length_list N).comp ((CNF.computableInPolyTime_vars N).comp Joint.carrier_poly)).polyBounded_length
  have varCount : PolyBounded (fun s : Board => (M s).length) (fun s => (Joint.carrier s).vars.length) := by
    simpa only [Function.comp_apply,encUnary_apply,List.length_replicate] using vars
  exact (core.add Joint.carrier_poly.polyBounded_length).add varCount

private theorem limit_poly : PolyBounded (fun s => (M s).length) limit := by
  have n := size_poly
  have stride := ((PolyBounded.const 4).mul n).add (PolyBounded.const 5)
  have row := ((n.add (PolyBounded.const 4)).mul stride).add (PolyBounded.const 2)
  exact (((PolyBounded.const 35).mul n).mul (((PolyBounded.const 2).mul row).add
    (PolyBounded.const 1))).add (PolyBounded.const 1)

private structure Bound (seed : Board) (i : Nat) (s : Board) : Prop where
  raw : s.2.length ≤ seed.2.length
  labels : (Joint.carrier s).vars ⊆ (Joint.carrier seed).vars
  count : s.1.length ≤ seed.1.length + 16*i
  width : ∀ e ∈ s.1, e.vars.length ≤ size seed + 4
  rawWidth : ∀ r ∈ s.2, r.length ≤ size seed + 4

private theorem bound_start (seed : Board) : Bound seed 0 seed := by
  refine ⟨le_rfl,List.Subset.refl _,by simp,fun e used => ?_,fun r used => ?_⟩
  · have part : (K e.vars).length ≤ (F e).length := by
      rw [encAffineEquation_apply,length_encPair]
      change (K e.vars).length ≤ 2*(K e.vars).length+1+(B e.rhs).length
      omega
    have cap : e.vars.length ≤ (M seed).length := (length_le_length_encList N e.vars).trans (part.trans
      ((length_le_encList_of_mem F used).trans (length_le_encPair_left G C seed)))
    unfold size
    omega
  · have cap : r.length ≤ (M seed).length := (length_le_length_encList L r).trans
      ((length_le_encList_of_mem R used).trans (length_le_encPair_right G C seed))
    unfold size
    omega

def StepBudget (s t : Board) : Prop :=
  t.2.length < s.2.length ∧ t.1.length ≤ s.1.length+16 ∧
    (∀ e ∈ t.1, e.vars.length ≤ max 4 (XORSAT.labels s.1).length ∧ e.vars ⊆ (Joint.carrier s).vars) ∧
    ∀ r ∈ t.2, (r ∈ s.2 ∨ r.length = 3) ∧ r.map Prod.fst ⊆ s.2.vars

private theorem bound_next {next : Board → Option Board}
    (budget : ∀ {s t}, next s = some t → StepBudget s t)
    {seed s : Board} {i : Nat} (prior : Bound seed i s) :
    Bound seed (i+1) ((next s).getD s) := by
  cases h : next s with
  | none =>
    have count : s.1.length ≤ seed.1.length + 16*(i+1) := by have n := prior.count; omega
    simpa only [h,Option.getD_none] using (show Bound seed (i+1) s from
      ⟨prior.raw,prior.labels,count,prior.width,prior.rawWidth⟩)
  | some t =>
    obtain ⟨less,count,each,raw⟩ := budget h
    have names : (Joint.carrier t).vars ⊆ (Joint.carrier seed).vars := by
      intro x used
      rcases Joint.carrier_vars.mp used with inRaw | inAffine
      · obtain ⟨r,used,sg,inRow⟩ := CNF.mem_vars.mp inRaw
        exact prior.labels (Joint.carrier_vars.mpr (.inl ((raw r used).2 (List.mem_map_of_mem inRow))))
      · obtain ⟨e,used,hx⟩ := XORSAT.mem_labels.mp inAffine
        exact prior.labels ((each e used).2 hx)
    have cards : (XORSAT.labels s.1).length ≤ (Joint.carrier seed).vars.length :=
      (XORSAT.nodup_labels _).length_le_of_subset (fun _ used => prior.labels (Joint.carrier_vars.mpr (.inr used)))
    have cap : max 4 (XORSAT.labels s.1).length ≤ size seed + 4 := by unfold size; omega
    have next : Bound seed (i+1) t := by
      refine ⟨less.le.trans prior.raw,names,by have n := prior.count; omega,fun e he => ((each e he).1).trans cap,?_⟩
      intro r used
      rcases (raw r used).1 with old | width
      · exact prior.rawWidth r old
      · omega
    simpa only [h,Option.getD_some] using next

private theorem name_bits {seed : Board} {x : Nat} (used : x ∈ (Joint.carrier seed).vars) :
    (N x).length ≤ size seed := by
  obtain ⟨r,listed,b,inRow⟩ := CNF.mem_vars.mp used
  have atLit := length_le_encPair_left N B (x,b)
  have bits : (N x).length ≤ (C (Joint.carrier seed)).length :=
    atLit.trans ((length_le_encList_of_mem L inRow).trans (length_le_encList_of_mem R listed))
  exact bits.trans (by unfold size; omega)

private theorem eq_bits {seed s : Board} {i : Nat} (bound : Bound seed i s) {e : AffineEquation Nat}
    (used : e ∈ s.1) : (F e).length ≤ rowBudget seed := by
  have each (x : Nat) (inRow : x ∈ e.vars) : (N x).length ≤ size seed :=
    name_bits (bound.labels (Joint.carrier_vars.mpr (.inr (XORSAT.mem_labels.mpr ⟨e,used,inRow⟩))))
  have names := (length_encList_le N e.vars each).trans (Nat.mul_le_mul_right _ (bound.width e used))
  change (K e.vars).length ≤ (size seed+4)*(2*size seed+1) at names
  have cover := Nat.mul_le_mul_left (size seed+4) (show 2*(2*size seed+1) ≤ 4*size seed+5 by omega)
  rw [encAffineEquation_apply,length_encPair]
  change 2*(K e.vars).length+2 ≤ rowBudget seed
  unfold rowBudget
  rw [Nat.mul_left_comm] at cover
  omega

private theorem raw_bits {seed s : Board} {i : Nat} (bound : Bound seed i s) {r : Row}
    (used : r ∈ s.2) : (R r).length ≤ rowBudget seed := by
  have each (l : Literal Nat) (inRow : l ∈ r) : (L l).length ≤ 2*size seed+2 := by
    obtain ⟨x,b⟩ := l
    have bits := name_bits (bound.labels (Joint.carrier_vars.mpr (.inl (CNF.mem_vars.mpr ⟨r,used,b,inRow⟩))))
    rw [length_encPair]
    change 2*(N x).length+1+1 ≤ 2*size seed+2
    omega
  have row := (length_encList_le L r each).trans (Nat.mul_le_mul_right _ (bound.rawWidth r used))
  change (R r).length ≤ (size seed+4)*(2*(2*size seed+2)+1) at row
  unfold rowBudget
  exact row.trans (by rw [show 2*(2*size seed+2)+1 = 4*size seed+5 by omega]; omega)

private theorem limit_bound (seed : Board) (i : Nat) (s : Board) (enough : i ≤ seed.2.length)
    (bound : Bound seed i s) : (M s).length ≤ limit seed := by
  have rc : seed.2.length ≤ (M seed).length :=
    (length_le_length_encList R _).trans (length_le_encPair_right G C seed)
  have ec : seed.1.length ≤ (M seed).length :=
    (length_le_length_encList F _).trans (length_le_encPair_left G C seed)
  have count : s.1.length ≤ 17*size seed := by have n := bound.count; unfold size; omega
  have rawCount : s.2.length ≤ size seed := by have m := bound.raw; unfold size; omega
  have eqSize : (G s.1).length ≤ (17*size seed)*(2*rowBudget seed+1) :=
    (length_encList_le F s.1 (fun _ used => eq_bits bound used)).trans (Nat.mul_le_mul_right _ count)
  have rawSize : (C s.2).length ≤ size seed*(2*rowBudget seed+1) :=
    (length_encList_le R s.2 (fun _ used => raw_bits bound used)).trans (Nat.mul_le_mul_right _ rawCount)
  rw [length_encPair]
  unfold limit
  have assoc : 2*((17*size seed)*(2*rowBudget seed+1))+size seed*(2*rowBudget seed+1) =
      (35*size seed)*(2*rowBudget seed+1) := by ring
  omega

theorem closeWith_poly {next : Board → Option Board} (code : ComputableInPolyTime next M O)
    (budget : ∀ {s t}, next s = some t → StepBudget s t) :
    ComputableInPolyTime (fun s => (fun t => (next t).getD t)^[s.2.length] s) M M := by
  have reps := (length_list R).comp (snd G C)
  have tickCode := optionGetDWithInput code id'
  exact (iterate_spec reps id' tickCode Bound bound_start
    (fun _ _ _ _ h => bound_next budget h) limit_poly limit_bound).1

theorem close_poly : ComputableInPolyTime close M M :=
  (closeWith_poly step_poly (fun h => step_bounds h)).of_enc_eq (fun s => congrArg M (run_agrees s.2.length s))

#print axioms inspect_poly
#print axioms step_poly
#print axioms close_poly

end CanonicalResidual.NAE.LowOccurrence.NeutralWires.FourBoundary.Affine.Joint.Mixed
