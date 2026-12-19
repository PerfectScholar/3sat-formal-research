import ResidualPrivateLinkCommonBoundary
import ResidualPrivateLinkRepackNative

namespace CanonicalResidual.PrivateLinkComponents.Projection.CommonBoundary

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open BooleanWitnessAlgebra.Conditional.Syndrome
open CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.BinaryTrim.RelPivot.Projected.SignedQuotient.FactoredPhase.Regions.DenseObstruction.AutarkyEntry.LocalRelations.AffineFeedback
open BatchPacking (demand_poly pack_poly)

set_option maxHeartbeats 1550000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev U := encUnary
private abbrev B := encBool
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev Ns := encList N
private abbrev K := encPair L L
private abbrev Ks := encList K
private abbrev F := encPair C K
private abbrev H := encPair U Ns
private abbrev Q := encPair H C
private abbrev T := encPair Q K
private abbrev O := encOption B

private theorem normalize_poly : ComputableInPolyTime normalize C C :=
  map (AutarkyProfile.dedup_poly L)

private theorem released_poly :
    ComputableInPolyTime (fun p : CNF Nat × CNF Nat => released p.1 p.2) (encPair C C) Ns := by
  let args := fst (encPair C C) N
  let gone := CNF.computableInPolyTime_distinctVars N
  let stillHere := contains (gone.comp args.snd') (snd (encPair C C) N)
  exact filterWithInput (gone.comp (fst C C)) (bool_not.comp stillHere)

theorem snapshot_poly : ComputableInPolyTime snapshot C Q := by
  let visible := normalize_poly.comp Saturation.close_poly
  exact ((length_list R).prod (released_poly.comp (id'.prod visible))).prod visible

theorem pairRow_poly : ComputableInPolyTime pairRow K R :=
  cons' (fst L L) (cons' (snd L L) (const []))

private theorem covers_poly :
    ComputableInPolyTime (fun p : Key × Clause Nat => covers p.1 p.2) (encPair K R) B := by
  let row := snd K R
  let key := fst K R
  let wide := unary_le' (const 4) ((length_list L).comp row)
  exact bool_and' wide (bool_and' (contains row key.fst') (contains row key.snd'))

theorem group_poly :
    ComputableInPolyTime (fun p : CNF Nat × Key => group p.1 p.2) F C := by
  let ctx := fst F R
  exact filterWithInput (fst C K) (covers_poly.comp (ctx.snd'.prod (snd F R)))

theorem others_poly :
    ComputableInPolyTime (fun p : CNF Nat × Key => others p.1 p.2) F C := by
  let ctx := fst F R
  exact filterWithInput (fst C K) (bool_not.comp (covers_poly.comp (ctx.snd'.prod (snd F R))))

theorem remove_poly :
    ComputableInPolyTime (fun p : Key × Clause Nat => remove p.1 p.2) (encPair K R) R := by
  let I := encPair K R
  let tags := (fst I L).fst'
  let lit := snd I L
  let left := bool_not.comp (beq lit tags.fst')
  let right := bool_not.comp (beq lit tags.snd')
  exact filterWithInput (snd K R) (bool_and' left right)

private theorem factored_poly :
    ComputableInPolyTime (fun p : Nat × (CNF Nat × Key) => factored p.1 p.2.1 p.2.2) (encPair N F) C := by
  let I := encPair N F
  let data := snd N F
  let head := pairRow_poly.comp data.snd'
  let groupRows := group_poly.comp data
  let cut (p : Nat × (CNF Nat × Key)) (r : Clause Nat) := remove p.2.2 r
  let tailRows := mapWithInput (f := cut) groupRows
    (remove_poly.comp ((fst I R).snd'.snd'.prod (snd I R)))
  let collect := ((fst N F).prod head).prod tailRows
  exact listAppend' (others_poly.comp data) (SharedChoice.commonEncode_poly.comp collect)

private theorem pairs_poly :
    ComputableInPolyTime (fun ls : Clause Nat => ls.flatMap (fun l => ls.map (Prod.mk l))) R Ks := by
  let more := mapWithInput (f := fun (p : Clause Nat × Lit) (r : Lit) => (p.2,r)) (fst R L)
    ((fst (encPair R L) L).snd'.prod (snd (encPair R L) L))
  exact flatMapWithInput (f := fun xs l => xs.map (Prod.mk l)) id' more

theorem keys_poly : ComputableInPolyTime keys C Ks :=
  pairs_poly.comp ((AutarkyProfile.dedup_poly L).comp (flatten L))

theorem good_poly : ComputableInPolyTime (fun p : Snapshot × Key => good p.1 p.2) T B := by
  let ctx := fst Q K
  let k := snd Q K
  let q := ctx.snd'
  let pool := ctx.fst'.snd'
  let old := ctx.fst'.fst'
  let m := (length_list R).comp (group_poly.comp (q.prod k))
  let d := demand_poly.comp q
  let apart := bool_not.comp (beq k.fst'.fst' k.snd'.fst')
  let has := bool_not.comp ((listIsEmpty' N).comp pool)
  let many := unary_le' (const 2) m
  let available := unary_le' (unary_add' d (const 1)) (unary_add' ((length_list N).comp pool) m)
  let total := unary_add' (unary_add' ((length_list R).comp q) d) (const 1)
  let smaller := unary_lt' total (unary_add' old m)
  exact bool_and' (bool_and' (bool_and' (bool_and' apart has) many) available) smaller

theorem choose_poly : ComputableInPolyTime choose Q (encOption K) :=
  findWithInput (test := good) (keys_poly.comp (snd H C)) good_poly

theorem emit_poly : ComputableInPolyTime (fun p : Snapshot × Key => emit p.1 p.2) T C := by
  let data := fst Q K
  let pool := data.fst'.snd'
  let x := (headD (encA := N) (encL := Ns) 0).comp pool
  let remain := (listTail N).comp pool
  let formula := factored_poly.comp (x.prod (data.snd'.prod (snd Q K)))
  exact pack_poly.comp (remain.prod formula)

attribute [local irreducible] choose snapshot emit in
theorem offer_poly : ComputableInPolyTime offer C (encOption C) := by
  let sel := choose_poly.comp snapshot_poly
  let build := emit_poly.comp ((snapshot_poly.comp (fst C K)).prod (snd C K))
  have machine := optionElimWithInput (body := fun f k => some (emit (snapshot f) k))
    sel (const none) ((optionSome C).comp build)
  exact machine.of_enc_eq (fun f => by
    dsimp only [offer,Function.comp_apply]
    cases choose (snapshot f) <;> rfl)

def attempt (f : CNF Nat) : Option Bool := (offer f).bind ShortResolution.attemptCNF

theorem attempt_exact {f : CNF Nat} {b : Bool} (hit : attempt f = some b) :
    b = true ↔ f.Satisfiable := by
  cases h : offer f with
  | none => simp [attempt,h] at hit
  | some g =>
    have out : ShortResolution.attemptCNF g = some b := by simpa [attempt,h] using hit
    exact (ShortResolution.attemptCNF_sound out).trans (offer_spec h).1

attribute [local irreducible] offer ShortResolution.attemptCNF in
private theorem attempt_poly : ComputableInPolyTime attempt C O := by
  have checked : ComputableInPolyTime ShortResolution.attemptCNF C O := ShortResolution.attemptCNF_poly
  have machine := optionElimWithInput (body := fun (_ : CNF Nat) g => ShortResolution.attemptCNF g)
    offer_poly (const none) (checked.comp (snd C C))
  exact machine.of_enc_eq (fun f => by unfold attempt; cases offer f <;> rfl)

def solve (f : CNF Nat) : Option Bool := (Repack.solve f).orElse (fun _ => attempt f)

theorem solve_retains {f : CNF Nat} {b : Bool} (old : Repack.solve f = some b) : solve f = some b := by
  simp [solve,old]

theorem solve_exact {f : CNF Nat} {b : Bool} (out : solve f = some b) :
    b = true ↔ f.Satisfiable := by
  cases old : Repack.solve f with
  | none => exact attempt_exact (by simpa [solve,old] using out)
  | some a => exact Repack.solve_exact (by simpa [solve,old] using out)

attribute [local irreducible] Repack.solve attempt in
theorem solve_poly : ComputableInPolyTime solve C O := by
  let machine := optionElimWithInput (body := fun (_ : CNF Nat) b => some b)
    Repack.solve_poly attempt_poly ((optionSome B).comp (snd C B))
  exact machine.of_enc_eq (fun f => by cases h : Repack.solve f <;> simp [solve,h])

#print axioms snapshot_poly
#print axioms good_poly
#print axioms offer_poly
#print axioms solve_retains
#print axioms solve_exact
#print axioms solve_poly

end CanonicalResidual.PrivateLinkComponents.Projection.CommonBoundary
