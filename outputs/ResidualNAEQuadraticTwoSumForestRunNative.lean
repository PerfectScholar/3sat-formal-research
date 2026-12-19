import ResidualNAEQuadraticTwoSumForestStorage

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.ClassCounts.TwoSum.Forest

open Cslib Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 1300000
set_option maxRecDepth 17000
attribute [local irreducible] ComputableInPolyTime

private abbrev W := Match.rowsCode
private abbrev L := Match.layoutCode
private abbrev K := Match.keyCode
private abbrev Ks := Match.rosterCode
private abbrev I := encIntBin
private abbrev X := Config
private abbrev H := configCode
private abbrev F := frameCode
private abbrev Fs := encList frameCode
private abbrev S := stackCode
private abbrev End := Key × List Key
private abbrev EndCode := encPair K Ks
private abbrev Base := List Coupling × Layout
private abbrev BaseCode := encPair W L

private theorem price_poly : ComputableInPolyTime (fun p : Base × Key => price p.1.1 p.1.2 p.2)
    (encPair BaseCode K) I := by
  let d := fst BaseCode K
  let p := snd BaseCode K
  let w := lock_poly.comp (d.fst'.prod p)
  let r := Cycle.rate_poly.comp (d.snd'.prod (p.prod p))
  exact (intBin_sub' (intBin_mul' (const (-2)) w) r).of_enc_eq (fun _ => rfl)

private theorem bond_poly : ComputableInPolyTime (fun p : Base × (Key × Key) =>
    Chain.edgeCorrection p.1.1 p.1.2 p.2.1 p.2.2) (encPair BaseCode (encPair K K)) I := by
  let env := fst BaseCode (encPair K K)
  let pq := snd BaseCode (encPair K K)
  let w := Match.bias_read_poly.comp (env.fst'.prod pq)
  let r := Cycle.rate_poly.comp (env.snd'.prod pq)
  exact intBin_mul' (const 2) (intBin_sub' w r)

private theorem atom_poly : ComputableInPolyTime (fun p : X × Key => atom p.1 p.2) (encPair H K) F := by
  let d := fst H K
  let p := snd H K
  let name := p.prod (cons' p (const []))
  let v := price_poly.comp (d.fst'.prod p)
  have req : ComputableInPolyTime (fun p : X × Key =>
    ((p.1.1.2,p.2),price p.1.1.1 p.1.1.2 p.2)) (encPair H K) (encPair (encPair L K) I) :=
    (d.fst'.snd'.prod p).prod v
  exact name.prod (ComputableInPolyTime.comp (encMid := encPair (encPair L K) I) initial_poly req)

private abbrev CrossInput := Base × (End × End)
private abbrev CrossCode := encPair BaseCode (encPair EndCode EndCode)
private abbrev CrossSite := CrossInput × Key
private abbrev CrossSiteCode := encPair CrossCode K

private theorem cross_site_poly : ComputableInPolyTime (fun p : CrossSite × Key =>
    ((p.1.2 == p.1.1.2.1.1) && (p.2 == p.1.1.2.2.1)) ||
      bias p.1.1.1.1 p.1.2 p.2 == rate p.1.1.1.2 p.1.2 p.2)
    (encPair CrossSiteCode K) encBool := by
  let env := fst CrossSiteCode K
  let cfg := env.fst'.fst'
  let p := env.snd'
  let q := snd CrossSiteCode K
  let roots := env.fst'.snd'
  let repr := bool_and' (beq p roots.fst'.fst') (beq q roots.snd'.fst')
  let w := Match.bias_read_poly.comp (cfg.fst'.prod (p.prod q))
  let r := Cycle.rate_poly.comp (cfg.snd'.prod (p.prod q))
  exact bool_or' repr (beq w r)

private theorem apart_poly : ComputableInPolyTime (fun p : CrossInput => apart p.1.1 p.1.2 p.2.1 p.2.2)
    CrossCode encBool := by
  let right := (fst CrossCode K).snd'.snd'.snd'
  have checks := allWithInput (test := fun (p : CrossSite) (q : Key) =>
    ((p.2 == p.1.2.1.1) && (q == p.1.2.2.1)) || bias p.1.1.1 p.2 q == rate p.1.1.2 p.2 q)
    right cross_site_poly
  exact allWithInput (test := fun (p : CrossInput) (q : Key) =>
    p.2.2.2.all (fun r => ((q == p.2.1.1) && (r == p.2.2.1)) || bias p.1.1 q r == rate p.1.2 q r))
    (snd BaseCode (encPair EndCode EndCode)).fst'.snd' checks

private abbrev Join := Config × (Frame × Frame)
private abbrev JoinCode := encPair H (encPair F F)
private abbrev FuseCode := encPair (encPair encCoords I) (encPair rootCode rootCode)

private theorem weld_poly : ComputableInPolyTime (fun p : Join => weld p.1 p.2.1 p.2.2) JoinCode F := by
  let c := fst H (encPair F F)
  let a := (snd H (encPair F F)).fst'
  let b := (snd H (encPair F F)).snd'
  let endpoints := a.fst'.fst'.prod b.fst'.fst'
  let w := bond_poly.comp (c.fst'.prod endpoints)
  have roster : ComputableInPolyTime (fun p : Join => (p.2.1.1.1,p.2.1.1.2++p.2.2.1.2)) JoinCode EndCode :=
    a.fst'.fst'.prod (listAppend' a.fst'.snd' b.fst'.snd')
  have args : ComputableInPolyTime (fun p : Join =>
    ((p.1.2,Chain.edgeCorrection p.1.1.1 p.1.1.2 p.2.1.1.1 p.2.2.1.1),(p.2.1.2,p.2.2.2)))
    JoinCode FuseCode :=
    (c.snd'.prod w).prod (a.snd'.prod b.snd')
  have menus : ComputableInPolyTime (fun p : Join =>
    fuse p.1.2 (Chain.edgeCorrection p.1.1.1 p.1.1.2 p.2.1.1.1 p.2.2.1.1) p.2.1.2 p.2.2.2)
    JoinCode rootCode :=
    (ComputableInPolyTime.comp (encMid := FuseCode) fuse_poly args).of_enc_eq (fun _ => rfl)
  exact (roster.prod menus).of_enc_eq (fun _ => rfl)

private def blank : Frame := (((0,0),[]),([],[],[]))

private theorem collapse_poly : ComputableInPolyTime (fun p : X × List Frame => collapse p.1 p.2)
    (encPair H Fs) S := by
  let c := fst H Fs
  let st := snd H Fs
  let right := listHeadDWithInput st (const blank)
  let tail := (listTail F).comp st
  let left := listHeadDWithInput tail (const blank)
  let rest := (listTail F).comp tail
  let enough := unary_le' (const 2) ((length_list F).comp st)
  let test := apart_poly.comp (c.fst'.prod (left.fst'.prod right.fst'))
  let merged := weld_poly.comp (c.prod (left.prod right))
  have go := (bool_and' enough test).ite ((optionSome Fs).comp (cons' merged rest)) (const none)
  refine go.of_enc_eq ?_
  intro p
  apply congrArg S
  rcases p with ⟨cfg,st⟩
  match st with
  | [] | [_] => rfl
  | b::a::st => simp [collapse]

private theorem from_stack_poly : ComputableInPolyTime (fun p : (X × Option Key) × List Frame =>
    p.1.2.elim (collapse p.1.1 p.2) (fun k => some (atom p.1.1 k::p.2))) (encPair (encPair H commandCode) Fs) S := by
  let T := encPair (encPair H commandCode) Fs
  let env := fst (encPair H commandCode) Fs
  let st := snd (encPair H commandCode) Fs
  let cfg := env.fst'
  let merged := collapse_poly.comp (cfg.prod st)
  let root := (fst T K).fst'.fst'.prod (snd T K)
  let fresh := atom_poly.comp root
  let pushed := (optionSome Fs).comp (cons' fresh (fst T K).snd')
  exact optionElimWithInput (body := fun (p : (X × Option Key) × List Frame) (k : Key) =>
    some (atom p.1.1 k::p.2)) env.snd' merged pushed

theorem advance_poly : ComputableInPolyTime (fun p : (X × Stack) × Option Key => advance p.1.1 p.1.2 p.2)
    (encPair (encPair H S) commandCode) S := by
  let T := encPair (encPair H S) commandCode
  let state := (fst (encPair H S) commandCode).snd'
  let env := fst T Fs
  have args := (env.fst'.fst'.prod env.snd').prod (snd T Fs)
  refine (optionElimWithInput (body := fun (p : (X × Stack) × Option Key) st =>
    p.2.elim (collapse p.1.1 st) (fun k => some (atom p.1.1 k::st))) state (const none)
    (from_stack_poly.comp args)).of_enc_eq ?_
  intro p
  cases p.1.2 <;> rfl

private abbrev Source := Base × Program

private theorem cap_poly : PolyBounded (fun p : Source => (sourceCode p).length)
    (fun p => storageCap (sourceCode p).length) := by
  let n : PolyBounded (fun p : Source => (sourceCode p).length) (fun p => (sourceCode p).length) := PolyBounded.self
  let span := ((PolyBounded.const 2).mul n).add (.const 1)
  let coord := ((PolyBounded.const 3).mul n).add (.const 7)
  let offer := (((PolyBounded.const 2).mul coord).add (.const 1)).add
    (((PolyBounded.const 2).mul n).add (.const 6))
  let menu := (span.pow 2).mul (((PolyBounded.const 2).mul offer).add (.const 1))
  let frame := (((PolyBounded.const 2).mul (span.add (n.mul span))).add (.const 1)).add
    (((PolyBounded.const 5).mul menu).add (.const 2))
  exact (PolyBounded.const 1).add (n.mul (((PolyBounded.const 2).mul frame).add (.const 1)))

private def setup (p : Source) : Config := (p.1,TwoSum.grid p.2.length)

private theorem setup_poly : ComputableInPolyTime setup sourceCode H := by
  let pg := snd BaseCode programCode
  have rows : ComputableInPolyTime (fun p : Source => TwoSum.grid p.2.length) sourceCode encCoords :=
    grid_poly.comp ((length_list commandCode).comp pg)
  exact ((fst BaseCode programCode).prod rows).of_enc_eq (fun _ => rfl)

private theorem prefix_space (p : Source) (i : Nat) (_ : i ≤ p.2.length) :
    (S ((p.2.take i).foldl (advance (setup p)) (some []))).length ≤ storageCap (sourceCode p).length := by
  have pref := List.take_prefix i p.2
  exact run_storage p.1.1 p.1.2 p.2 (p.2.take i) pref.subset pref.length_le

theorem run_poly : ComputableInPolyTime (fun p : Source => run (p.1,grid p.2.length) p.2) sourceCode S := by
  have machine := foldlWith (encIn := sourceCode) (encA := commandCode) (encL := programCode)
    (encP := H) (encB := S) (par := setup) (list := Prod.snd) (init := fun _ => some []) (step := advance)
    setup_poly (snd BaseCode programCode) (const (some [])) advance_poly cap_poly prefix_space
  exact machine.of_enc_eq (fun _ => rfl)

#print axioms advance_poly
#print axioms run_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.ClassCounts.TwoSum.Forest
