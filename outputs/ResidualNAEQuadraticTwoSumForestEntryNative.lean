import ResidualNAEQuadraticTwoSumForestRunNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.ClassCounts.TwoSum.Forest

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open TernaryProfile (Spin)
open Iteration (Feasible)

set_option maxHeartbeats 1300000
set_option maxRecDepth 17000
attribute [local irreducible] ComputableInPolyTime

private abbrev I := encIntBin
private abbrev W := Match.rowsCode
private abbrev L := Match.layoutCode
private abbrev Ks := Match.rosterCode
private abbrev F := frameCode
private abbrev Fs := encList F
private abbrev S := stackCode
private abbrev R := rootCode
private abbrev B := encBool
private abbrev O := encOption B
private abbrev P := programCode
private abbrev E := encEnergy
private abbrev Cfg := Layout × List Key × Program
private abbrev CfgCode := encPair L (encPair Ks P)

private theorem core_poly : ComputableInPolyTime (fun p : Layout × Coord => core p.1 p.2)
    (encPair L encCoord) I := by
  let cfg := (fst L encCoord).snd'
  let v := snd L encCoord
  let x := v.fst'
  let y := v.snd'
  let ax := intBin_mul' (intBin_mul' cfg.fst' x) x
  let by' := intBin_mul' (intBin_mul' cfg.snd'.fst' y) y
  let xy := intBin_add' (intBin_mul' x y) (intBin_mul' y x)
  exact intBin_add' (intBin_add' ax by') (intBin_mul' cfg.snd'.snd' xy)

private abbrev Query := (Layout × RootMenus) × Int
private abbrev QueryCode := encPair (encPair L R) I
private abbrev ReadCode := encPair QueryCode Chain.spinCode

private theorem scan_poly : ComputableInPolyTime (fun p : Query × Spin =>
    (read p.1.1.2 p.2).any fun o => decide (core p.1.1.1 o.1+o.2 ≤ p.1.2)) ReadCode B := by
  let env := fst QueryCode Chain.spinCode
  let rows := read_poly.comp (env.fst'.snd'.prod (snd QueryCode Chain.spinCode))
  let src := fst ReadCode encOffer
  let o := snd ReadCode encOffer
  let total := core_poly.comp (src.fst'.fst'.fst'.prod o.fst')
  let bound := intBin_le' (intBin_add' total o.snd') src.fst'.snd'
  exact anyWithInput (test := fun (p : Query × Spin) (o : Offer) =>
    decide (core p.1.1.1 o.1+o.2 ≤ p.1.2)) rows bound

private theorem reaches_poly : ComputableInPolyTime (fun p : Query => reaches p.1.1 p.1.2 p.2) QueryCode B :=
  anyWithInput (test := fun (p : Query) (s : Spin) => (read p.1.2 s).any
    (fun o => decide (core p.1.1 o.1+o.2 ≤ p.2))) (const (encOut := encList Chain.spinCode) alphabet) scan_poly

private abbrev Check := (Layout × List Key) × Int
private abbrev CheckCode := encPair (encPair L Ks) I
private abbrev FinishCode := encPair CheckCode S

private def close (p : Check) (xs : List Frame) : Option Bool := finish p.1.1 p.1.2 p.2 (some xs)

private theorem close_poly : ComputableInPolyTime (fun p : Check × List Frame => close p.1 p.2)
    (encPair CheckCode Fs) O := by
  let env := fst CheckCode Fs
  let st := snd CheckCode Fs
  let one := beq ((length_list F).comp st) (const (encOut := encUnary) 1)
  let first := listHeadDWithInput st (const (((0,0),[]),([],[],[])))
  let same := beq first.fst'.snd' env.fst'.snd'
  let next := reaches_poly.comp ((env.fst'.fst'.prod first.snd').prod env.snd')
  refine ((bool_and' one same).ite ((optionSome B).comp next) (const none)).of_enc_eq ?_
  intro p
  apply congrArg O
  rcases p with ⟨check,xs⟩
  match xs with
  | [] | _::_::_ => rfl
  | [c] => simp [close,finish]

private theorem finish_poly : ComputableInPolyTime (fun p : Check × Stack => finish p.1.1.1 p.1.1.2 p.1.2 p.2)
    FinishCode O := by
  refine (optionElimWithInput (body := fun (p : Check × Stack) xs => close p.1 xs)
    (snd CheckCode S) (const none) (close_poly.comp ((fst FinishCode Fs).fst'.prod (snd FinishCode Fs)))).of_enc_eq ?_
  intro p
  cases p.2 <;> rfl

private abbrev Request := (List Coupling × Cfg) × Int
private abbrev RequestCode := encPair (encPair W CfgCode) I

theorem solve_poly : ComputableInPolyTime (fun p : Request => solve p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 p.2)
    RequestCode O := by
  let env := fst (encPair W CfgCode) I
  let l := env.snd'.fst'
  let roster := env.snd'.snd'.fst'
  let prog := env.snd'.snd'.snd'
  let h := (l.prod roster).prod (snd (encPair W CfgCode) I)
  have req : ComputableInPolyTime (fun p : Request => ((p.1.1,p.1.2.1),p.1.2.2.2)) RequestCode sourceCode :=
    (env.fst'.prod l).prod prog
  let st := ComputableInPolyTime.comp (encMid := sourceCode) run_poly req
  exact finish_poly.comp (h.prod st)

def recognizeProgram (cfg : Cfg) (e : Energy) : Option Energy :=
  let c := Budget.normalize e
  if solve c.2 cfg.1 cfg.2.1 cfg.2.2 (-1) == some false then validateWith (fun _ _ => true) c cfg.2.1 else none

theorem recognize_program_exact {cfg : Cfg} {e q : Energy} (h : recognizeProgram cfg e = some q) :
    Feasible q ↔ Feasible e := by
  let c := Budget.normalize e
  let guard (es : List Coupling) (_ : List Key) : Bool := solve es cfg.1 cfg.2.1 cfg.2.2 (-1) == some false
  have asCheck : recognizeProgram cfg e = validateWith guard c cfg.2.1 := by
    change (if guard c.2 cfg.2.1 then validateWith (fun _ _ => true) c cfg.2.1 else none) = _
    by_cases valid : guard c.2 cfg.2.1 = true <;> simp [validateWith,valid]
  rw [asCheck] at h
  have exact := validate_with_exact (check := guard) (ps := cfg.2.1) (e := c) (q := q)
    (fun nd safe x => by
      have no := (solve_exact nd (beq_iff_eq.mp safe)).mpr
      by_contra bad
      exact Bool.false_ne_true (no ⟨x,by omega⟩))
    (Fixed.normalize_canonical e) h
  exact exact.trans (Budget.normalize_feasible e)

theorem recognize_program_poly : ComputableInPolyTime (fun p : Cfg × Energy => recognizeProgram p.1 p.2)
    (encPair CfgCode E) (encOption E) := by
  let cfg := fst CfgCode E
  let normalized := Recover.normalize_poly.comp (snd CfgCode E)
  let input := (normalized.snd'.prod cfg).prod (const (encOut := I) (-1))
  let safe := beq (solve_poly.comp input) (const (encOut := O) (some false))
  have contract := validate_with_poly (check := fun _ _ => true)
    (const (encIn := encPair W Ks) (encOut := B) true)
  exact (safe.ite (contract.comp (normalized.prod cfg.snd'.fst')) (const none)).of_enc_eq (fun _ => rfl)

#print axioms solve_poly
#print axioms recognize_program_exact
#print axioms recognize_program_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.ClassCounts.TwoSum.Forest
