import ResidualColourNeighbourhoodBoundaryNAEFourBoundarySchedule

namespace CanonicalResidual.NAE.LowOccurrence.NeutralWires.FourBoundary

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)
open CanonicalResidual.NAE.LowOccurrence.NeutralWires.LinearWires
open TwoTerminal (Names localRows_poly)
open TwoTerminal.SignedIncidence.Components (discover_poly)
open SameScopeTrim (value_poly)
open ClosedComponentSqueeze (assignments_poly)

set_option maxRecDepth 21000
set_option maxHeartbeats 1400000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev R := encClause N
private abbrev C := encCNF
private abbrev K := encList N
private abbrev Ks := encList K
private abbrev W := encList B
private abbrev E2 := encPair N N
private abbrev E3 := encPair N E2
private abbrev E := encPair N E3
private abbrev Q := encPair C E
private abbrev S := encPair Q K
private abbrev D := encPair S W
private abbrev F := encPair Q Ks
private abbrev O := encOption C

private theorem hidden_poly : ComputableInPolyTime hidden Q (encPair C K) := by
  let f := fst C E
  let p := (fst Q N).snd'
  let v := snd Q N
  let out0 := bool_not.comp (beq v p.fst')
  let out1 := bool_not.comp (beq v p.snd'.fst')
  let out2 := bool_not.comp (beq v p.snd'.snd'.fst')
  let out3 := bool_not.comp (beq v p.snd'.snd'.snd')
  have away : ComputableInPolyTime (fun t : Query × Nat => !(pinNames t.1.2).contains t.2)
      (encPair Q N) B :=
    (bool_and' (bool_and' out0 out1) (bool_and' out2 out3)).of_enc_eq (fun t => by
      simp [pinNames,Bool.not_or,Bool.beq_eq_decide_eq,Bool.and_assoc])
  exact f.prod (filterWithInput ((CNF.computableInPolyTime_distinctVars N).comp f) away)

theorem selected_poly : ComputableInPolyTime selected Q Ks := by
  have check : ComputableInPolyTime OneBoundary.fits K B := unary_le' (length_list N) (const 8)
  exact (filter check).comp (discover_poly.comp hidden_poly)

private theorem word_poly (b : Phase) :
    ComputableInPolyTime (fun d : (Query × Names) × List Bool => wordAccepts d.1.1 d.1.2 b d.2) D B := by
  let env := fst D N
  let v := snd D N
  let p := env.fst'.fst'.snd'
  let ordinary := value_poly.comp ((env.fst'.snd'.prod env.snd').prod v)
  let read := (beq v p.fst').ite (const false)
    ((beq v p.snd'.fst').ite (const b.1)
      ((beq v p.snd'.snd'.fst').ite (const b.2.1) ((beq v p.snd'.snd'.snd').ite (const b.2.2) ordinary)))
  let q := fst S W
  let rows := localRows_poly.comp (q.fst'.fst'.prod q.snd')
  have pos := CNF.computableInPolyTime_eval
    (σ := fun d : (Query × Names) × List Bool => assignment d.1.1.2 d.1.2 b d.2) rows read
  have neg := CNF.computableInPolyTime_eval
    (σ := fun d : (Query × Names) × List Bool => fun x => !(assignment d.1.1.2 d.1.2 b d.2 x))
    rows (bool_not.comp read)
  exact bool_and' pos neg

theorem arm_accepts_poly (b : Phase) :
    ComputableInPolyTime (fun p : Query × Names => armAccepts p.1 p.2 b) S B :=
  anyWithInput ((assignments_poly 8).comp (snd Q K)) (word_poly b)

private theorem permits_poly (b : Phase) :
    ComputableInPolyTime (fun p : Query × List Names => permits p.1 p.2 b) F B := by
  let ctx := fst F K
  exact allWithInput (test := fun (p : Query × List Names) s => armAccepts p.1 s b)
    (snd Q Ks) ((arm_accepts_poly b).comp (ctx.fst'.prod (snd F K)))

theorem profile_poly : ComputableInPolyTime (fun p : Query × List Names => profile p.1 p.2) F W := by
  exact cons' (permits_poly (false,false,false))
    (cons' (permits_poly (false,false,true))
    (cons' (permits_poly (false,true,false))
    (cons' (permits_poly (false,true,true))
    (cons' (permits_poly (true,false,false))
    (cons' (permits_poly (true,false,true))
    (cons' (permits_poly (true,true,false))
    (cons' (permits_poly (true,true,true)) (const []))))))))

private theorem pins_poly : ComputableInPolyTime pinNames E K := by
  let more := snd N E3
  exact cons' (fst N E3) (cons' more.fst' (cons' more.snd'.fst' (cons' more.snd'.snd' (const []))))

private theorem private_poly : ComputableInPolyTime privateNames Ks K :=
  (CanonicalResidual.AutarkyProfile.dedup_poly N).comp (flatten N)

private theorem ordered_poly : ComputableInPolyTime ordered E B := by
  let more := snd N E3
  exact bool_and' (bool_and' (binary_lt' (fst N E3) more.fst') (binary_lt' more.fst' more.snd'.fst'))
    (binary_lt' more.snd'.fst' more.snd'.snd')

private theorem funded_poly :
    ComputableInPolyTime (fun p : Formula × Names => funded p.1 p.2) (encPair C K) B := by
  let f := fst C K
  let xs := snd C K
  let body := localRows_poly.comp (f.prod xs)
  let ns := (length_list N).comp xs
  let rs := CNF.computableInPolyTime_length body
  let ls := CNF.computableInPolyTime_vars_length body
  exact bool_and' (bool_and' (unary_le' (const 3) ns) (unary_le' (const 8) rs)) (unary_le' (const 24) ls)

private theorem finish_poly :
    ComputableInPolyTime (fun d : (Query × Names) × List Bool => finish d.1.1 d.1.2 d.2)
      (encPair S W) O := by
  let ctx := fst S W
  let q := ctx.fst'
  let xs := ctx.snd'
  let seen := snd S W
  let labels := listAppend' (pins_poly.comp q.snd') (listTakeWithInput xs (const (encOut := encUnary) 2))
  let emit := (optionSome C).comp (rewrite_poly.comp (q.fst'.prod (xs.prod labels)))
  have code := (beq seen (const emptyMask)).ite (const (some [[]]))
    ((beq seen (const evenMask)).ite emit (const none))
  exact code.of_enc_eq (fun _ => by simp [finish])

theorem inspect_poly : ComputableInPolyTime inspect Q O := by
  let q := fst Q Ks
  let ns := snd Q Ks
  let xs := private_poly.comp ns
  let ready := bool_and' (ordered_poly.comp q.snd') (funded_poly.comp (q.fst'.prod xs))
  let result := finish_poly.comp ((q.prod xs).prod profile_poly)
  have code := (ready.ite result (const none)).comp (id'.prod selected_poly)
  exact code.of_enc_eq (fun _ => rfl)

private theorem extensions_poly :
    ComputableInPolyTime (fun d : Formula × ThreeBoundary.Pins => extensions d.1 d.2) (encPair C E3) (encList E) := by
  let ctx := fst (encPair C E3) N
  let w := snd (encPair C E3) N
  let p := ctx.snd'
  let later := binary_lt' p.snd'.snd' w
  let names := (CNF.computableInPolyTime_distinctVars N).comp (fst C E3)
  let added := p.fst'.prod (p.snd'.fst'.prod (p.snd'.snd'.prod w))
  exact mapWithInput (filterWithInput names later) added

theorem quadruples_poly : ComputableInPolyTime quadruples C (encList E) :=
  flatMapWithInput (f := fun f p => extensions f p) ThreeBoundary.triples_poly extensions_poly

theorem peel_poly : ComputableInPolyTime peel C O :=
  findSome_poly (offer := fun f p => inspect (f,p)) quadruples_poly inspect_poly

theorem advance_poly : ComputableInPolyTime advance C O := by
  have out := optionElimWithInput (body := fun (_ : Formula) g => some g) ThreeBoundary.advance_poly
    peel_poly ((optionSome C).comp (snd C C))
  exact out.of_enc_eq (fun f => by cases hit : ThreeBoundary.advance f <;> simp [advance,hit])

private theorem step_poly : ComputableInPolyTime step C C := by
  have code := optionElimWithInput (body := fun (_ : Formula) g => g) advance_poly id' (snd C C)
  exact code.of_enc_eq (fun f => by cases result : advance f <;> simp [step,result])

private theorem measure_poly : ComputableInPolyTime ParityClosure.measure C encUnary := by
  have size := (length_list N).comp (CNF.computableInPolyTime_distinctVars N)
  exact (unary_add' (length_list R) size).of_enc_eq (fun f => by
    change encUnary (f.length + CNF.numVars f) = encUnary (f.length + (CNF.distinctVars f).length)
    rw [CNF.length_distinctVars])

theorem close_poly : ComputableInPolyTime close C C := by
  have n : PolyBounded (fun (f : Formula) => (C f).length) (fun f => (C f).length) := PolyBounded.self
  have cap : PolyBounded (fun (f : Formula) => (C f).length) FanoBoundary.storage :=
    n.add (((PolyBounded.const 2).mul (((PolyBounded.const 4).mul n).add (PolyBounded.const 5))).mul n)
  have loop := iterateWith (step := fun (_ : Formula) g => step g) (id' (encIn := C))
    measure_poly id' (step_poly.comp (snd C C)) cap (fun f k _ => rounds_storage f k)
  exact loop.of_enc_eq (fun f => congrArg C (run_agrees (ParityClosure.measure f) f))

def solve (f : Formula) : Option Bool :=
  (FanoContract.solve (close f)).orElse (fun _ => ThreeBoundary.solve f)

theorem solve_exact {f : Formula} {b : Bool} (out : solve f = some b) : b = true ↔ f.NAESatisfiable := by
  cases result : FanoContract.solve (close f) with
  | none => exact ThreeBoundary.solve_exact (by simpa [solve,result] using out)
  | some a => exact (FanoContract.solve_exact
      (result.trans (by simpa [solve,result] using out))).trans (close_sat f)

theorem solves_prior {f : Formula} {b : Bool} (out : ThreeBoundary.solve f = some b) : solve f = some b := by
  cases result : FanoContract.solve (close f) with
  | none => simpa [solve,result] using out
  | some a =>
    have same : (a = true) ↔ b = true :=
      ((FanoContract.solve_exact result).trans (close_sat f)).trans (ThreeBoundary.solve_exact out).symm
    cases a <;> cases b <;> simp_all [solve]

theorem solve_poly : ComputableInPolyTime solve C (encOption B) :=
  (optionElimWithInput (body := fun (_ : Formula) b => some b) (FanoContract.solve_poly.comp close_poly)
    ThreeBoundary.solve_poly ((optionSome B).comp (snd C B))).of_enc_eq
    (fun f => by cases h : FanoContract.solve (close f) <;> simp [solve,h])

#print axioms selected_poly
#print axioms arm_accepts_poly
#print axioms profile_poly
#print axioms inspect_poly
#print axioms quadruples_poly
#print axioms close_poly
#print axioms solve_exact
#print axioms solves_prior
#print axioms solve_poly

end CanonicalResidual.NAE.LowOccurrence.NeutralWires.FourBoundary
