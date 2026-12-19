import ResidualColourNeighbourhoodBoundaryNAEThreeBoundarySchedule

namespace CanonicalResidual.NAE.LowOccurrence.NeutralWires.ThreeBoundary

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)
open CanonicalResidual.NAE.LowOccurrence.NeutralWires.LinearWires
open TwoTerminal (Names localRows_poly outsideRows_poly)
open TwoTerminal.SignedIncidence.Components (discover_poly)
open SameScopeTrim (value_poly)
open ClosedComponentSqueeze (assignments_poly)

set_option maxRecDepth 19800
set_option maxHeartbeats 7000000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev R := encClause N
private abbrev C := encCNF
private abbrev K := encList N
private abbrev Ks := encList K
private abbrev W := encList B
private abbrev E2 := encPair N N
private abbrev E := encPair N E2
private abbrev P := encPair B B
private abbrev M := encPair P P
private abbrev Q := encPair C E
private abbrev S := encPair Q K
private abbrev D := encPair S W
private abbrev F := encPair Q Ks
private abbrev O := encOption C

private theorem hidden_poly : ComputableInPolyTime hidden Q (encPair C K) := by
  let f := fst C E
  let p := (fst Q N).snd'
  let v := snd Q N
  have away : ComputableInPolyTime (fun t : Query × Nat => !(names t.1.2).contains t.2)
      (encPair Q N) B := by
    exact (bool_and' (bool_and' (bool_not.comp (beq v p.fst')) (bool_not.comp (beq v p.snd'.fst')))
      (bool_not.comp (beq v p.snd'.snd'))).of_enc_eq (fun t => by
      simp [names,Bool.not_or,Bool.beq_eq_decide_eq,Bool.and_assoc])
  exact f.prod (filterWithInput ((CNF.computableInPolyTime_distinctVars N).comp f) away)

theorem selected_poly : ComputableInPolyTime selected Q Ks := by
  have check : ComputableInPolyTime OneBoundary.fits K B := unary_le' (length_list N) (const 8)
  exact (filter check).comp (discover_poly.comp hidden_poly)

private theorem word_poly (b : Bits) :
    ComputableInPolyTime (fun d : (Query × Names) × List Bool => wordAccepts d.1.1 d.1.2 b d.2) D B := by
  let env := fst D N
  let v := snd D N
  let p := env.fst'.fst'.snd'
  let ordinary := value_poly.comp ((env.fst'.snd'.prod env.snd').prod v)
  let read := (beq v p.fst').ite (const false)
    ((beq v p.snd'.fst').ite (const b.1) ((beq v p.snd'.snd').ite (const b.2) ordinary))
  let q := fst S W
  let rows := localRows_poly.comp (q.fst'.fst'.prod q.snd')
  have pos := CNF.computableInPolyTime_eval
    (σ := fun d : (Query × Names) × List Bool => assignment d.1.1.2 d.1.2 b d.2) rows read
  have neg := CNF.computableInPolyTime_eval
    (σ := fun d : (Query × Names) × List Bool => fun x => !(assignment d.1.1.2 d.1.2 b d.2 x))
    rows (bool_not.comp read)
  exact bool_and' pos neg

theorem arm_accepts_poly (b : Bits) :
    ComputableInPolyTime (fun p : Query × Names => armAccepts p.1 p.2 b) S B :=
  anyWithInput ((assignments_poly 8).comp (snd Q K)) (word_poly b)

private theorem permits_poly (b : Bits) :
    ComputableInPolyTime (fun p : Query × List Names => permits p.1 p.2 b) F B := by
  let ctx := fst F K
  exact allWithInput (test := fun (p : Query × List Names) s => armAccepts p.1 s b)
    (snd Q Ks) ((arm_accepts_poly b).comp (ctx.fst'.prod (snd F K)))

theorem mask_poly : ComputableInPolyTime (fun p : Query × List Names => mask p.1 p.2) F M :=
  ((permits_poly (false,false)).prod (permits_poly (false,true))).prod
    ((permits_poly (true,false)).prod (permits_poly (true,true)))

private theorem template_poly : ComputableInPolyTime template M C := by
  let a := (fst P P).fst'
  let b := (fst P P).snd'
  let c := (snd P P).fst'
  let d := (snd P P).snd'
  let out (i j k l : Bool) := const (template ((i,j),(k,l))) (encIn := M) (encOut := C)
  let last (i j k : Bool) := d.ite (out i j k true) (out i j k false)
  let third (i j : Bool) := c.ite (last i j true) (last i j false)
  let second (i : Bool) := b.ite (third i true) (third i false)
  exact (a.ite (second true) (second false)).of_enc_eq (fun m => by
    rcases m with ⟨⟨a,b⟩,⟨c,d⟩⟩
    cases a <;> cases b <;> cases c <;> cases d <;> rfl)

theorem boundary_poly :
    ComputableInPolyTime (fun p : Pins × Mask => boundaryRows p.1 p.2) (encPair E M) C := by
  let pair := encPair E M
  let ctx := fst pair N
  let idx := snd pair N
  let p := ctx.fst'
  have read : ComputableInPolyTime (fun q : (Pins × Mask) × Nat => pin q.1.1 q.2)
      (encPair pair N) N :=
    (beq idx (const 0)).ite p.fst' ((beq idx (const 1)).ite p.snd'.fst' p.snd'.snd')
  let ctxRow := encPair pair R
  let arg := fst ctxRow (encPair N B)
  let lit := snd ctxRow (encPair N B)
  let update := (read.comp (arg.fst'.prod lit.fst')).prod lit.snd'
  have row : ComputableInPolyTime (fun d : (Pins × Mask) × Row => d.2.relabel (pin d.1.1)) ctxRow R :=
    mapWithInput (snd pair R) update
  exact mapWithInput (template_poly.comp (snd E M)) row

private theorem replace_poly : ComputableInPolyTime (fun d : Query × List Names => replace d.1 d.2) F C := by
  let q := fst Q Ks
  let ns := snd Q Ks
  let patch := boundary_poly.comp (q.snd'.prod mask_poly)
  let remain := outsideRows_poly.comp (q.fst'.prod ((flatten N).comp ns))
  exact listAppend' patch remain

private theorem ordered_poly : ComputableInPolyTime ordered E B := by
  let rest := snd N E2
  exact bool_and' (binary_lt' (fst N E2) rest.fst') (binary_lt' rest.fst' rest.snd')

theorem inspect_poly : ComputableInPolyTime inspect Q O := by
  let q := fst Q Ks
  let sorted := ordered_poly.comp q.snd'
  let nonempty := bool_not.comp ((listIsEmpty' K).comp (snd Q Ks))
  exact ((bool_and' sorted nonempty).ite ((optionSome C).comp replace_poly) (const none)).comp
    (id'.prod selected_poly)

private theorem extensions_poly :
    ComputableInPolyTime (fun d : Formula × (Nat × Nat) => extensions d.1 d.2) (encPair C E2) (encList E) := by
  let ctx := fst (encPair C E2) N
  let z := snd (encPair C E2) N
  let yz := binary_lt' ctx.snd'.snd' z
  let names := (CNF.computableInPolyTime_distinctVars N).comp (fst C E2)
  let new := ctx.snd'.fst'.prod (ctx.snd'.snd'.prod z)
  exact mapWithInput (filterWithInput names yz) new

theorem triples_poly : ComputableInPolyTime triples C (encList E) :=
  flatMapWithInput (f := fun f p => extensions f p) TwoBoundary.pairs_poly extensions_poly

theorem peel_poly : ComputableInPolyTime peel C O :=
  findSome_poly (offer := fun f p => inspect (f,p)) triples_poly inspect_poly

theorem advance_poly : ComputableInPolyTime advance C O := by
  have out := optionElimWithInput (body := fun (_ : Formula) g => some g) TwoBoundary.advance_poly
    peel_poly ((optionSome C).comp (snd C C))
  exact out.of_enc_eq (fun f => by cases hit : TwoBoundary.advance f <;> simp [advance,hit])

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
  (FanoContract.solve (close f)).orElse (fun _ => TwoBoundary.solve f)

theorem solve_exact {f : Formula} {b : Bool} (out : solve f = some b) : b = true ↔ f.NAESatisfiable := by
  cases result : FanoContract.solve (close f) with
  | none => exact TwoBoundary.solve_exact (by simpa [solve,result] using out)
  | some a => exact (FanoContract.solve_exact
      (result.trans (by simpa [solve,result] using out))).trans (close_sat f)

theorem solves_prior {f : Formula} {b : Bool} (out : TwoBoundary.solve f = some b) : solve f = some b := by
  cases result : FanoContract.solve (close f) with
  | none => simpa [solve,result] using out
  | some a =>
    have same : (a = true) ↔ b = true :=
      ((FanoContract.solve_exact result).trans (close_sat f)).trans (TwoBoundary.solve_exact out).symm
    cases a <;> cases b <;> simp_all [solve]

theorem solve_poly : ComputableInPolyTime solve C (encOption B) :=
  (optionElimWithInput (body := fun (_ : Formula) b => some b) (FanoContract.solve_poly.comp close_poly)
    TwoBoundary.solve_poly ((optionSome B).comp (snd C B))).of_enc_eq
    (fun f => by cases h : FanoContract.solve (close f) <;> simp [solve,h])

#print axioms selected_poly
#print axioms arm_accepts_poly
#print axioms mask_poly
#print axioms boundary_poly
#print axioms inspect_poly
#print axioms triples_poly
#print axioms close_poly
#print axioms solve_exact
#print axioms solves_prior
#print axioms solve_poly

end CanonicalResidual.NAE.LowOccurrence.NeutralWires.ThreeBoundary
