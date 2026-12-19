import ResidualColourNeighbourhoodBoundaryNAEFanoBoundaryRead

namespace CanonicalResidual.NAE.LowOccurrence.NeutralWires.LinearWires.FanoBoundary

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.NAE.LowOccurrence.NeutralWires.Quotient (Triple)

set_option maxRecDepth 20000
set_option maxHeartbeats 5200000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev L := encPair N B
private abbrev R := encClause N
private abbrev C := encCNF
private abbrev V := encList N
private abbrev W := encList B
private abbrev E := encPair N N
private abbrev D := encPair N E
private abbrev I := encPair N D
private abbrev S := encPair D I
private abbrev Q := encPair S W
private abbrev F := encPair C Q
private abbrev T := encPair L (encPair L L)
private abbrev TS := encList T
private abbrev TT := encPair T T
private abbrev H := encPair TS S

private theorem flag_index_poly :
    ComputableInPolyTime (fun x : Nat × Nat => flagIndex x.1 x.2) E N := by
  let p := fst N N
  let i := snd N N
  let second := listGetD_binary (encA := N) 0 (const (encOut := V) [0,2,1,3]) i
  let third := listGetD_binary (encA := N) 0 (const (encOut := V) [0,2,3,1]) i
  let column := (beq p (const 1)).ite second ((beq p (const 2)).ite third i)
  exact binary_add' (binary_mul' (const 4) p) column

private theorem flag_poly :
    ComputableInPolyTime (fun x : List Bool × Nat × Nat => flagAt x.1 x.2.1 x.2.2) (encPair W E) B :=
  listGetD_binary false (fst W E) (flag_index_poly.comp (snd W E))

private theorem offset_poly :
    ComputableInPolyTime (fun x : List Bool × Nat => parityOffset x.1 x.2) (encPair W N) B := by
  let bits := fst W N
  let p := snd W N
  let here := flag_poly.comp (bits.prod (p.prod (const 0)))
  let first := flag_poly.comp (bits.prod (const (0,0)))
  exact bool_xor.comp (here.prod first)

theorem nonzero_poly : ComputableInPolyTime nonzero W B := by
  let bits := fst W E
  let pair := snd W E
  let raw := flag_poly
  let off := offset_poly.comp (bits.prod pair.fst')
  let column := flag_poly.comp (bits.prod ((const 0).prod pair.snd'))
  exact anyWithInput (test := fun bits (p,i) => (flagAt bits p i ^^ parityOffset bits p) ^^ flagAt bits 0 i)
    (const (encOut := encList E) syndromePositions) (bool_xor.comp ((bool_xor.comp (raw.prod off)).prod column))

private theorem ports_poly : ComputableInPolyTime ports S V := by
  let p := fst D I
  exact cons' p.fst' (cons' p.snd'.fst' (cons' p.snd'.snd' (const [])))

private theorem port_poly :
    ComputableInPolyTime (fun p : Site × Nat => portName p.1 p.2) (encPair S N) N :=
  listGetD_binary 0 (ports_poly.comp (fst S N)) (snd S N)

private theorem private_poly :
    ComputableInPolyTime (fun p : Site × Nat => privateName p.1 p.2) (encPair S N) N :=
  listGetD_binary 0 (FanoContract.private_names_poly.comp (fst S N)) (snd S N)

private theorem row_names_poly :
    ComputableInPolyTime (fun p : Site × RowKey => rowNames p.1 p.2) (encPair S D) D := by
  let s := fst S D
  let e := snd S D
  let main := port_poly.comp (s.prod e.fst')
  let left := private_poly.comp (s.prod e.snd'.fst')
  let right := private_poly.comp (s.prod e.snd'.snd')
  exact main.prod (left.prod right)

private theorem row_poly :
    ComputableInPolyTime (fun x : Packet × RowKey => row x.1 x.2) (encPair Q D) R := by
  let p := fst Q D
  let e := snd Q D
  let names := row_names_poly.comp (p.fst'.prod e)
  let left := flag_poly.comp (p.snd'.prod (e.fst'.prod e.snd'.fst'))
  let right := flag_poly.comp (p.snd'.prod (e.fst'.prod e.snd'.snd'))
  exact cons' (names.fst'.prod (const true))
    (cons' (names.snd'.fst'.prod (bool_not.comp left))
      (cons' (names.snd'.snd'.prod (bool_not.comp right)) (const [])))

private theorem body_poly : ComputableInPolyTime body Q C :=
  mapWithInput (f := row) (const (encOut := encList D) keys) row_poly

private theorem boundary_poly : ComputableInPolyTime boundary Q C := by
  let p := fst S W
  let b := snd S W
  let names := p.fst'
  have edge (i : Nat) {x : Packet → Nat} (q : ComputableInPolyTime x Q N) :
      ComputableInPolyTime (fun p => [(p.1.1.1,true),(x p,parityOffset p.2 i)]) Q R := by
    have off := offset_poly.comp (b.prod (const i))
    exact cons' (names.fst'.prod (const true)) (cons' (q.prod off) (const []))
  exact (nonzero_poly.comp b).ite (const [])
    (cons' (edge 1 names.snd'.fst') (cons' (edge 2 names.snd'.snd') (const [])))

private theorem scope_poly : ComputableInPolyTime scopeSafe S B := by
  let names := FanoContract.private_names_poly
  let size := (length_list N).comp ((AutarkyProfile.dedup_poly N).comp names)
  let separate := allWithInput (test := fun s x => !(FanoContract.privateNames s).contains x) ports_poly
    (bool_not.comp (contains (names.comp (fst S N)) (snd S N)))
  exact bool_and' (beq size (const (encOut := encUnary) 4)) separate

theorem ready_poly :
    ComputableInPolyTime (fun x : Formula × Packet => ready x.1 x.2) F B := by
  let f := fst C Q
  let p := snd C Q
  let src := fst F R
  let r := snd F R
  let scope := scope_poly.comp p.fst'
  have matched := allWithInput (test := fun (p : Formula × Packet) r => Quotient.hasMatch p.1 r)
    (body_poly.comp p) (Quotient.has_match_poly.comp (src.fst'.prod r))
  have cover := allWithInput
    (test := fun (p : Formula × Packet) r => !FanoContract.touches p.2.1 r || Quotient.hasMatch (body p.2) r) f
    (bool_or' (bool_not.comp (FanoContract.touches_poly.comp (src.snd'.fst'.prod r)))
      (Quotient.has_match_poly.comp ((body_poly.comp src.snd').prod r)))
  exact bool_and' (bool_and' scope matched) cover

theorem contract_poly :
    ComputableInPolyTime (fun x : Formula × Packet => contract x.1 x.2) F C := by
  let src := fst F R
  let r := snd F R
  have out := filterWithInput (test := fun (p : Formula × Packet) r => !FanoContract.touches p.2.1 r)
    (fst C Q) (bool_not.comp (FanoContract.touches_poly.comp (src.snd'.fst'.prod r)))
  exact listAppend' (boundary_poly.comp (snd C Q)) out

private theorem named_poly : ComputableInPolyTime named T D := by
  let t := id' (encIn := T)
  exact t.fst'.fst'.prod (t.snd'.fst'.fst'.prod t.snd'.snd'.fst')

private theorem choices_poly :
    ComputableInPolyTime (fun p : Catalog × Nat × Nat => choices p.1 p.2.1 p.2.2) (encPair TS E) V := by
  let p := fst (encPair TS E) T
  let t := snd (encPair TS E) T
  let same := bool_and' (beq t.snd'.fst'.fst' p.snd'.fst') (beq t.snd'.snd'.fst' p.snd'.snd')
  have filtered := filterWithInput (test := fun (p : Catalog × Nat × Nat) t => hasTail p.2.1 p.2.2 t)
    (fst TS E) same
  exact (map named_poly.fst').comp filtered

private theorem possible_sites_poly :
    ComputableInPolyTime (fun p : Pairing => possibleSites p.1 p.2.1 p.2.2)
      (encPair TS TT) (encList S) := by
  let K := encPair TS TT
  let vs := fst TS TT
  let tu := snd TS TT
  let t := tu.fst'
  let u := tu.snd'
  let i0 := t.snd'.fst'.fst'
  let i1 := u.snd'.fst'.fst'
  let i2 := u.snd'.snd'.fst'
  let i3 := t.snd'.snd'.fst'
  let frame := i0.prod (i1.prod (i2.prod i3))
  have interior : ComputableInPolyTime (fun p : Pairing =>
      FanoContract.privateNames ((0,0,0),FanoContract.innerFrom p.2.1 p.2.2)) K V :=
    cons' i0 (cons' i1 (cons' i2 (cons' i3 (const []))))
  let count := (length_list N).comp ((AutarkyProfile.dedup_poly N).comp interior)
  let left := choices_poly.comp (vs.prod (i0.prod i1))
  let right := choices_poly.comp (vs.prod (i0.prod i2))
  let p := fst K N
  let visit := fst (encPair K N) N
  let r := snd (encPair K N) N
  let spare := t.fst'.fst'.comp visit.fst'
  let assemble := (visit.snd'.prod (r.prod spare)).prod (frame.comp visit.fst')
  have options := mapWithInput (f := fun (p : Pairing × Nat) r =>
    ((p.2,r,p.1.2.1.1.1),FanoContract.innerFrom p.1.2.1 p.1.2.2)) (right.comp p) assemble
  have combos := flatMapWithInput (f := fun (p : Pairing) l =>
      let i := FanoContract.innerFrom p.2.1 p.2.2
      (choices p.1 i.1 i.2.2.1).map (fun r => ((l,r,p.2.1.1.1),i)))
    left options
  exact (beq t.fst'.fst' u.fst'.fst').ite ((beq count (const (encOut := encUnary) 4)).ite combos (const [])) (const [])

private theorem site_catalog_poly : ComputableInPolyTime siteCatalog TS (encList S) := by
  let p := fst (encPair TS T) T
  let u := snd (encPair TS T) T
  have pairs := flatMapWithInput (f := fun (p : Catalog × Triple) u => possibleSites p.1 p.2 u)
    (fst TS T) (possible_sites_poly.comp (p.fst'.prod (p.snd'.prod u)))
  exact flatMapWithInput (f := fun (vs : Catalog) t => vs.flatMap (possibleSites vs t)) id' pairs

private theorem flags_poly : ComputableInPolyTime flags T W := by
  let t := id' (encIn := T)
  let first := t.fst'.snd'
  let left := bool_not.comp (beq first t.snd'.fst'.snd')
  let right := bool_not.comp (beq first t.snd'.snd'.snd')
  exact cons' left (cons' right (const []))

private theorem read_flags_poly :
    ComputableInPolyTime (fun p : (Catalog × Site) × RowKey => readFlags p.1.1 p.1.2 p.2)
      (encPair H D) W := by
  let K := encPair H D
  let y := fst H D
  let q := fst K T
  let t := snd K T
  let expected := row_names_poly.comp (q.fst'.snd'.prod q.snd')
  have search := findWithInput (test := fun (p : (Catalog × Site) × RowKey) t =>
      named t == rowNames p.1.2 p.2)
    y.fst' (beq (named_poly.comp t) expected)
  exact optionElimWithInput (body := fun (_ : (Catalog × Site) × RowKey) t => flags t)
    search (const [false,false]) (flags_poly.comp (snd K T))

private theorem read_packet_poly :
    ComputableInPolyTime (fun p : Catalog × Site => readPacket p.1 p.2) H Q := by
  have found := flatMapWithInput (f := fun (p : Catalog × Site) e => readFlags p.1 p.2 e)
    (const (encOut := encList D) keys) read_flags_poly
  exact (snd TS S).prod found

theorem candidates_poly : ComputableInPolyTime candidates C (encList Q) :=
  (mapWithInput (f := readPacket) site_catalog_poly read_packet_poly).comp FanoContract.all_turns_poly

theorem admitted_poly :
    ComputableInPolyTime (fun p : Formula × Packet => admissible p.1 p.2) F B := by
  let f := fst C Q
  let g := contract_poly
  let size := length_list R
  let rows := unary_lt' (size.comp g) (size.comp f)
  let vars := CNF.computableInPolyTime_vars N
  let old := vars.comp f
  let fresh := vars.comp g
  let names := length_list N
  let lits := unary_le' (names.comp fresh) (names.comp old)
  let belongs := contains (old.comp (fst F N)) (snd F N)
  have source := allWithInput (test := fun (p : Formula × Packet) x => p.1.vars.contains x) fresh belongs
  exact bool_and' (bool_and' (bool_and' ready_poly rows) lits) source

theorem pick_poly : ComputableInPolyTime pick C (encOption Q) :=
  findWithInput (test := admissible) candidates_poly admitted_poly

theorem step_poly : ComputableInPolyTime step C C :=
  optionElimWithInput (body := contract) pick_poly id' contract_poly

theorem close_poly : ComputableInPolyTime close C C := by
  have n : PolyBounded (fun (f : Formula) => (C f).length) (fun f => (C f).length) := PolyBounded.self
  have cap : PolyBounded (fun (f : Formula) => (C f).length) storage :=
    n.add (((PolyBounded.const 2).mul (((PolyBounded.const 4).mul n).add (PolyBounded.const 5))).mul n)
  have loop := iterateWith (step := fun (_ : Formula) g => step g) (id' (encIn := C))
    (length_list R) id' (step_poly.comp (snd C C)) cap (fun f k _ => rounds_storage f k)
  exact loop.of_enc_eq (fun f => congrArg C (close_agrees f))

def solve (f : Formula) : Option Bool :=
  (FanoContract.solve (close f)).orElse (fun _ => FanoContract.solve f)

theorem solve_exact {f : Formula} {b : Bool} (out : solve f = some b) : b = true ↔ f.NAESatisfiable := by
  cases result : FanoContract.solve (close f) with
  | none => exact FanoContract.solve_exact (by simpa [solve,result] using out)
  | some a => exact (FanoContract.solve_exact
      (result.trans (by simpa [solve,result] using out))).trans (close_sat f)

theorem solves_prior {f : Formula} {b : Bool} (out : FanoContract.solve f = some b) :
    solve f = some b := by
  cases result : FanoContract.solve (close f) with
  | none => simpa [solve,result] using out
  | some a =>
    have same : (a = true) ↔ b = true :=
      ((FanoContract.solve_exact result).trans (close_sat f)).trans (FanoContract.solve_exact out).symm
    cases a <;> cases b <;> simp_all [solve]

theorem solve_poly : ComputableInPolyTime solve C (encOption B) :=
  (optionElimWithInput (body := fun (_ : Formula) b => some b) (FanoContract.solve_poly.comp close_poly)
    FanoContract.solve_poly ((optionSome B).comp (snd C B))).of_enc_eq
    (fun f => by cases h : FanoContract.solve (close f) <;> simp [solve,h])

#print axioms ready_poly
#print axioms contract_poly
#print axioms candidates_poly
#print axioms admitted_poly
#print axioms step_poly
#print axioms close_poly
#print axioms solve_exact
#print axioms solves_prior
#print axioms solve_poly

end CanonicalResidual.NAE.LowOccurrence.NeutralWires.LinearWires.FanoBoundary
