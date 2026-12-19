import ResidualBinaryTorsoCenterSelector

namespace CanonicalResidual.BinaryTorsoPath.TwoCut.CenterSelector

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev L := encPair N B
private abbrev R := encList L
private abbrev C := encList R
private abbrev E := encPair N N
private abbrev Q := encPair C E
private abbrev A := encPair E N

set_option maxHeartbeats 480000

theorem remainder_poly : ComputableInPolyTime (fun p : Pins × Clause Nat => remainder p.1 p.2) (encPair E R) R := by
  let p := (fst (encPair E R) L).fst'
  let n := (snd (encPair E R) L).fst'
  exact filterWithInput (test := fun (p : Pins × Clause Nat) l => outside p.1 l) (snd E R)
    (bool_and' (bool_not.comp (beq n p.fst')) (bool_not.comp (beq n p.snd')))

attribute [local irreducible] ComputableInPolyTime encPair encList in
theorem output_poly : ComputableInPolyTime
    (fun p : (Pins × Nat) × Clause Nat => output p.1.1 p.1.2 p.2) (encPair A R) C := by
  let a := fst A R
  let row := snd A R
  let form := a.fst'.prod row
  let empty := const ([] : CNF Nat) (encIn := encPair A R) (encOut := C)
  let rest := remainder_poly.comp form
  let wrap (b : Bool) := cons' (cons' (a.snd'.prod (const b (encOut := B))) rest) empty
  have low := (CenterContraction.hit_poly (false,true)).comp form
  have high := (CenterContraction.hit_poly (true,false)).comp form
  have touched := (CenterContraction.touches_poly).comp form
  exact touched.ite (low.ite (high.ite empty (wrap false)) (wrap true)) (cons' row empty)

attribute [local irreducible] TwinCenters.center ComputableInPolyTime in
theorem compile_poly : ComputableInPolyTime compile Q C := by
  let D := encPair A C
  have ready : ComputableInPolyTime (fun q : Query => ((q.2,TwinCenters.center q),q.1)) Q D :=
    ((snd C E).prod TwinCenters.center_poly).prod (fst C E)
  have emit := output_poly.comp ((fst D R).fst'.prod (snd D R))
  have walk := flatMapWithInput (f := fun (p : (Pins × Nat) × CNF Nat) r => output p.1.1 p.1.2 r) (snd A C) emit
  exact walk.comp ready

theorem eligible_poly : ComputableInPolyTime eligible Q B := by
  let p := snd C E
  exact bool_and' (bool_not.comp (beq p.fst' p.snd')) CenterContraction.has_guard_poly

theorem select_poly : ComputableInPolyTime select C (encOption E) :=
  findWithInput (test := fun f p => eligible (f,p)) TwoCut.candidates_poly eligible_poly

attribute [local irreducible] compile ComputableInPolyTime encPair encList in
theorem solve_using_poly {choose : CNF Nat → Option Pins} (search : ComputableInPolyTime choose C (encOption E)) :
    ComputableInPolyTime (fun f => (choose f).bind fun p => Articulation.Contraction.Sweep.solve (compile (f,p))) C (encOption B) := by
  let O := encOption E
  let T := encPair C O
  have data : ComputableInPolyTime (fun f : CNF Nat => (f,choose f)) C T := id'.prod search
  have compileChosen : ComputableInPolyTime (fun p : (CNF Nat × Option Pins) × Pins => compile (p.1.1,p.2))
      (encPair T E) C := compile_poly.comp ((fst T E).fst'.prod (snd T E))
  have run := Articulation.Contraction.Sweep.solve_poly.comp compileChosen
  have dispatch := optionElimWithInput (body := fun (w : CNF Nat × Option Pins) p =>
    Articulation.Contraction.Sweep.solve (compile (w.1,p))) (snd C O) (const none) run
  exact (dispatch.comp data).of_enc_eq fun f => by cases h : choose f <;> simp [h]

theorem solve_poly : ComputableInPolyTime solve C (encOption B) := solve_using_poly select_poly

end CanonicalResidual.BinaryTorsoPath.TwoCut.CenterSelector
