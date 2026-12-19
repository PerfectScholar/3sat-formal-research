import ResidualBinaryTorsoCenterSubsuming

namespace CanonicalResidual.BinaryTorsoPath.TwoCut.CenterSelector.Saturation.Subsuming

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open WidthThreeProjection (subsumes)

private abbrev N := encNat
private abbrev B := encBool
private abbrev L := encPair N B
private abbrev R := encList L
private abbrev C := encList R
private abbrev E := encPair N N
private abbrev Q := encPair C R
private abbrev P := encPair L R

set_option maxHeartbeats 800000

private theorem negate_poly : ComputableInPolyTime (Std.Sat.Literal.negate (α := Nat)) L L :=
  (fst N B).prod (bool_not.comp (snd N B))

private theorem remove_poly : ComputableInPolyTime (fun x : Lit × Row => remove x.1 x.2) P R :=
  filterWithInput (test := fun (x : Lit × Row) l => l != x.1) (snd L R)
    (bool_not.comp (beq (snd P L) (fst P L).fst'))

private theorem subsumes_poly : ComputableInPolyTime subsumes (encPair R R) B :=
  allWithInput (test := fun (x : Row × Row) l => x.2.contains l)
    (fst R R) (contains (fst (encPair R R) L).snd' (snd (encPair R R) L))

attribute [local irreducible] ComputableInPolyTime encPair encList in
theorem witness_poly : ComputableInPolyTime (fun x : (Lit × Row) × Row => witness x.1.1 x.1.2 x.2)
    (encPair P R) B := by
  let a := fst P R
  let s := snd P R
  let opposite := negate_poly.comp a.fst'
  exact bool_and' (contains s opposite) (subsumes_poly.comp ((remove_poly.comp (opposite.prod s)).prod a.snd'))

attribute [local irreducible] ComputableInPolyTime in
theorem available_poly : ComputableInPolyTime (fun x : (CNF Nat × Row) × Lit => available x.1.1 x.1.2 x.2)
    (encPair Q L) B := by
  let A := encPair P C
  let q := fst Q L
  let l := snd Q L
  let packaged := (l.prod (remove_poly.comp (l.prod q.snd'))).prod q.fst'
  have hits := witness_poly.comp ((fst A R).fst'.prod (snd A R))
  have search := anyWithInput (test := fun (d : (Lit × Row) × CNF Nat) s => witness d.1.1 d.1.2 s) (snd P C) hits
  exact search.comp packaged

theorem chosen_poly : ComputableInPolyTime (fun x : CNF Nat × Row => chosen x.1 x.2) Q (encOption L) :=
  findWithInput (test := fun (q : CNF Nat × Row) l => available q.1 q.2 l) (snd C R) available_poly

attribute [local irreducible] ComputableInPolyTime encPair encList in
theorem trim_poly : ComputableInPolyTime (fun x : CNF Nat × Row => trim x.1 x.2) Q R :=
  optionElimWithInput (body := fun (q : CNF Nat × Row) l => remove l q.2) chosen_poly (snd C R)
    (remove_poly.comp ((snd Q L).prod (fst Q L).snd'))

theorem shorten_poly : ComputableInPolyTime shorten C C :=
  (AutarkyProfile.dedup_poly R).comp (mapWithInput (f := trim) (id' (encIn := C)) trim_poly)

theorem shorten_bits (f : CNF Nat) : (C (shorten f)).length ≤ (C f).length := by
  exact (length_encList_sublist R (List.dedup_sublist (f.map (trim f)))).trans
    (length_encList_map_le R R fun r _ => length_encList_sublist L (trim_sublist f r))

private theorem saturation_step_poly : ComputableInPolyTime Saturation.step C C :=
  optionElimWithInput (body := fun f p => Saturation.merge (f,p)) Saturation.pick_poly id' Saturation.merge_poly

attribute [local irreducible] shorten Saturation.step ComputableInPolyTime encPair encList in
theorem step_poly : ComputableInPolyTime step C C := by
  let old := fst C C
  let next := snd C C
  have change : ComputableInPolyTime (fun p : CNF Nat × CNF Nat => if p.2 == p.1 then Saturation.step p.1 else p.2)
      (encPair C C) C := (beq next old).ite (saturation_step_poly.comp old) next
  exact change.comp (id'.prod shorten_poly)

theorem step_bits (f : CNF Nat) : (C (step f)).length ≤ (C f).length := by
  by_cases h : shorten f = f
  · simpa [step,h] using Saturation.step_bits f
  · simpa [step,h] using shorten_bits f

private abbrev S := encPair B C

theorem tick_bits (s : State) : (S (tick s)).length ≤ (S s).length := by
  rcases s with ⟨done,f⟩
  cases done with
  | true => exact le_rfl
  | false =>
    simpa only [tick,S,Bool.false_eq_true,ite_false,length_encPair,encBool_apply,List.length_singleton] using
      Nat.add_le_add_left (step_bits f) 3

attribute [local irreducible] step ComputableInPolyTime encPair encList in
theorem tick_poly : ComputableInPolyTime tick S S := by
  let f := snd B C
  let old := fst C C
  let next := snd C C
  let data := f.prod (step_poly.comp f)
  have work := ((beq next old).prod next).comp data
  exact (fst B C).ite id' work

theorem fuel_poly : ComputableInPolyTime fuel C encUnary := by
  have occurrences := (length_list N).comp (CNF.computableInPolyTime_vars N)
  have names := (length_list N).comp (CNF.computableInPolyTime_distinctVars N)
  exact unary_add' (unary_add' occurrences (length_list R)) names

theorem run_poly : ComputableInPolyTime run C C := by
  have loop := iterate_of_bounded_growth (encIn := C) (encState := S) fuel_poly
    ((const false (encOut := B)).prod (id' (encIn := C))) tick_poly
    (growth := 0) (fun s => by simpa only [Nat.add_zero] using tick_bits s)
  exact loop.snd'

theorem solve_poly : ComputableInPolyTime solve C (encOption B) :=
  Mixed.orElse_poly (Articulation.Contraction.Sweep.solve_poly.comp run_poly) Saturation.solve_poly

end CanonicalResidual.BinaryTorsoPath.TwoCut.CenterSelector.Saturation.Subsuming
