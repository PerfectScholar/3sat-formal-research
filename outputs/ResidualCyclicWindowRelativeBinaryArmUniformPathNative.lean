import ResidualCyclicWindowRelativeBinaryArmUniformPath
import SignedPropagationSubstitution

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.UniformPath

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open PhaseJoin
open AffineAbsorption (State)
open AffineClauseVolume (Satisfiable)

set_option maxHeartbeats 3200000
set_option maxRecDepth 14500
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev U := encUnary
private abbrev B := encBool
private abbrev L := encPair N B
private abbrev R := encList L
private abbrev F := encCNF
private abbrev E := AffineRows.encEqn
private abbrev G := XORSAT.encoding
private abbrev S := encPair G F
private abbrev Ns := encList N

theorem start_poly : ComputableInPolyTime start U U :=
  unary_add' id' (const 2)

private theorem pad_poly : ComputableInPolyTime pad U U :=
  unary_add' (unary_add' start_poly (unary_mul' (const 3) id')) (const 0)

theorem size_poly : ComputableInPolyTime size U U :=
  unary_add' pad_poly (const 1)

private theorem pin_poly : ComputableInPolyTime (fun p : Nat × Bool => pin p.1 p.2)
    (encPair N B) E := by
  unfold pin
  exact encAffineEquation_mk_polyTime N (cons' (fst N B) (const (encOut := Ns) [])) (snd N B)

private theorem at_poly (j : Nat) :
    ComputableInPolyTime (fun r : Clause Nat => r[j]?) R (encOption L) := by
  let present := map (optionSome L)
  let get := listGetDWithInput present (const (encOut := U) j) none
  exact get.of_enc_eq (fun r => by
    simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
    cases r[j]? <;> rfl)

attribute [local irreducible] pin in
private theorem guardLink_poly : ComputableInPolyTime
    (fun p : (Nat × Nat) × Option (Literal Nat) => guardLink p.1.1 p.1.2 p.2)
    (encPair (encPair N N) (encOption L)) E := by
  let q := encPair N N
  let base := fst q (encOption L)
  let absent := pin_poly.comp (base.snd'.prod (const (encOut := B) false))
  let ctx := fst (encPair q (encOption L)) L
  let literal := snd (encPair q (encOption L)) L
  let k := ctx.fst'.fst'
  let v := ctx.fst'.snd'
  let source := binary_add' (binary_mul' (const (encOut := N) 2) k) literal.fst'
  let support := cons' v (cons' source (const (encOut := Ns) []))
  have present : ComputableInPolyTime
      (fun r : ((Nat × Nat) × Option (Literal Nat)) × Literal Nat =>
        (⟨[r.1.1.2,sourceName r.1.1.1 r.2.1],!r.2.2⟩ : AffineEquation Nat))
      (encPair (encPair q (encOption L)) L) E :=
    encAffineEquation_mk_polyTime N support (bool_not.comp literal.snd')
  exact (optionElimWithInput (body := fun (p : (Nat × Nat) × Option (Literal Nat)) l =>
      (⟨[p.1.2,sourceName p.1.1 l.1],!l.2⟩ : AffineEquation Nat))
    (snd q (encOption L)) absent present).of_enc_eq
    (fun p => by rcases p with ⟨k,v⟩; cases v <;> rfl)

private theorem wire_poly : ComputableInPolyTime
    (fun p : Nat × (Nat × Nat) => wire p.1 p.2.1 p.2.2) (encPair N (encPair N N)) E := by
  let k := fst N (encPair N N)
  let p := snd N (encPair N N)
  let p0 := binary_add' k p.fst'
  let p1 := binary_add' k (binary_add' p.fst' (const (encOut := N) 1))
  let t := binary_add' k p.snd'
  unfold wire
  exact encAffineEquation_mk_polyTime N (cons' p0 (cons' p1 (cons' t (const (encOut := Ns) [])))) (const true)

private theorem differ_poly : ComputableInPolyTime
    (fun p : Nat × Nat => differ p.1 p.2) (encPair N N) E := by
  let k := fst N N
  let m := snd N N
  let last := binary_add' k (binary_add' m (const (encOut := N) 1))
  unfold differ
  exact encAffineEquation_mk_polyTime N (cons' k (cons' last (const (encOut := Ns) []))) (const true)

private abbrev BlockJob := encPair U (encPair R U)

attribute [local irreducible] wire guardLink size start in
theorem block_poly : ComputableInPolyTime
    (fun p : Nat × (Clause Nat × Nat) => block p.1 p.2.1 p.2.2) BlockJob G := by
  let n := fst U (encPair R U)
  let c := (snd U (encPair R U)).fst'
  let i := unary_to_binary.comp (snd U (encPair R U)).snd'
  let k := unary_to_binary.comp (size_poly.comp n)
  let root := unary_to_binary.comp (start_poly.comp n)
  let base := binary_add' root (binary_mul' (const (encOut := N) 3) i)
  let name (j : Nat) := binary_add' base (const (encOut := N) j)
  let fix (j : Nat) := guardLink_poly.comp ((k.prod (name j)).prod ((at_poly j).comp c))
  let edge (j : Nat) := wire_poly.comp (k.prod (i.prod (name j)))
  have block_eq (m : Nat) (r : Clause Nat) (i : Nat) :
      block m r i =
        [guardLink (size m) (slot m i 0) r[0]?,wire (size m) i (slot m i 0),
         guardLink (size m) (slot m i 1) r[1]?,wire (size m) i (slot m i 1),
         guardLink (size m) (slot m i 2) r[2]?,wire (size m) i (slot m i 2)] := rfl
  simp only [block_eq,slot]
  exact cons' (fix 0) (cons' (edge 0) (cons' (fix 1) (cons' (edge 1)
    (cons' (fix 2) (cons' (edge 2) (const (encOut := G) []))))))

attribute [local irreducible] pin differ wire pad start size block in
theorem rows_poly : ComputableInPolyTime rows F G := by
  let J := encPair F U
  let entry := encPair R U
  let mU := snd F U
  let m := unary_to_binary.comp mU
  let k := unary_to_binary.comp (size_poly.comp mU)
  let prep := (start_poly.comp mU)
  let zero := pin_poly.comp (unary_to_binary.prod (const (encOut := B) false))
  let low := (map zero).comp (range.comp prep)
  let t := unary_to_binary.comp (pad_poly.comp mU)
  let fixed := pin_poly.comp (t.prod (const (encOut := B) true))
  let ends := differ_poly.comp (k.prod m)
  let padWire := wire_poly.comp (k.prod (m.prod t))
  let ctx := fst J entry
  let packet := block_poly.comp (ctx.snd'.prod (snd J entry))
  let tailRows := flatMapWithInput (f := fun (q : CNF Nat × Nat) (r : Clause Nat × Nat) =>
    block q.2 r.1 r.2) ((zipIdx R).comp (fst F U)) packet
  unfold rows
  exact (listAppend' low (cons' fixed (cons' ends (cons' padWire tailRows)))).comp
    (id'.prod (length_list R))

theorem encode_poly : ComputableInPolyTime encode F S :=
  rows_poly.prod (board_poly.comp (size_poly.comp (length_list R)))

def image (f : CNF Nat) : State := encode (ArmImage.source f)

theorem source_poly : ComputableInPolyTime ArmImage.source F F :=
  (computableInPolyTime_all_length_le 3).ite id' (const [[]])

theorem image_poly : ComputableInPolyTime image F S := encode_poly.comp source_poly

theorem image_uniform_exact (f : CNF Nat) : Uniform (image f) ↔ f ∉ ThreeSAT :=
  (encode_uniform_exact (ArmImage.source_width f)).trans (not_congr (ArmImage.source_exact f))

def Nonuniform : Set State := {s | ¬ Uniform s}

theorem nonuniform_reduction : PolyTimeReducible F S ThreeSAT Nonuniform :=
  ⟨image,image_poly,fun f => by change _ ↔ ¬ Uniform (image f); rw [image_uniform_exact]; exact not_not.symm⟩

theorem nonuniform_npHard : NPHard S Nonuniform :=
  ThreeSAT_npHard.trans nonuniform_reduction

theorem P_eq_NP_of_uniform_image_decider (decideImage : State → Bool)
    (cost : ComputableInPolyTime decideImage S B)
    (correct : ∀ f,decideImage (image f) = true ↔ Uniform (image f)) {I : Type} (enc : I ↪ List Bool) :
    Cslib.Complexity.P enc = NP enc := by
  apply ThreeSAT_npComplete.P_eq_NP_of_mem_P _ enc
  apply mem_P.mpr
  refine ⟨fun f => !decideImage (image f),bool_not.comp (cost.comp image_poly),fun f => ?_⟩
  rw [Bool.not_eq_true',Bool.eq_false_iff]
  constructor
  · intro sat yes
    exact ((image_uniform_exact f).mp ((correct f).mp yes)) sat
  · intro has
    by_contra no
    exact has ((correct f).mpr ((image_uniform_exact f).mpr no))

def falsifiable (f : CNF Nat) : Bool := f.any fun r => !SignedPropagationSubstitution.tautology r

theorem falsifiable_exact (f : CNF Nat) : falsifiable f = true ↔ ∃ a,f.eval a = false := by
  rw [falsifiable,List.any_eq_true]
  constructor
  · rintro ⟨r,hr,proper⟩
    let a (v : Nat) := r.contains (v,false)
    refine ⟨a,Bool.eq_false_iff.mpr fun yes => ?_⟩
    have live := (CNF.eval_eq_true_iff ..).mp yes r hr
    obtain ⟨⟨v,b⟩,used,lit⟩ := (Clause.eval_eq_true_iff ..).mp live
    cases b
    · exact Bool.false_ne_true (lit.symm.trans (List.contains_iff_mem.mpr used))
    · have contradict : SignedPropagationSubstitution.tautology r = true :=
        List.any_eq_true.mpr ⟨(v,true),used,lit⟩
      rw [contradict] at proper
      contradiction
  · rintro ⟨a,bad⟩
    by_contra no
    have model : f.eval a = true := (CNF.eval_eq_true_iff ..).mpr fun r hr => by
      have taut : SignedPropagationSubstitution.tautology r = true := by
        apply Bool.eq_true_of_not_eq_false
        intro missing
        exact no ⟨r,hr,by simp [missing]⟩
      exact SignedPropagationSubstitution.tautology_true r a taut
    exact Bool.false_ne_true (bad.symm.trans model)

theorem falsifiable_poly : ComputableInPolyTime falsifiable F B := by
  let data := encPair R L
  let row := fst R L
  let lit := snd R L
  let neg := lit.fst'.prod (bool_not.comp lit.snd')
  let has := contains row neg
  let signs := anyWithInput (test := fun (r : Clause Nat) l => r.contains (PropagationRepair.opposite l))
    (id' (encIn := R)) has
  unfold falsifiable
  exact anyWithInput (test := fun (_ : CNF Nat) r => !SignedPropagationSubstitution.tautology r)
    (id' (encIn := F)) (bool_not.comp (signs.comp (snd F R)))

def decideImageSat (f : CNF Nat) : Bool := falsifiable (ArmImage.source f)

theorem decideImageSat_exact (f : CNF Nat) : decideImageSat f = true ↔ Satisfiable (image f) :=
  (falsifiable_exact _).trans (encode_sat_iff_falsifiable (ArmImage.source_width f)).symm

theorem decideImageSat_poly : ComputableInPolyTime decideImageSat F B :=
  falsifiable_poly.comp source_poly

#print axioms encode_poly
#print axioms image_uniform_exact
#print axioms nonuniform_reduction
#print axioms nonuniform_npHard
#print axioms P_eq_NP_of_uniform_image_decider
#print axioms decideImageSat_exact
#print axioms decideImageSat_poly

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.UniformPath
