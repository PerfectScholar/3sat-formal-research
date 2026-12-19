import ResidualFourCubeRelativeTernary
import ResidualFourCubeTernaryNative

namespace CanonicalResidual.FourCube.Relative

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 1000000
set_option maxRecDepth 12000
attribute [local irreducible] ComputableInPolyTime

private abbrev B := encBool
private abbrev N := encNat
private abbrev Ns := encList N
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev Q := encQuad
abbrev encInput := encPair C Q
private abbrev I := encInput
private abbrev O := encOption C
private abbrev M := encPair B (encPair B (encPair B B))
private abbrev X := encPair I R
private abbrev K := encPair C R

private theorem units_poly : ComputableInPolyTime units R C :=
  map (cons' id' (const []))

theorem sat_under_poly : ComputableInPolyTime (fun p : CNF Nat × Term => satUnder p.1 p.2) K B :=
  TwoSAT.computableInPolyTime_solve.comp
    (listAppend' (fst C R) (units_poly.comp (snd C R)))

private theorem flip_poly : ComputableInPolyTime flip L L :=
  (fst N B).prod (bool_not.comp (snd N B))

private theorem force_poly : ComputableInPolyTime (fun p : (CNF Nat × Term) × Lit => force p.1.1 p.1.2 p.2)
    (encPair K L) B := by
  let p := fst K L
  have pins := cons' (flip_poly.comp (snd K L)) p.snd'
  exact bool_not.comp (sat_under_poly.comp (p.fst'.prod pins))

private theorem signed_alphabet_poly : ComputableInPolyTime signedAlphabet Ns R := by
  have bits : ComputableInPolyTime (fun v : Nat => [(v,false),(v,true)]) N R :=
    cons' (id'.prod (const false)) (cons' (id'.prod (const true)) (const []))
  exact flatMapWithInput (f := fun (_ : List Nat) v => [(v,false),(v,true)]) id'
    (bits.comp (snd Ns N))

private theorem visible_poly : ComputableInPolyTime visible I Ns :=
  (CNF.computableInPolyTime_distinctVars N).comp
    (listAppend' (fst C Q) (terms_poly.comp (snd C Q)))

attribute [local irreducible] satUnder in
theorem close_poly : ComputableInPolyTime (fun p : Input × Term => close p.1 p.2) X R := by
  let p := fst I R
  let term := snd I R
  let query := p.fst'.prod term
  let vs := visible_poly.comp p
  have letters := signed_alphabet_poly.comp vs
  have keep := filterWithInput (test := fun (p : Input × Term) l => force p.1.1 p.2 l)
    letters (force_poly.comp ((query.comp (fst X L)).prod (snd X L)))
  have tag : ComputableInPolyTime (fun z : Input × Term => (visible z.1).headD 0) X N :=
    (listGetDWithInput vs (const 0) 0).of_enc_eq (fun z => by
      change N ((visible z.1).headD 0) = N ((visible z.1).getD 0 0)
      cases visible z.1 <;> rfl)
  have dead : ComputableInPolyTime (fun z : Input × Term =>
      [((visible z.1).headD 0,false),((visible z.1).headD 0,true)]) X R :=
    cons' (tag.prod (const (encOut := B) false)) (cons' (tag.prod (const (encOut := B) true)) (const []))
  exact (sat_under_poly.comp query).ite keep dead

theorem closed_poly : ComputableInPolyTime closed I Q := by
  let q := snd C Q
  let term {get : Input → Term} (proof : ComputableInPolyTime get I R) := close_poly.comp (id'.prod proof)
  exact (term q.fst').prod ((term q.snd'.fst').prod
    ((term q.snd'.snd'.fst').prod (term q.snd'.snd'.snd')))

private theorem admits_poly : ComputableInPolyTime
    (fun p : Quad × Lit => Ternary.admits p.1 p.2.1 (!p.2.2)) (encPair Q L) B := by
  let k := fst Q L
  let l := snd Q L
  have bit := bool_not.comp l.snd'
  have maskFor := mask_poly.comp ((k.prod l.fst').prod bit)
  exact contains (const (encOut := encList M) Ternary.thinMasks) maskFor

theorem thin_facts_poly : ComputableInPolyTime thinFacts Q R := by
  unfold thinFacts
  exact filterWithInput (test := fun (q : Quad) (l : Lit) => !Ternary.admits q l.1 (!l.2))
    (signed_alphabet_poly.comp names_poly) (bool_not.comp admits_poly)

private abbrev J₁ := encPair I L
private abbrev J₂ := encPair J₁ L
private abbrev J₃ := encPair J₂ L
private abbrev J₄ := encPair J₃ L

theorem all_denied_poly : ComputableInPolyTime (fun p : Input => allDenied p.1 p.2) I B := by
  let b₃ := fst J₃ L
  let b₂ := b₃.fst'
  let b₁ := b₂.fst'
  let bg := b₁.fst'.fst'
  let l := b₁.snd'
  let m := b₂.snd'
  let n := b₃.snd'
  let o := snd J₃ L
  let flipWith {f : (((Input × Lit) × Lit) × Lit) × Lit → Lit} (proof : ComputableInPolyTime f J₄ L) := flip_poly.comp proof
  let assumptions := cons' (flipWith l) (cons' (flipWith m) (cons' (flipWith n) (cons' (flipWith o) (const []))))
  have atFour := sat_under_poly.comp (bg.prod assumptions)
  let q₃ := (fst J₂ L).fst'.fst'.snd'
  have atThree := anyWithInput
    (test := fun (p : ((Input × Lit) × Lit) × Lit) o =>
      satUnder p.1.1.1.1 [flip p.1.1.2,flip p.1.2,flip p.2,flip o])
    q₃.snd'.snd'.snd' atFour
  let q₂ := (fst J₁ L).fst'.snd'
  have atTwo := anyWithInput
    (test := fun (p : (Input × Lit) × Lit) n => p.1.1.2.2.2.2.any fun o =>
      satUnder p.1.1.1 [flip p.1.2,flip p.2,flip n,flip o])
    q₂.snd'.snd'.fst' atThree
  let q₁ := (fst I L).snd'
  have atOne := anyWithInput
    (test := fun (p : Input × Lit) m => p.1.2.2.2.1.any fun n => p.1.2.2.2.2.any fun o =>
      satUnder p.1.1 [flip p.2,flip m,flip n,flip o])
    q₁.snd'.fst' atTwo
  exact anyWithInput (test := fun p l =>
      p.2.2.1.any fun m => p.2.2.2.1.any fun n => p.2.2.2.2.any fun o =>
        satUnder p.1 [flip l,flip m,flip n,flip o])
    (snd C Q).fst' atOne

private theorem thin_term_poly : ComputableInPolyTime (fun p : Quad × Term => thinTerm p.1 p.2)
    (encPair Q R) R := by
  let F := encPair Q R
  unfold thinTerm
  exact filterWithInput (test := fun (p : Quad × Term) (l : Lit) => Ternary.admits p.1 l.1 (!l.2))
    (snd Q R) (admits_poly.comp ((fst F L).fst'.prod (snd F L)))

theorem thin_quad_poly : ComputableInPolyTime thinQuad Q Q := by
  let q := id' (encIn := Q)
  let factor {get : Quad → Term} (proof : ComputableInPolyTime get Q R) := thin_term_poly.comp (q.prod proof)
  exact (factor q.fst').prod ((factor q.snd'.fst').prod
    ((factor q.snd'.snd'.fst').prod (factor q.snd'.snd'.snd')))

attribute [local irreducible] thinFacts thinQuad allDenied in
theorem obstruction_poly : ComputableInPolyTime obstruction I B := by
  let q := snd C Q
  have active := allWithInput (test := fun (_ : Input) t => !conflict t) (terms_poly.comp q)
    (bool_not.comp (conflict_poly.comp (snd I R)))
  have allowed := listAppend' (fst C Q) (units_poly.comp (thin_facts_poly.comp q))
  exact bool_and' active (all_denied_poly.comp (allowed.prod (thin_quad_poly.comp q)))

attribute [local irreducible] obstruction satUnder closed Ternary.summary in
theorem synth_poly : ComputableInPolyTime synth I O := by
  have chosen : ComputableInPolyTime (fun p : Input => if obstruction p then none else
      some (Ternary.summary p.2)) I O :=
    obstruction_poly.ite (const none) ((optionSome C).comp (Ternary.summary_poly.comp (snd C Q)))
  have ready := (computableInPolyTime_all_length_le 2).comp (fst C Q)
  have base := sat_under_poly.comp ((fst C Q).prod (const []))
  have build := chosen.comp ((fst C Q).prod closed_poly)
  exact ready.ite (base.ite build (const (some []))) (const none)

end CanonicalResidual.FourCube.Relative
