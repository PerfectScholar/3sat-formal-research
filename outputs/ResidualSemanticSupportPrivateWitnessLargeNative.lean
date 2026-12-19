import ResidualSemanticSupportPrivateWitnessLarge
import ResidualBinaryFramePolynomialNative

namespace CanonicalResidual.SemanticSupport.PrivateWitness.Phases.Large

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open TwoTerminal (Names)
open PhaseJoin.Cofactor.HornBlock.Orientation (checks checks_poly)

set_option maxHeartbeats 1900000
set_option maxRecDepth 18500
attribute [local irreducible] ComputableInPolyTime

private abbrev C := encCNF
private abbrev N := encNat
private abbrev Ns := encList N
private abbrev Item := encPair C (encOption Ns)
private abbrev Memo := encList Item
private abbrev Q := encPair C (encPair Ns Ns)
private abbrev ProfileCode := encPair Q Memo
private abbrev Answer := encOption Ns
private abbrev Query := encOption Answer
private abbrev R := BatchBinary.encRow

private theorem checkedWord_poly : ComputableInPolyTime
    (fun p : CNF Nat × Names => if p.1.eval p.2.contains then some p.2 else none)
    (encPair C Ns) Answer := by
  let s := encPair C Ns
  have test := CNF.computableInPolyTime_eval (σ := fun (p : CNF Nat × Names) => p.2.contains)
    (fst C Ns) (contains (fst s N).snd' (snd s N))
  exact test.ite ((optionSome Ns).comp (snd C Ns)) (const none)

attribute [local irreducible] checks BinaryFrameMonomials.center in
theorem orient_poly : ComputableInPolyTime orient C Answer := by
  unfold orient
  exact (checkedWord_poly.comp ((id' (encIn := C)).prod BinaryFrameMonomials.center_poly)).comp checks_poly

theorem paint_poly : ComputableInPolyTime (fun p : Names × CNF Nat => paint p.1 p.2)
    (encPair Ns C) C :=
  PolarityChange.formula_poly (mask := List.contains) (contains (fst Ns N) (snd Ns N))

attribute [local irreducible] paint in
theorem mask_word_poly : ComputableInPolyTime (fun p : Names × CNF Nat => maskWord p.1 p.2)
    (encPair Ns C) Ns := by
  let seed := encPair Ns C
  let scene := encPair Ns (encPair C Ns)
  let input := fst scene N
  let v := snd scene N
  let good := contains input.snd'.snd' v
  let invert := contains input.fst' v
  have scan := filterWithInput
    (test := fun (p : Names × (CNF Nat × Names)) v => PolarityChange.assignment p.1.contains p.2.2.contains v)
    ((CNF.computableInPolyTime_distinctVars N).comp (snd Ns (encPair C Ns)).fst')
    (invert.ite (bool_not.comp good) good)
  have force := HornSAT.computableInPolyTime_forced.comp paint_poly
  unfold maskWord
  exact scan.comp ((fst Ns C).prod ((snd Ns C).prod force))

attribute [local irreducible] maskWord in
theorem horn_pick_poly : ComputableInPolyTime (fun p : Names × CNF Nat => hornPick p.1 p.2)
    (encPair Ns C) Answer := by
  unfold hornPick
  exact checkedWord_poly.comp ((snd Ns C).prod mask_word_poly)

attribute [local irreducible] BinaryFrameMonomials.center in
theorem binary_pick_poly : ComputableInPolyTime binaryPick C Answer := by
  unfold binaryPick
  exact checkedWord_poly.comp ((id' (encIn := C)).prod BinaryFrameMonomials.center_poly)

theorem binary_poly : ComputableInPolyTime binary C encBool := by
  unfold binary
  exact allWithInput (id' (encIn := C))
    (unary_le' ((length_list BatchBinary.encLit).comp (snd C R)) (const 2))

attribute [local irreducible] binary binaryPick orient hornPick pick in
theorem local_query_poly (k : Nat) : ComputableInPolyTime (localQuery k) C Query := by
  let few := unary_le' ((length_list N).comp (CNF.computableInPolyTime_distinctVars N)) (const k)
  let bounded := few.ite ((optionSome Answer).comp (pick_poly k)) (const none)
  let fromMask := (optionSome Answer).comp
    (horn_pick_poly.comp ((snd C Ns).prod (fst C Ns)))
  let other := optionElimWithInput (body := fun (g : CNF Nat) mask => some (hornPick mask g))
    orient_poly bounded fromMask
  apply (binary_poly.ite ((optionSome Answer).comp binary_pick_poly) other).of_enc_eq
  intro g
  by_cases b : binary g = true <;> cases h : orient g <;> simp [localQuery,b,h,Function.comp_apply]

attribute [local irreducible] localQuery hornPick in
theorem dispatch_poly (k : Nat) : ComputableInPolyTime
    (fun p : Option Names × CNF Nat => dispatch k p.1 p.2) (encPair Answer C) Query := by
  let input := fst (encPair Answer C) Ns
  let run := optionElimWithInput (body := fun (p : Option Names × CNF Nat) mask => some (hornPick mask p.2))
    (fst Answer C) ((local_query_poly k).comp (snd Answer C))
    ((optionSome Answer).comp (horn_pick_poly.comp ((snd (encPair Answer C) Ns).prod input.snd')))
  apply run.of_enc_eq
  intro p
  cases h : p.1 <;> simp [dispatch,Function.comp_apply]

attribute [local irreducible] dispatch in
theorem save_poly (k : Nat) : ComputableInPolyTime
    (fun p : Option Names × List (CNF Nat) => save k p.1 p.2) (encPair Answer (encList C)) Memo := by
  let context := encPair Answer (encList C)
  let data := encPair context C
  let item := snd context C
  let answer := (dispatch_poly k).comp ((fst context C).fst'.prod item)
  have list := optionElimWithInput
    (body := fun (p : (Option Names × List (CNF Nat)) × CNF Nat) w => [(p.2,w)])
    answer (const [])
    (cons' ((fst data Answer).snd'.prod (snd data Answer)) (const []))
  have same (p : (Option Names × List (CNF Nat)) × CNF Nat) :
      (dispatch k p.1.1 p.2).elim [] (fun w => [(p.2,w)]) =
        ((dispatch k p.1.1 p.2).map (fun w => (p.2,w))).toList := by
    cases dispatch k p.1.1 p.2 <;> rfl
  unfold save
  exact flatMapWithInput (snd Answer (encList C))
    (list.of_enc_eq (fun p => congrArg Memo (same p).symm))

attribute [local irreducible] keys orient save in
theorem make_poly (k : Nat) : ComputableInPolyTime (make k) Q (encOption ProfileCode) := by
  let Fs := encList C
  let base := encPair Q Fs
  let Source := encPair base Memo
  let f := snd Q Fs
  have flat : ComputableInPolyTime (fun fs : List (CNF Nat) => fs.flatten) Fs C :=
    flatten R
  let shared := orient_poly.comp (flat.comp f)
  let kept := (save_poly k).comp (shared.prod f)
  let root := fst base Memo
  let found := snd base Memo
  let countFound := (length_list Item).comp found
  let countKeys := (length_list C).comp root.snd'
  let same := beq countFound countKeys
  have returnIt := (optionSome ProfileCode).comp (root.fst'.prod found)
  have machine := same.ite returnIt (const none)
  apply ((machine.comp ((id' (encIn := base)).prod kept)).comp
    ((id' (encIn := Q)).prod keys_poly)).of_enc_eq
  intro req
  change (encOption ProfileCode) (make k req) = (encOption ProfileCode)
    (if (save k (orient (keys req).flatten) (keys req)).length == (keys req).length
      then some (req,save k (orient (keys req).flatten) (keys req)) else none)
  simp [make]

end CanonicalResidual.SemanticSupport.PrivateWitness.Phases.Large
