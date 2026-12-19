import ResidualNAEQuadraticCliqueSymmetricPairCountExtrema
import ResidualNAEQuadraticCliqueSymmetricPairTernaryNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.ClassCounts

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 230000
set_option maxRecDepth 18000
attribute [local irreducible] ComputableInPolyTime

private abbrev I := encIntBin
private abbrev N := encNat
private abbrev U := encUnary
private abbrev B := encBool
private abbrev K := encKey
private abbrev Q := encPair K K
private abbrev Ks := encList K
private abbrev Ws := encList encCoupling
private abbrev C := encPair Ks Ks
private abbrev V := encPair (encPair I I) (encPair I (encPair I I))
private abbrev M := encPair C V
private abbrev X := List Coupling × List Key
private abbrev D := encPair Ws Ks
private abbrev Y := (List Coupling × List Coupling) × List Key
private abbrev W := encPair Ws Ws
private abbrev R := encPair W Ks
private abbrev E := encEnergy

private theorem bias_poly : ComputableInPolyTime
    (fun p : List Coupling × (Key × Key) => bias p.1 p.2.1 p.2.2) (encPair Ws Q) I :=
  intBin_sub' parallel_poly crossed_poly

private theorem penalty_poly : ComputableInPolyTime
    (fun p : List Coupling × Key => penalty p.1 p.2) (encPair Ws K) I :=
  intBin_mul' (const (-2)) lock_poly

private theorem observed_poly : ComputableInPolyTime (fun p : X => observed p.1 p.2) D Ws := by
  let pq := snd D Q
  let w := bias_poly.comp ((fst D Q).fst'.prod pq)
  let k := edge_poly.comp (pq.fst'.fst'.prod pq.snd'.fst')
  exact mapWithInput (f := fun (p : X) (pq : Key × Key) => uniformRow (bias p.1 pq.1 pq.2) (pq.1.1,pq.2.1))
    ((pairs_poly K).comp (snd Ws Ks)) (k.prod w)

private theorem first_poly : ComputableInPolyTime first Ks K :=
  listGetDWithInput id' (const (encOut := U) 0) (0,0)

private theorem second_poly : ComputableInPolyTime second Ks K :=
  listGetDWithInput id' (const (encOut := U) 1) (0,0)

private theorem same_class_poly :
    ComputableInPolyTime (fun p : Y × Key => sameClass p.1.1.1 p.1.1.2 p.1.2 p.2) (encPair R K) B := by
  let data := fst R K
  let p := snd R K
  let a := first_poly.comp data.snd'
  let names := (map (fst N N)).comp data.snd'
  let target := data.fst'.snd'.prod names
  let twin := TwoClasses.twins_poly.comp (target.prod (a.fst'.prod p.fst'))
  let old := penalty_poly.comp (data.fst'.fst'.prod a)
  let new := penalty_poly.comp (data.fst'.fst'.prod p)
  exact bool_and' (beq old new) twin

private theorem split_poly : ComputableInPolyTime (fun p : X => split p.1 p.2) D C := by
  let ns := snd W Ks
  have l := filterWithInput (test := fun (p : Y) q => sameClass p.1.1 p.1.2 p.2 q) ns same_class_poly
  have r := filterWithInput (test := fun (p : Y) q => !(sameClass p.1.1 p.1.2 p.2 q))
    ns (bool_not.comp same_class_poly)
  have prepare : ComputableInPolyTime (fun p : X => ((p.1,observed p.1 p.2),p.2)) D R :=
    ((fst Ws Ks).prod observed_poly).prod (snd Ws Ks)
  exact ((l.prod r).comp prepare).of_enc_eq (fun _ => rfl)

private theorem rates_poly : ComputableInPolyTime
    (fun p : (List Coupling × List Coupling) × Classes => rates p.1.1 p.1.2 p.2.1 p.2.2)
    (encPair W C) V := by
  let raw := fst W C
  let cs := snd W C
  let a := first_poly.comp cs.fst'
  let b := first_poly.comp cs.snd'
  let a₂ := second_poly.comp cs.fst'
  let b₂ := second_poly.comp cs.snd'
  let da := penalty_poly.comp (raw.fst'.prod a)
  let db := penalty_poly.comp (raw.fst'.prod b)
  let aa := TwoClasses.lookup_poly.comp (raw.snd'.prod (a.fst'.prod a₂.fst'))
  let bb := TwoClasses.lookup_poly.comp (raw.snd'.prod (b.fst'.prod b₂.fst'))
  let ab := TwoClasses.lookup_poly.comp (raw.snd'.prod (a.fst'.prod b.fst'))
  exact (da.prod db).prod (aa.prod (bb.prod ab))

theorem discover_poly : ComputableInPolyTime (fun p : X => discover p.1 p.2) D M := by
  have prepare : ComputableInPolyTime (fun p : X => ((p.1,observed p.1 p.2),split p.1 p.2))
      D (encPair W C) := ((fst Ws Ks).prod observed_poly).prod split_poly
  exact (split_poly.prod (rates_poly.comp prepare)).of_enc_eq (fun _ => rfl)

private theorem diagonal_poly : ComputableInPolyTime (fun p : Model × Key => diagonal p.1 p.2)
    (encPair M K) I := by
  let m := fst M K
  exact (contains m.fst'.fst' (snd M K)).ite m.snd'.fst'.fst' m.snd'.fst'.snd'

private theorem interaction_poly : ComputableInPolyTime
    (fun p : Model × (Key × Key) => interaction p.1 p.2.1 p.2.2) (encPair M Q) I := by
  let m := fst M Q
  let pq := snd M Q
  let x := contains m.fst'.fst' pq.fst'
  let y := contains m.fst'.fst' pq.snd'
  let ws := m.snd'.snd'
  exact x.ite (y.ite ws.fst' ws.snd'.snd') (y.ite ws.snd'.snd' ws.snd'.fst')

theorem fits_poly : ComputableInPolyTime (fun p : X × Model => fits p.1.1 p.1.2 p.2)
    (encPair D M) B := by
  let H := encPair D M
  let d := fst H K
  let p := snd H K
  let actual := penalty_poly.comp (d.fst'.fst'.prod p)
  let expect := diagonal_poly.comp (d.snd'.prod p)
  let source := (fst D M).snd'
  have diag := allWithInput (test := fun (q : X × Model) p => penalty q.1.1 p == diagonal q.2 p)
    source (beq actual expect)
  let b := fst H Q
  let pq := snd H Q
  let act := bias_poly.comp (b.fst'.fst'.prod pq)
  let pat := interaction_poly.comp (b.snd'.prod pq)
  have off := allWithInput (test := fun (q : X × Model) (pq : Key × Key) =>
    bias q.1.1 pq.1 pq.2 == interaction q.2 pq.1 pq.2) ((pairs_poly K).comp source) (beq act pat)
  exact bool_and' diag off

theorem score_poly : ComputableInPolyTime (fun q : Model × (Counts × Counts) => score q.1 q.2.1 q.2.2)
    (encPair M Q) I := by
  let w := (fst M Q).snd'
  let a := (snd M Q).fst'
  let b := (snd M Q).snd'
  let calcStats := fun {γ : Type} {enc : γ ↪ List Bool} {f : γ → Counts}
      (run : ComputableInPolyTime f enc K) =>
    let p := intBin_natCast.comp run.fst'
    let q := intBin_natCast.comp run.snd'
    (intBin_sub' p q).prod (intBin_add' p q)
  let sa := calcStats a
  let sb := calcStats b
  let ca := w.snd'.fst'
  let cb := w.snd'.snd'.fst'
  let cc := w.snd'.snd'.snd'
  let da := intBin_sub' w.fst'.fst' ca
  let db := intBin_sub' w.fst'.snd' cb
  let a0 := intBin_mul' da sa.snd'
  let a1 := intBin_mul' ca (intBin_mul' sa.fst' sa.fst')
  let b0 := intBin_mul' db sb.snd'
  let b1 := intBin_mul' cb (intBin_mul' sb.fst' sb.fst')
  let c := intBin_mul' (intBin_mul' (intBin_mul' (const 2) cc) sa.fst') sb.fst'
  refine (intBin_add' (intBin_add' (intBin_add' (intBin_add' a0 a1) b0) b1) c).of_enc_eq ?_
  intro x
  apply congrArg I
  simp only [score,linear,active,pow_two,Function.comp_apply]

private theorem net_choices_poly : ComputableInPolyTime
    (fun p : Nat × Int => netChoices p.1 p.2) (encPair U I) (encList K) := by
  let size := fst U I
  let range := unary_range' (unary_add' (unary_mul' (const 2) size) (const 1))
  let input := fst (encPair U I) U
  let j := snd (encPair U I) U
  let pos := unary_sub' j input.fst'
  let neg := unary_sub' input.fst' j
  let half := unary_div' (unary_sub' (unary_sub' input.fst' pos) neg) (const 2)
  let extra := ite_decide (intBin_lt' input.snd' (const 0)) half (const 0)
  let a := unary_to_binary.comp (unary_add' pos extra)
  let b := unary_to_binary.comp (unary_add' neg extra)
  exact mapWithInput (f := fun (p : Nat × Int) j => netChoice p.1 p.2 j) range (a.prod b)

theorem net_reaches_poly : ComputableInPolyTime
    (fun x : Model × Int => netReaches x.1 x.2) (encPair M I) B := by
  let H := encPair M I
  let before := (fst (encPair H K) K).fst'
  let a := (fst (encPair H K) K).snd'
  let b := snd (encPair H K) K
  let value := score_poly.comp (before.fst'.prod (a.prod b))
  let mR := (fst H K).fst'
  let mL := fst M I
  let wl := mL.snd'
  let wr := mR.snd'
  let right := net_choices_poly.comp
    (((length_list K).comp mR.fst'.snd').prod (intBin_sub' wr.fst'.snd' wr.snd'.snd'.fst'))
  let left := net_choices_poly.comp
    (((length_list K).comp mL.fst'.fst').prod (intBin_sub' wl.fst'.fst' wl.snd'.fst'))
  have inner := anyWithInput (test := fun (p : (Model × Int) × Counts) q => decide (score p.1.1 p.2 q ≤ p.1.2))
    right (intBin_le' value before.snd')
  exact anyWithInput (test := fun (p : Model × Int) a =>
    (netChoices p.1.1.2.length (rightRate p.1)).any fun b => decide (score p.1 a b ≤ p.2)) left inner

theorem recognize_with_net_counts_poly : ComputableInPolyTime recognizeWithNetCounts E (encOption E) := by
  let found := fits_poly.comp ((id' (encIn := D)).prod discover_poly)
  let seen := net_reaches_poly.comp (discover_poly.prod (const (-1)))
  exact recognize_with_poly (bool_or' (bool_and' found (bool_not.comp seen))
    (bool_or' RootDebit.Peel.iterated_check_poly TernaryProfile.profile_check_poly))

#print axioms discover_poly
#print axioms fits_poly
#print axioms score_poly
#print axioms net_reaches_poly
#print axioms recognize_with_net_counts_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.ClassCounts
