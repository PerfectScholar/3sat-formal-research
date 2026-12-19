import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitTwoArmModel

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.TwoArmObjective

open OneSidedObjective Cslib Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
attribute [local irreducible] ComputableInPolyTime

abbrev ThresholdModel := Model × Int
abbrev ProjectionRequest := ThresholdModel × Nat
abbrev Coeffs := Int × Int × Int
abbrev LocalNames := (Model × Nat) × (Nat × Nat)

def localCoeffs (p : LocalNames) : Coeffs :=
  (localDiag p.1.1 p.1.2,coeff p.1.1 p.1.2 p.2.1,coeff p.1.1 p.1.2 p.2.2)

def closureCheck (p : Coeffs) : Bool :=
  (f11 p.1 p.2.1 p.2.2+f1m p.1 p.2.1 p.2.2) == (2*(f10 p.1 p.2.1+f10 p.1 p.2.2-f00 p.1))

def closesFor (p : LocalNames) : Bool := closureCheck (localCoeffs p)

def candidate (p : Model × Nat) : LocalNames :=
  let names := activeNeighbors p.1 p.2
  (p,names.headD 0,names.tail.headD 0)

def twoCheck (p : Model × Nat) : Bool :=
  (activeNeighbors p.1 p.2).length == 2 && closesFor (candidate p)

def tryProjection (p : ProjectionRequest) : Option ThresholdModel :=
  let localQuery := candidate (p.1.1,p.2)
  if twoCheck localQuery.1 then
    some (projectModel p.1.1 p.2 localQuery.2.1 localQuery.2.2,projectThreshold p.1.1 p.2 p.1.2)
  else none

theorem two_check_exact (p : Model × Nat) :
    twoCheck p = true ↔
      ∃ v w, activeNeighbors p.1 p.2 = [v,w] ∧ Closure (localDiag p.1 p.2) (coeff p.1 p.2 v) (coeff p.1 p.2 w) := by
  generalize he : activeNeighbors p.1 p.2 = ns
  cases ns with
  | nil => simp [twoCheck,he]
  | cons v ns =>
    cases ns with
    | nil => simp [twoCheck,he]
    | cons w ns =>
      cases ns with
      | nil => simp [twoCheck,he,candidate,closesFor,closureCheck,localCoeffs,Closure]
      | cons x ns => simp [twoCheck,he]

theorem try_projection_exact {p : ProjectionRequest} {out : ThresholdModel} (hit : tryProjection p = some out) :
    (∃ s : Nat → Int, Ternary s ∧ energy p.1.1 s < p.1.2) ↔
      ∃ s : Nat → Int, Ternary s ∧ energy out.1 s < out.2 := by
  have passed : twoCheck (p.1.1,p.2) = true := by
    cases he : twoCheck (p.1.1,p.2)
    · simp [tryProjection,candidate,he] at hit
    · rfl
  obtain ⟨v,w,support,h⟩ := (two_check_exact (p.1.1,p.2)).mp passed
  have output : (projectModel p.1.1 p.2 v w,projectThreshold p.1.1 p.2 p.1.2) = out := by
    simpa [tryProjection,candidate,passed,support] using hit
  rw [← output]
  exact projection_feasible support h p.1.2

private abbrev N := encNat
private abbrev I := encIntBin
private abbrev K := encKey
private abbrev D := encPair N I
private abbrev Ds := encList D
private abbrev W := encCoupling
private abbrev Ws := encList W
private abbrev M := encPair Ds Ws
private abbrev Ns := encList N
private abbrev Q := encPair M N
private abbrev R := encPair Q N
private abbrev V := encPair Q (encPair N N)
private abbrev C := encPair I (encPair I I)
private abbrev H := encPair M I
private abbrev P := encPair H N

theorem active_neighbors_poly : ComputableInPolyTime (fun p : Model × Nat => activeNeighbors p.1 p.2) Q Ns :=
  filterWithInput (test := fun (p : Model × Nat) w => coeff p.1 p.2 w != 0)
    incident_names_poly (bne coeff_poly (const 0))

private theorem local_coeffs_poly : ComputableInPolyTime localCoeffs V C := by
  let q := fst Q (encPair N N)
  let ns := snd Q (encPair N N)
  exact (local_diag_poly.comp q).prod ((coeff_poly.comp (q.prod ns.fst')).prod (coeff_poly.comp (q.prod ns.snd')))

private theorem min_zero_poly {α : Type} {E : α ↪ List Bool} {x : α → Int}
    (h : ComputableInPolyTime x E I) : ComputableInPolyTime (fun p => min 0 (x p)) E I :=
  ((intBin_le' (const 0) h).ite (const 0) h).of_enc_eq (fun p => by simp [min_def])

private theorem absolute_poly {α : Type} {E : α ↪ List Bool} {x : α → Int}
    (h : ComputableInPolyTime x E I) : ComputableInPolyTime (fun p => |x p|) E I :=
  (intBin_natCast.comp (intBin_natAbs.comp h)).of_enc_eq (fun p => by simp)

private theorem f00_poly {α : Type} {E : α ↪ List Bool} {a : α → Int}
    (ha : ComputableInPolyTime a E I) : ComputableInPolyTime (fun p => f00 (a p)) E I :=
  min_zero_poly ha

private theorem f10_poly {α : Type} {E : α ↪ List Bool} {a b : α → Int}
    (ha : ComputableInPolyTime a E I) (hb : ComputableInPolyTime b E I) :
    ComputableInPolyTime (fun p => f10 (a p) (b p)) E I :=
  min_zero_poly (intBin_sub' ha (absolute_poly hb))

private theorem f11_poly {α : Type} {E : α ↪ List Bool} {a b c : α → Int}
    (ha : ComputableInPolyTime a E I) (hb : ComputableInPolyTime b E I) (hc : ComputableInPolyTime c E I) :
    ComputableInPolyTime (fun p => f11 (a p) (b p) (c p)) E I :=
  min_zero_poly (intBin_sub' ha (absolute_poly (intBin_add' hb hc)))

private theorem f1m_poly {α : Type} {E : α ↪ List Bool} {a b c : α → Int}
    (ha : ComputableInPolyTime a E I) (hb : ComputableInPolyTime b E I) (hc : ComputableInPolyTime c E I) :
    ComputableInPolyTime (fun p => f1m (a p) (b p) (c p)) E I :=
  min_zero_poly (intBin_sub' ha (absolute_poly (intBin_sub' hb hc)))

theorem closure_check_poly : ComputableInPolyTime closureCheck C encBool := by
  let a := fst I (encPair I I)
  let bc := snd I (encPair I I)
  let left := intBin_add' (f11_poly a bc.fst' bc.snd') (f1m_poly a bc.fst' bc.snd')
  let right := intBin_mul' (const 2) (intBin_sub' (intBin_add' (f10_poly a bc.fst') (f10_poly a bc.snd')) (f00_poly a))
  exact beq left right

theorem candidate_poly : ComputableInPolyTime candidate Q V := by
  let first := (headD (encA := N) 0).comp active_neighbors_poly
  let second := (headD (encA := N) 0).comp ((listTail N).comp active_neighbors_poly)
  exact (id' (encIn := Q)).prod (first.prod second)

theorem two_check_poly : ComputableInPolyTime twoCheck Q encBool :=
  bool_and' (beq ((length_list N).comp active_neighbors_poly) (const 2))
    (closure_check_poly.comp (local_coeffs_poly.comp candidate_poly))

private theorem residual_poly : ComputableInPolyTime (fun p : Model × Nat => residual p.1 p.2) Q M :=
  contract_model_poly.comp (((id' (encIn := Q)).prod (snd M N)).prod (const 0))

private theorem scale_model_poly : ComputableInPolyTime (fun m : Model => scaleModel m 2) M M := by
  let d := fst N I
  let w := fst K I
  let ds := (map (d.prod (intBin_mul' (const 2) (snd N I)))).comp (fst Ds Ws)
  let ws := (map (w.prod (intBin_mul' (const 2) (snd K I)))).comp (snd Ds Ws)
  exact ds.prod ws

theorem project_model_poly :
    ComputableInPolyTime (fun p : LocalNames => projectModel p.1.1 p.1.2 p.2.1 p.2.2) V M := by
  let q := fst Q (encPair N N)
  let ns := snd Q (encPair N N)
  let a := local_diag_poly.comp q
  let b := coeff_poly.comp (q.prod ns.fst')
  let c := coeff_poly.comp (q.prod ns.snd')
  let db := intBin_mul' (const 2) (intBin_sub' (f10_poly a b) (f00_poly a))
  let dc := intBin_mul' (const 2) (intBin_sub' (f10_poly a c) (f00_poly a))
  let j := intBin_sub' (f11_poly a b c) (f1m_poly a b c)
  let base := scale_model_poly.comp (residual_poly.comp q)
  exact (cons' (ns.fst'.prod db) (cons' (ns.snd'.prod dc) base.fst')).prod (cons' (ns.prod j) base.snd')

private theorem project_threshold_poly :
    ComputableInPolyTime (fun p : ProjectionRequest => projectThreshold p.1.1 p.2 p.1.2) P I := by
  let h := fst H N
  let u := snd H N
  let a := local_diag_poly.comp (h.fst'.prod u)
  exact intBin_sub' (intBin_mul' (const 2) h.snd') (intBin_mul' (const 2) (f00_poly a))

theorem try_projection_poly : ComputableInPolyTime tryProjection P (encOption H) := by
  let h := fst H N
  let u := snd H N
  let q := h.fst'.prod u
  let projected := (project_model_poly.comp (candidate_poly.comp q)).prod project_threshold_poly
  exact (two_check_poly.comp q).ite ((optionSome H).comp projected) (const none)

private def good : Model := ([(0,2)],[((0,1),3),((0,2),3),((0,3),10),((3,0),-10)])
private def bad : Model := ([(0,1)],[((0,1),3),((0,2),3)])
private def extra : Model := ([(0,2)],[((0,1),3),((0,2),3),((0,3),1)])

theorem projection_controls :
    twoCheck (good,0) = true ∧ twoCheck (bad,0) = false ∧ twoCheck (extra,0) = false ∧
    modelCheck (((good,0),1),0) = false ∧ modelCheck (((good,0),1),1) = false ∧
    modelCheck (((good,0),1),-1) = false ∧
    (tryProjection ((good,0),0)).isSome = true := by decide

#print axioms two_check_exact
#print axioms try_projection_exact
#print axioms active_neighbors_poly
#print axioms closure_check_poly
#print axioms project_model_poly
#print axioms try_projection_poly
#print axioms projection_controls

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.TwoArmObjective

