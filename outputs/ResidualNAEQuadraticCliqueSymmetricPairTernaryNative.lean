import ResidualNAEQuadraticCliqueSymmetricPairTernaryStorage
import ResidualNAEQuadraticCliqueSymmetricPairTernaryBridge
import ResidualNAEQuadraticCliqueSymmetricPairPeelNative
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.TernaryProfile

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)

set_option maxHeartbeats 3300000
set_option maxRecDepth 18000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev I := encIntBin
private abbrev B := encBool
private abbrev K := encKey
private abbrev S := encFinEnum Spin
private abbrev T := encTable
private abbrev F := encFactor
private abbrev Fs := encList F
private abbrev Ns := encList N
private abbrev D := encState
private abbrev P := encPair D N
private abbrev O := encOption D
private abbrev Coordinates := Nat × Nat × Nat
private abbrev Triple := Spin × Spin × Spin
private abbrev Args := List Factor × Coordinates
private abbrev C := encPair N (encPair N N)
private abbrev H := encPair S (encPair S S)
private abbrev A := encPair Fs C
private abbrev J := encPair A H
private abbrev Uv := encPair S S
private abbrev M := encPair A Uv

private theorem value_poly : ComputableInPolyTime (fun p : Table × (Spin × Spin) => value p.1 p.2.1 p.2.2)
    (encPair T Uv) I := by
  let t := fst T Uv
  let x := (snd T Uv).fst'
  let y := (snd T Uv).snd'
  let x0 := beq x (const 0)
  let y0 := beq y (const 0)
  refine (x0.ite (y0.ite t.fst' t.snd'.fst')
    (y0.ite t.snd'.snd'.fst' ((beq x y).ite t.snd'.snd'.snd'.fst' t.snd'.snd'.snd'.snd'))).of_enc_eq ?_
  intro p
  simp [value]

private theorem pinned_poly : ComputableInPolyTime
    (fun p : (Coordinates × Triple) × Nat => pinned p.1.1.1 p.1.1.2.1 p.1.1.2.2
      p.1.2.1 p.1.2.2.1 p.1.2.2.2 p.2) (encPair (encPair C H) N) S := by
  let q := fst (encPair C H) N
  let i := snd (encPair C H) N
  let atP := beq i q.fst'.fst'
  let atX := beq i q.fst'.snd'.fst'
  let atY := beq i q.fst'.snd'.snd'
  refine (atP.ite q.snd'.fst' (atX.ite q.snd'.snd'.fst'
    (atY.ite q.snd'.snd'.snd' (const 0)))).of_enc_eq ?_
  intro p
  simp [pinned]

private def score (p : Args × Triple) : Int :=
  total p.1.1 (pinned p.1.2.1 p.1.2.2.1 p.1.2.2.2 p.2.1 p.2.2.1 p.2.2.2)

private theorem score_poly : ComputableInPolyTime score J I := by
  let ctx := fst J F
  let r := snd J F
  let args := ctx.fst'.snd'.prod ctx.snd'
  let left := pinned_poly.comp (args.prod r.fst'.fst')
  let right := pinned_poly.comp (args.prod r.fst'.snd')
  let term := value_poly.comp (r.snd'.prod (left.prod right))
  exact intBin_sum.comp (mapWithInput (f := fun (p : Args × Triple) r =>
    cost (pinned p.1.2.1 p.1.2.2.1 p.1.2.2.2 p.2.1 p.2.2.1 p.2.2.2) r) (fst A H).fst' term)

private theorem least_poly {γ : Type} {code : γ ↪ List Bool} {a b : γ → Int}
    (ha : ComputableInPolyTime a code I) (hb : ComputableInPolyTime b code I) :
    ComputableInPolyTime (fun p => min (a p) (b p)) code I := by
  simpa only [min_def] using ite_decide (intBin_le' ha hb) ha hb

private theorem local_minimum_poly : ComputableInPolyTime
    (fun p : Args × (Spin × Spin) => localMinimum p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 p.2.1 p.2.2)
    M I := by
  let v (s : Spin) := score_poly.comp ((fst A Uv).prod ((const (encOut := S) s).prod (snd A Uv)))
  exact least_poly (v 0) (least_poly (v 1) (v 2))

private theorem profile_poly : ComputableInPolyTime
    (fun p : Args => profile p.1 p.2.1 p.2.2.1 p.2.2.2) A T := by
  let lookup (u v : Spin) := local_minimum_poly.comp
    ((id' (encIn := A)).prod (const (encOut := Uv) (u,v)))
  exact (lookup 0 0).prod ((lookup 0 1).prod ((lookup 1 0).prod ((lookup 1 1).prod (lookup 1 2))))

private theorem live_poly : ComputableInPolyTime live Fs Ns := by
  let r := snd Fs F
  let ends := cons' r.fst'.fst' (cons' r.fst'.snd' (const []))
  let rows := flatMapWithInput (f := fun (_ : List Factor) (r : Factor) => [r.1.1,r.1.2]) id' ends
  let ctx := fst (encPair Fs N) N
  exact eraseDupsByWithInput (r := fun (_ : List Factor) x y => x == y)
    rows (beq ctx.snd' (snd (encPair Fs N) N))

private theorem touches_poly : ComputableInPolyTime (fun p : (State × Nat) × Factor => touches p.1.2 p.2)
    (encPair P F) B := by
  let label := (fst P F).snd'
  let f := (snd P F).fst'
  exact bool_or' (beq f.fst' label) (beq f.snd' label)

private theorem incident_poly : ComputableInPolyTime (fun p : State × Nat => incident p.1.2 p.2) P Fs :=
  filterWithInput (test := fun (p : State × Nat) r => touches p.2 r) (fst D N).snd' touches_poly

private theorem outside_poly : ComputableInPolyTime (fun p : State × Nat => outside p.1.2 p.2) P Fs :=
  filterWithInput (test := fun (p : State × Nat) r => !(touches p.2 r))
    (fst D N).snd' (bool_not.comp touches_poly)

private theorem neighbors_poly : ComputableInPolyTime
    (fun p : State × Nat => neighbors (incident p.1.2 p.2) p.2) P Ns :=
  filterWithInput (test := fun (p : State × Nat) (q : Nat) => q != p.2)
    (live_poly.comp incident_poly) (bool_not.comp (beq (snd P N) (fst P N).snd'))

private def smallEliminate (p : State × Nat) : Option State :=
  let on := incident p.1.2 p.2
  let rest := outside p.1.2 p.2
  let ns := neighbors on p.2
  let x := ns.getD 0 0
  let y := ns.getD 1 0
  if ns.length = 0 then some (p.1.1 + localMinimum on p.2 p.2 p.2 0 0,rest)
  else if ns.length = 1 then some (p.1.1,((x,x),profile on p.2 x x)::rest)
  else if ns.length = 2 then some (p.1.1,((x,y),profile on p.2 x y)::rest)
  else none

private theorem small_eliminate_eq (p : State × Nat) : smallEliminate p = eliminate p.1 p.2 := by
  dsimp only [smallEliminate,eliminate]
  generalize neighbors (incident p.1.2 p.2) p.2 = ns
  rcases ns with _ | ⟨x,_ | ⟨y,_ | ⟨z,zs⟩⟩⟩
  all_goals rfl

theorem eliminate_poly : ComputableInPolyTime (fun p : State × Nat => eliminate p.1 p.2) P O := by
  let root := snd D N
  let base := (fst D N).fst'
  let len := length_list_binary' neighbors_poly
  let x := listGetDWithInput neighbors_poly (const (encOut := encUnary) 0) 0
  let y := listGetDWithInput neighbors_poly (const (encOut := encUnary) 1) 0
  let vac := local_minimum_poly.comp ((incident_poly.prod (root.prod (root.prod root))).prod
    (const (encOut := Uv) (0,0)))
  let single := profile_poly.comp (incident_poly.prod (root.prod (x.prod x)))
  let double := profile_poly.comp (incident_poly.prod (root.prod (x.prod y)))
  let c0 := (optionSome D).comp ((intBin_add' base vac).prod outside_poly)
  let c1 := (optionSome D).comp (base.prod (cons' ((x.prod x).prod single) outside_poly))
  let c2 := (optionSome D).comp (base.prod (cons' ((x.prod y).prod double) outside_poly))
  refine ((beq len (const 0)).ite c0
    ((beq len (const 1)).ite c1 ((beq len (const 2)).ite c2 (const none)))).of_enc_eq ?_
  intro p
  simp [← small_eliminate_eq,smallEliminate]

theorem next_poly : ComputableInPolyTime next D O :=
  findSome_poly (offer := eliminate) (live_poly.comp (snd I Fs)) eliminate_poly

theorem step_poly : ComputableInPolyTime step D D := optionGetDWithInput next_poly id'

theorem run_poly : ComputableInPolyTime run D D := by
  let n : PolyBounded (fun s : State => (D s).length) (fun s => (D s).length) := PolyBounded.self
  let bits := ((PolyBounded.const 12).mul n).add (.const 3)
  let count := (PolyBounded.const 3).mul n
  let row := ((PolyBounded.const 1000).mul n).add (.const 250)
  let double (f : State → Nat) (wit : PolyBounded (fun s => (D s).length) f) :=
    ((PolyBounded.const 2).mul wit).add (.const 1)
  have cap : PolyBounded (fun s : State => (D s).length) (fun s => storageCap (D s).length) :=
    (double _ bits).add (count.mul (double _ row))
  let fuel := unary_mul' (const 2) ((length_list F).comp (snd I Fs))
  exact iterateWith (par := id) (step := fun (_ : State) s => step s) id' fuel id'
    (step_poly.comp (snd D D)) cap (fun s i hi => storage_reachable s i hi)

theorem minimum_value_poly : ComputableInPolyTime minimumValue D (encOption I) :=
  ((listIsEmpty' F).comp run_poly.snd').ite ((optionSome I).comp run_poly.fst') (const none)

private abbrev Ws := encList encCoupling
private abbrev Ks := encList K
private abbrev G := encPair Ws Ks
private abbrev Q := encPair K K
private abbrev E := encEnergy

private theorem unary_factor_poly : ComputableInPolyTime
    (fun p : List Coupling × Key => unaryFactor p.1 p.2) (encPair Ws K) F := by
  let label := (snd Ws K).fst'
  let u := intBin_mul' (const (-2)) lock_poly
  exact (label.prod label).prod ((const 0).prod ((const 0).prod (u.prod (u.prod u))))

private theorem bias_poly : ComputableInPolyTime
    (fun p : List Coupling × (Key × Key) => bias p.1 p.2.1 p.2.2) (encPair Ws Q) I :=
  intBin_sub' parallel_poly crossed_poly

private theorem bond_factor_poly : ComputableInPolyTime
    (fun p : List Coupling × (Key × Key) => bondFactor p.1 p.2) (encPair Ws Q) F := by
  let p := snd Ws Q
  let u := intBin_mul' (const 2) bias_poly
  exact (p.fst'.fst'.prod p.snd'.fst').prod
    ((const 0).prod ((const 0).prod ((const 0).prod (u.prod (intBin_neg.comp u)))))

theorem input_poly : ComputableInPolyTime (fun p : List Coupling × List Key => input p.1 p.2) G D := by
  let roster := snd Ws Ks
  let diagonal := mapWithInput (f := fun (p : List Coupling × List Key) r => unaryFactor p.1 r)
    roster (unary_factor_poly.comp ((fst G K).fst'.prod (snd G K)))
  let args := (fst G Q).fst'.prod (snd G Q)
  let bonds := filterWithInput
    (test := fun (p : List Coupling × List Key) (pq : Key × Key) => bias p.1 pq.1 pq.2 != 0)
    ((pairs_poly K).comp roster) (bool_not.comp (beq (bias_poly.comp args) (const 0)))
  let off := mapWithInput (f := fun (p : List Coupling × List Key) pq => bondFactor p.1 pq)
    bonds (bond_factor_poly.comp args)
  exact (const 0).prod (listAppend' diagonal off)

theorem profile_check_poly : ComputableInPolyTime (fun p : List Coupling × List Key => profileCheck p.1 p.2) G B :=
  optionElimWithInput (body := fun _ m => decide (0 ≤ m)) (minimum_value_poly.comp input_poly)
    (const false) (intBin_le' (const 0) (snd G I))

theorem recognize_with_profiles_poly : ComputableInPolyTime recognizeWithProfiles E (encOption E) :=
  recognize_with_poly (bool_or' RootDebit.Peel.iterated_check_poly profile_check_poly)

theorem profile_complete_of_width_two {es : List Coupling} {ps : List Key}
    (nd : (DensePairs.SoftLock.PairBand.endpoints ps).Nodup)
    (width : CanonicalResidual.ProjectionWidth.ChoicePair.WidthGraph.WidthTwo
      (live (input es ps).2).toFinset (adjacent (input es ps).2)) :
    profileCheck es ps = true ↔ ∀ a, 0 ≤ defectEnergy es ps a := by
  obtain ⟨m,hit⟩ := width_two_resolved (input es ps) width
  exact profile_complete_when_resolved nd hit

#print axioms eliminate_poly
#print axioms run_poly
#print axioms minimum_value_poly
#print axioms input_poly
#print axioms profile_check_poly
#print axioms recognize_with_profiles_poly
#print axioms profile_complete_of_width_two

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.TernaryProfile
