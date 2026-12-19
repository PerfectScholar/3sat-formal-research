import ResidualWideRelativeCompatibilityClosure

namespace CanonicalResidual.WideRelativeCompletion.CompatibilityClosure

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Entry.Exterior (Batch Report)
open PinSummary.ExteriorScope.GuardImplicationTable (Oracle encOracle build_poly)
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch.ProjectedPins.Shared
  renaming check -> checkPins

private abbrev N := encNat
private abbrev B := encBool
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev D := encList R
private abbrev Ds := encList D
private abbrev I := encOracle
private abbrev Q := encPair I Ds
private abbrev ST := encPair I (encPair B Ds)
private abbrev Req := encPair I (encPair Ds D)
private abbrev OD := encOption D
private abbrev ODs := encOption Ds
private abbrev Answer := encOption B
private abbrev C := encCNF
private abbrev Rep := encPair (encList N) (encPair D D)
private abbrev BatchEnc := encPair C (encList Rep)

set_option maxHeartbeats 2100000

attribute [local irreducible] ComputableInPolyTime encPair encList in
theorem supports_poly : ComputableInPolyTime (fun q : Oracle × Domain × Clause Nat => supports q.1 q.2.1 q.2.2)
    (encPair I (encPair D R)) B := by
  let P := encPair I (encPair D R)
  let src := fst P R
  let joint := listAppend' (snd P R) src.snd'.snd'
  exact anyWithInput (test := fun (q : Oracle × Domain × Clause Nat) p => checkPins q.1 (p ++ q.2.2))
    (snd I (encPair D R)).fst' (ReportElimination.check_poly.comp (src.fst'.prod joint))

attribute [local irreducible] ComputableInPolyTime encPair encList in
theorem interacts_poly : ComputableInPolyTime (fun q : Oracle × Domain × Domain => interacts q.1 q.2.1 q.2.2)
    (encPair I (encPair D D)) B := by
  let P := encPair I (encPair D D)
  let work := encPair P R
  let src := fst work R
  let joint := listAppend' src.snd' (snd work R)
  let option := bool_not.comp (ReportElimination.check_poly.comp (src.fst'.fst'.prod joint))
  let one := anyWithInput (test := fun (x : (Oracle × Domain × Domain) × Clause Nat) q =>
    !checkPins x.1.1 (x.2 ++ q)) (fst P R).snd'.snd' option
  exact anyWithInput (test := fun (q : Oracle × Domain × Domain) p =>
    q.2.2.any (fun r => !checkPins q.1 (p ++ r))) (snd I (encPair D D)).fst' one

attribute [local irreducible] ComputableInPolyTime encPair encList in
theorem refine_domain_poly :
    ComputableInPolyTime (fun q : Oracle × Domains × Domain => refineDomain q.1 q.2.1 q.2.2) Req D := by
  let W := encPair Req R
  let src := fst W D
  let test := supports_poly.comp (src.fst'.fst'.prod ((snd W D).prod src.snd'))
  let all := allWithInput (test := fun (q : (Oracle × Domains × Domain) × Clause Nat) t =>
    supports q.1.1 t q.2) (fst Req R).snd'.fst' test
  exact filterWithInput (test := fun (q : Oracle × Domains × Domain) p => q.2.1.all fun t => supports q.1 t p)
    (snd I (encPair Ds D)).snd' all

attribute [local irreducible] ComputableInPolyTime encPair encList in
theorem sweep_poly : ComputableInPolyTime (fun q : Oracle × Domains => sweep q.1 q.2) Q Ds := by
  let src := fst Q D
  let args := src.fst'.prod (src.snd'.prod (snd Q D))
  exact mapWithInput (f := fun (q : Oracle × Domains) d => refineDomain q.1 q.2 d)
    (snd I Ds) (refine_domain_poly.comp args)

attribute [local irreducible] ComputableInPolyTime encPair encList in
private theorem others_poly : ComputableInPolyTime (fun q : Domains × Domain => others q.1 q.2)
    (encPair Ds D) Ds := by
  let P := encPair Ds D
  let src := fst P D
  let test := bool_not.comp (beq (snd P D) src.snd')
  exact filterWithInput (test := fun (q : Domains × Domain) d => d != q.2) (fst Ds D) test

attribute [local irreducible] ComputableInPolyTime encPair encList in
theorem neighbors_poly :
    ComputableInPolyTime (fun q : Oracle × Domains × Domain => neighbors q.1 q.2.1 q.2.2) Req Ds := by
  let src := fst Req D
  let args := src.fst'.prod (src.snd'.snd'.prod (snd Req D))
  let candidates := filterWithInput (test := fun (q : Oracle × Domains × Domain) d => interacts q.1 q.2.2 d)
    (others_poly.comp (snd I (encPair Ds D))) (interacts_poly.comp args)
  exact (AutarkyProfile.dedup_poly D).comp candidates

theorem leaf_poly : ComputableInPolyTime (fun q : Oracle × Domains × Domain => leaf q.1 q.2.1 q.2.2) Req B :=
  unary_le' ((length_list D).comp neighbors_poly) (const (encOut := encUnary) 1)

attribute [local irreducible] ComputableInPolyTime encPair encList in
private theorem prune_neighbor_poly : ComputableInPolyTime
    (fun q : (Oracle × Domain × Option Domain) × Domain => pruneNeighbor q.1.1 q.1.2.1 q.1.2.2 q.2)
      (encPair (encPair I (encPair D OD)) D) D := by
  let P := encPair I (encPair D OD)
  let Q := encPair P D
  let target := snd P D
  let gate := beq (fst P D).snd'.snd' ((optionSome D).comp target)
  let src := fst Q R
  let args := src.fst'.fst'.prod (src.fst'.snd'.fst'.prod (snd Q R))
  let pruned := filterWithInput (test := fun (q : (Oracle × Domain × Option Domain) × Domain) r =>
    supports q.1.1 q.1.2.1 r) target (supports_poly.comp args)
  exact gate.ite pruned target

attribute [local irreducible] ComputableInPolyTime encPair encList in
theorem peel_poly : ComputableInPolyTime (fun q : Oracle × Domains × Domain => peel q.1 q.2.1 q.2.2)
    Req Ds := by
  let P := encPair I (encPair D OD)
  let setup := (fst I (encPair Ds D)).prod ((snd I (encPair Ds D)).snd'.prod
    ((ComputableInPolyTime.head? D).comp neighbors_poly))
  let args := (setup.comp (fst Req D)).prod (snd Req D)
  let targets := others_poly.comp (snd I (encPair Ds D))
  exact mapWithInput (f := fun (q : Oracle × Domains × Domain) d =>
    pruneNeighbor q.1 q.2.2 (neighbors q.1 q.2.1 q.2.2).head? d)
    targets (prune_neighbor_poly.comp args)

attribute [local irreducible] ComputableInPolyTime encPair encList in
private theorem empty_domain_poly : ComputableInPolyTime (fun ds : Domains => ds.any List.isEmpty) Ds B := by
  have empty : ComputableInPolyTime (List.isEmpty : Domain → Bool) D B := by fun_prop
  exact anyWithInput (test := fun (_ : Domains) d => d.isEmpty) id' (empty.comp (snd Ds D))

attribute [local irreducible] ComputableInPolyTime encPair encList sweep peel in
theorem step_poly : ComputableInPolyTime (fun q : Oracle × Domains => step q.1 q.2) Q ODs := by
  let domains := snd I Ds
  let terminal := empty_domain_poly.comp domains
  let testArgs := ((fst Q D).fst'.prod ((fst Q D).snd'.prod (snd Q D)))
  let picked := findWithInput (test := fun (q : Oracle × Domains) d => leaf q.1 q.2 d)
    domains (leaf_poly.comp testArgs)
  let next := optionMapWithInput (f := fun (q : Oracle × Domains) d => peel q.1 q.2 d)
    picked (peel_poly.comp testArgs)
  let src := fst Q Ds
  let smaller := snd Q Ds
  let same := beq smaller src.snd'
  let after := same.ite (next.comp src) ((optionSome Ds).comp smaller)
  exact terminal.ite (const (encOut := ODs) none) (after.comp (id'.prod sweep_poly))

attribute [local irreducible] ComputableInPolyTime encPair encList step in
theorem tick_poly : ComputableInPolyTime tick ST ST := by
  let inputOracle := fst I (encPair B Ds)
  let done := (snd I (encPair B Ds)).fst'
  let domains := (snd I (encPair B Ds)).snd'
  let request := inputOracle.prod domains
  let stop := inputOracle.prod ((const (encOut := B) true).prod domains)
  let resumed := (fst ST Ds).fst'.prod ((const (encOut := B) false).prod (snd ST Ds))
  let progress := optionElimWithInput (body := fun (s : Loop) out => (s.1,false,out))
    (step_poly.comp request) stop resumed
  exact ((done.ite id' progress).of_enc_eq (fun s => by
    simp only [tick,Function.comp_apply]
    cases stop : s.2.1 <;> cases h : step s.1 s.2.2 <;> rfl))

private theorem sweep_bits (o : Oracle) (ds : Domains) : (Ds (sweep o ds)).length ≤ (Ds ds).length :=
  length_encList_map_le _ _ (fun _ _ => length_encList_sublist R List.filter_sublist)

private theorem peel_bits (o : Oracle) (ds : Domains) (d : Domain) :
    (Ds (peel o ds d)).length ≤ (Ds ds).length :=
  (length_encList_map_le _ _ (fun t _ => length_encList_sublist R
    (prune_sublist o d (neighbors o ds d).head? t))).trans (length_encList_sublist D List.filter_sublist)

private theorem step_bits {o : Oracle} {ds out : Domains} (h : step o ds = some out) :
    (Ds out).length ≤ (Ds ds).length := by
  unfold step at h
  split at h
  · contradiction
  · dsimp at h
    split at h
    · obtain ⟨d,_,rfl⟩ := Option.map_eq_some_iff.mp h
      exact peel_bits o ds d
    · obtain rfl := (Option.some.inj h).symm
      exact sweep_bits o ds

private theorem tick_bits (s : Loop) : (ST (tick s)).length ≤ (ST s).length := by
  rcases s with ⟨o,done,ds⟩
  cases done
  · cases reduced : step o ds with
    | none => simp [tick,reduced,ST,encBool_apply]
    | some out =>
      have h := step_bits reduced
      simp only [tick,reduced,Bool.false_eq_true,ite_false,ST,length_encPair,encBool_apply,List.length_singleton]
      omega
  · simp [tick]

private theorem trace_bits (n : Nat) (o : Oracle) (ds : Domains) :
    (ST (tick^[n] (o,false,ds))).length ≤ 5 + (Q (o,ds)).length := by
  induction n with
  | zero =>
    simp only [Function.iterate_zero,id_eq,ST,Q,length_encPair,encBool_apply,List.length_singleton]
    omega
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact (tick_bits _).trans ih

theorem size_poly : ComputableInPolyTime size Ds encUnary := by
  rw [show size = (fun ds : Domains => ds.length + ds.flatten.length) from funext size_eq]
  exact unary_add' (length_list D) ((length_list R).comp (flatten R))

theorem close_poly : ComputableInPolyTime (fun q : Oracle × Domains => close q.1 q.2) Q Ds := by
  let length := unary_add' (size_poly.comp (snd I Ds)) (const (encOut := encUnary) 1)
  let start := (fst I Ds).prod ((const (encOut := B) false).prod (snd I Ds))
  have bound : PolyBounded (fun q : Oracle × Domains => (Q q).length)
      (fun q => 5 + (Q q).length) := (PolyBounded.const 5).add PolyBounded.self
  have run := iterate length start tick_poly bound (fun q n _ => trace_bits n q.1 q.2)
  exact run.snd'.snd'

attribute [local irreducible] ComputableInPolyTime encPair encList in
theorem inspect_poly : ComputableInPolyTime (fun q : Oracle × Domains => inspect q.1 q.2) Q Answer := by
  let domains := snd I Ds
  let bad := empty_domain_poly.comp domains
  have empty : ComputableInPolyTime (List.isEmpty : Domains → Bool) Ds B := by fun_prop
  let feasible := ReportElimination.check_poly.comp ((fst I Ds).prod (const (encOut := R) []))
  exact bad.ite (const (encOut := Answer) (some false))
    ((empty.comp domains).ite ((optionSome B).comp feasible) (const (encOut := Answer) none))

theorem decide_poly : ComputableInPolyTime decide BatchEnc Answer := by
  let domains := (map (snd (encList N) (encPair D D)).snd').comp (snd C (encList Rep))
  let setup := (build_poly.comp (fst C (encList Rep))).prod domains
  exact (inspect_poly.comp ((fst I Ds).prod close_poly)).comp setup

end CanonicalResidual.WideRelativeCompletion.CompatibilityClosure
