import ResidualUnitBankAdaptiveSharedGateMajorityPocketBoundaryCoverLower

namespace CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.RelaxationClosure.MajorityPocket.Repair.Conflict.WidthGuard.PairCofactor.BoundaryCover.Realization

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Shortening (Lit Binary)
open CanonicalResidual.PinSummary.ExteriorScope.GuardImplicationTable (Oracle encOracle build_poly)

set_option maxHeartbeats 1950000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev U := encUnary
private abbrev B := encBool
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev V := encList N
private abbrev I := encPair C C
private abbrev E := encPair V U
private abbrev G := encPair U U
private abbrev O := encOracle
private abbrev F := encPair C R

private theorem range_poly : ComputableInPolyTime List.range U (encList U) :=
  (unary_range' (id' (encIn := U))).of_enc_eq (fun _ => by simp)

private theorem coord_poly : ComputableInPolyTime coord N N := binary_mul' (const 3) id'

private theorem trigger_poly : ComputableInPolyTime trigger U N :=
  binary_add' (binary_mul' (const 3) unary_to_binary) (const 1)

private theorem flag_poly : ComputableInPolyTime (fun q : Nat × Nat => flag q.1 q.2) G N :=
  binary_add' (binary_mul' (const 3)
    (binary_pair' (unary_to_binary.comp (fst U U)) (unary_to_binary.comp (snd U U)))) (const 2)

theorem pool_poly : ComputableInPolyTime pool I V :=
  (CNF.computableInPolyTime_distinctVars N).comp (listAppend' (fst C C) (snd C C))

private theorem sample_poly :
    ComputableInPolyTime (fun p : List Nat × Nat => sample p.1 p.2) (encPair V N) B :=
  bool_not.comp (contains (fst V N) (snd V N))

private theorem cnf_sample_poly :
    ComputableInPolyTime (fun p : CNF Nat × List Nat => p.1.eval (sample p.2)) (encPair C V) B :=
  CNF.computableInPolyTime_eval (fst C V)
    (sample_poly.comp ((fst (encPair C V) N).snd'.prod (snd (encPair C V) N)))

theorem seeds_poly : ComputableInPolyTime seeds I (encList V) := by
  let q := fst I V
  exact filterWithInput (test := fun (p : Input) zs => p.1.eval (sample zs))
    ((PairProjectionSupport.lists_poly N 6).comp pool_poly)
    (cnf_sample_poly.comp (q.fst'.prod (snd I V)))

theorem stages_poly : ComputableInPolyTime stages I U :=
  unary_mul' (const 4) ((length_list V).comp seeds_poly)

private theorem copies_poly : ComputableInPolyTime
    (fun e : Entry => (List.range 4).map fun c => (e.1,4*e.2+c)) E (encList E) := by
  let old := fst E U
  exact mapWithInput (f := fun (e : Entry) c => (e.1,4*e.2+c)) (const (List.range 4))
    (old.fst'.prod (unary_add' (unary_mul' (const 4) old.snd') (snd E U)))

theorem entries_poly : ComputableInPolyTime entries I (encList E) :=
  flatMapWithInput (f := fun (_ : Input) (e : Entry) => (List.range 4).map fun c => (e.1,4*e.2+c))
    ((zipIdx V).comp seeds_poly) (copies_poly.comp (snd I E))

theorem flags_poly : ComputableInPolyTime flags I (encList G) := by
  let env := encPair I U
  have positions := range_poly.comp (unary_add' (stages_poly.comp (fst I U)) (const 1))
  have column := mapWithInput (f := fun (p : Input × Nat) k => (p.2,k)) positions
    ((fst env U).snd'.prod (snd env U))
  exact flatMapWithInput (f := fun (p : Input) i => (List.range (stages p+1)).map fun k => (i,k))
    (range_poly.comp ((length_list R).comp (snd C C))) column

theorem names_poly : ComputableInPolyTime names I V :=
  listAppend'
    (listAppend' ((map coord_poly).comp pool_poly) ((map trigger_poly).comp (range_poly.comp stages_poly)))
    ((map flag_poly).comp flags_poly)

private theorem linkAt_poly : ComputableInPolyTime (fun p : Input × Nat => linkAt p.1 p.2)
    (encPair I U) R := by
  have look := listGetDWithInput (fst I U).snd' (snd I U) ([] : Clause Nat)
  exact look.of_enc_eq (fun _ => by rw [List.getD_eq_getElem?_getD]; rfl)

private theorem prefix_value_poly : ComputableInPolyTime
    (fun q : Input × Entry × (Nat × Nat) => prefixValue q.1 (sample q.2.1.1) q.2.1.2 q.2.2.1 q.2.2.2)
    (encPair I (encPair E G)) B := by
  let input := fst I (encPair E G)
  let data := snd I (encPair E G)
  let next := data.snd'
  let e := data.fst'
  let r := linkAt_poly.comp (input.prod next.fst')
  let q := encPair I (encPair E G)
  have good := Clause.computableInPolyTime_eval (σ := fun p : Input × Entry × (Nat × Nat) => sample p.2.1.1) r
    (sample_poly.comp (((fst q N).snd'.fst'.fst').prod (snd q N)))
  exact bool_and' (unary_lt' e.snd' next.snd') (bool_not.comp good)

attribute [local irreducible] seeds entries stages flags pool names prefixValue

theorem payload_poly : ComputableInPolyTime (fun q : Input × Entry => payload q.1 q.2) (encPair I E) R := by
  let env := encPair I E
  let loc := snd env N
  let old := fst env N
  have occurrences := mapWithInput (f := fun (p : Input × Entry) u => (coord u,sample p.2.1 u))
    (pool_poly.comp (fst I E)) ((coord_poly.comp loc).prod (sample_poly.comp (old.snd'.fst'.prod loc)))
  let spot := snd env G
  let prior := fst env G
  have values := prefix_value_poly.comp (prior.fst'.prod (prior.snd'.prod spot))
  have gates := mapWithInput
    (f := fun (p : Input × Entry) (q : Nat × Nat) => (flag q.1 q.2,prefixValue p.1 (sample p.2.1) p.2.2 q.1 q.2))
    (flags_poly.comp (fst I E)) ((flag_poly.comp spot).prod values)
  exact listAppend' occurrences gates

private theorem taut_poly : ComputableInPolyTime taut N R :=
  cons' (id'.prod (const false)) (cons' (id'.prod (const true)) (const []))

theorem background_poly : ComputableInPolyTime background I C := by
  let env := encPair I E
  let parent := (fst env L).snd'.snd'
  let sign := (trigger_poly.comp parent).prod (const (encOut := B) false)
  have emit := mapWithInput (f := fun (q : Input × Entry) l => [(trigger q.2.2,false),l]) payload_poly
    (cons' sign (cons' (snd env L) (const [])))
  have batch := flatMapWithInput (f := fun (p : Input) e => (payload p e).map fun l => [(trigger e.2,false),l])
    entries_poly emit
  exact listAppend' ((map taut_poly).comp names_poly) batch

theorem wide_poly : ComputableInPolyTime wide I R :=
  (map ((trigger_poly.comp (snd V U)).prod (const true))).comp entries_poly

private theorem proxyName_poly : ComputableInPolyTime proxyName L N := by
  let bit : ComputableInPolyTime (fun p : Lit => if p.2 then 1 else 0) L N :=
    (snd N B).ite (const 1) (const 0)
  exact binary_add' (binary_mul' (const 2) (fst N B)) bit

theorem proxy_poly : ComputableInPolyTime proxy C I := by
  have left : ComputableInPolyTime (fun f : CNF Nat => f.map positiveRow) C C :=
    map (map (proxyName_poly.prod (const true)))
  have sign (b : Bool) : ComputableInPolyTime (fun v : Nat => (proxyName (v,b),false)) N L :=
    (proxyName_poly.comp (id'.prod (const b))).prod (const false)
  have one : ComputableInPolyTime consistency N R := cons' (sign false) (cons' (sign true) (const []))
  exact left.prod ((map one).comp (CNF.computableInPolyTime_distinctVars N))

abbrev encRowInstance := F

attribute [local irreducible] background wide proxy

theorem compile_poly : ComputableInPolyTime compile C encRowInstance := by
  unfold compile instanceOf
  exact (background_poly.prod wide_poly).comp (proxy_poly.comp computableInPolyTime_toThreeSAT)

theorem reduction_to_counterexample : PolyTimeReducible C encRowInstance SAT Counterexample :=
  ⟨compile,compile_poly,fun f => (compile_counterexample f).symm⟩

theorem reduction_to_representable : PolyTimeReducible C encRowInstance SATᶜ Representable :=
  ⟨compile,compile_poly,fun f => (compile_representable f).symm⟩

theorem counterexample_hard : NPHard encRowInstance Counterexample :=
  CookLevin.SAT_npComplete.2.trans reduction_to_counterexample

end CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.RelaxationClosure.MajorityPocket.Repair.Conflict.WidthGuard.PairCofactor.BoundaryCover.Realization
