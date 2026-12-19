import ResidualColourApexLift

namespace CanonicalResidual.ColourApexFold.ApexLift

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open PhaseJoin
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank (Mixed)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation

private abbrev N := encNat
private abbrev Ns := encList N
private abbrev E := encPair N N
private abbrev Es := encList E
private abbrev H := encPair Ns Es
private abbrev Q := encPair H N
private abbrev P := encPair H (encPair Ns N)
private abbrev C := encCNF
private abbrev G := XORSAT.encoding
private abbrev M := encPair G C
private abbrev O := encOption encBool

set_option maxHeartbeats 1100000

private theorem max_list_poly : ComputableInPolyTime (fun xs : List Nat => xs.foldl max 0) Ns N := by
  let x := fst (encPair Ns N) N
  let n := snd (encPair Ns N) N
  have step : ComputableInPolyTime (fun p : (List Nat × Nat) × Nat => max p.1.2 p.2)
      (encPair (encPair Ns N) N) N := binary_max' x.snd' n
  refine foldlWithInput_of_bounded_growth (encA := N) (encL := Ns) (encB := N)
    (list := id) (step := fun (_ : List Nat) acc v => max acc v) (const 0)
    ⟨id',step,inferInstance,inferInstance⟩ (growth := fun xs => (Ns xs).length) ⟨PolyBounded.self,?_⟩
  intro src acc x used
  have below : (N x).length ≤ (Ns src).length := length_le_encList_of_mem N used
  by_cases le : acc ≤ x
  · rw [max_eq_right le]; omega
  · rw [max_eq_left (Nat.le_of_not_ge le)]; omega

theorem bound_poly : ComputableInPolyTime bound H N :=
  binary_add' (max_list_poly.comp (fst Ns Es)) (const (encOut := N) 1)

theorem label_poly : ComputableInPolyTime (fun p : Nat × Edge => label p.1 p.2.1 p.2.2) (encPair N E) N := by
  let n := fst N E
  let e := snd N E
  exact binary_add' (binary_mul' n e.fst') e.snd'

theorem prepare_poly : ComputableInPolyTime (fun p : Graph × Nat => prepare p.1 p.2) Q P :=
  (fst H N).prod (shadows_poly.prod (bound_poly.comp (fst H N)))

private theorem states_for_poly : ComputableInPolyTime (fun p : Pack × Nat =>
    p.1.2.1.map (label p.1.2.2 p.2)) (encPair P N) Ns := by
  let x := fst (encPair P N) N
  let t := snd (encPair P N) N
  have push := label_poly.comp (x.fst'.snd'.snd'.prod (x.snd'.prod t))
  exact mapWithInput (f := fun (p : Pack × Nat) t => label p.1.2.2 p.2 t)
    (fst P N).snd'.fst' push

theorem states_poly : ComputableInPolyTime states P Ns :=
  flatMapWithInput (f := fun (p : Pack) u => p.2.1.map (label p.2.2 u)) (fst H (encPair Ns N)).fst' states_for_poly

theorem mates_poly : ComputableInPolyTime (fun p : Pack × Nat => mates p.1 p.2) (encPair P N) Ns := by
  let x := fst (encPair P N) N
  let t := snd (encPair P N) N
  have adjacent := adjacent_poly.comp (x.fst'.fst'.prod (t.prod x.snd'))
  exact filterWithInput (test := fun (p : Pack × Nat) t => ColourApexFold.adjacent p.1.1 t p.2)
    (fst P N).snd'.fst' adjacent

private theorem in_scope_poly : ComputableInPolyTime (fun p : List Nat × Edge => inScope p.1 p.2)
    (encPair Ns E) encBool := by
  let vs := fst Ns E
  let e := snd Ns E
  exact bool_and' (contains vs e.fst') (contains vs e.snd')

private abbrev J := encPair (encPair N E) (encPair Ns Ns)

theorem star_poly : ComputableInPolyTime (fun p : (Nat × Edge) × (List Nat × List Nat) =>
    star p.1.1 p.1.2 p.2.1 p.2.2) J Es := by
  let lists := snd (encPair N E) (encPair Ns Ns)
  let left := lists.fst'
  let right := lists.snd'
  let head := headD (encA := N) (encL := Ns) 0
  let x := fst J N
  let t := snd J N
  let jobs := x.fst'
  let ends := jobs.snd'
  let n := jobs.fst'
  let boundaries := x.snd'
  have headLeft := head.comp boundaries.fst'
  have headRight := head.comp boundaries.snd'
  have leftLabel := label_poly.comp (n.prod (ends.fst'.prod t))
  have rightLabel := label_poly.comp (n.prod (ends.snd'.prod t))
  have leftAnchor := label_poly.comp (n.prod (ends.fst'.prod headLeft))
  have rightAnchor := label_poly.comp (n.prod (ends.snd'.prod headRight))
  have first := mapWithInput (f := fun (p : (Nat × Edge) × List Nat × List Nat) u =>
    (label p.1.1 p.1.2.1 u,label p.1.1 p.1.2.2 (p.2.2.headD 0))) left (leftLabel.prod rightAnchor)
  have second := mapWithInput (f := fun (p : (Nat × Edge) × List Nat × List Nat) v =>
    (label p.1.1 p.1.2.1 (p.2.1.headD 0),label p.1.1 p.1.2.2 v)) ((listTail N).comp right)
    (leftAnchor.prod rightLabel)
  have empty := bool_or' ((listIsEmpty' N).comp left) ((listIsEmpty' N).comp right)
  exact (empty.ite (const (encOut := Es) []) (listAppend' first second)).of_enc_eq (fun p => by
    rcases p with ⟨⟨n,e⟩,left,right⟩
    cases left <;> cases right <;> rfl)

theorem sparse_along_poly : ComputableInPolyTime (fun p : Pack × Edge => sparseAlong p.1 p.2)
    (encPair P E) Es := by
  let p := fst P E
  let e := snd P E
  have base := p.snd'.snd'.prod e
  have left := mates_poly.comp (p.prod e.snd')
  have right := mates_poly.comp (p.prod e.fst')
  exact star_poly.comp (base.prod (left.prod right))

theorem sparse_build_poly : ComputableInPolyTime sparseBuild P H := by
  let p := fst P E
  let e := snd P E
  have input := filterWithInput (test := fun (p : Pack) e => inScope p.1.1 e) (fst H (encPair Ns N)).snd'
    (in_scope_poly.comp (p.fst'.fst'.prod e))
  have edges := flatMapWithInput (f := fun (p : Pack) e => sparseAlong p e) input sparse_along_poly
  exact states_poly.prod edges

theorem sparse_poly : ComputableInPolyTime (fun p : Graph × Nat => sparse p.1 p.2) Q H :=
  sparse_build_poly.comp prepare_poly

theorem rejects_at_poly : ComputableInPolyTime (fun p : Graph × Nat => rejectsAt p.1 p.2) Q encBool :=
  bool_not.comp (TwoSAT.computableInPolyTime_solve.comp (two_cnf_poly.comp sparse_poly))

theorem rejects_poly : ComputableInPolyTime rejects H encBool :=
  anyWithInput (test := fun (g : Graph) a => rejectsAt g a) (fst Ns Es) rejects_at_poly

theorem attempt_poly : ComputableInPolyTime attempt M O := by
  have test := rejects_poly.comp (snd M H)
  have outcome := test.ite (const (encOut := O) (some false)) (const none)
  have res := optionMapWithInput (f := fun (_ : Mixed) g => if rejects g then some false else none) read_graph_poly outcome
  exact (optionGetDWithInput res (const (encOut := O) none)).of_enc_eq
    (fun s => by cases h : readGraph s <;> simp [attempt,h])

theorem solve_cnf_poly (rank cap held width : Nat) : ComputableInPolyTime (solveCNF rank cap held width) C O :=
  CanonicalResidual.BinaryTorsoPath.Mixed.orElse_poly (attempt_poly.comp Raw.decode_poly)
    (ColourApexFold.solve_cnf_poly rank cap held width)

end CanonicalResidual.ColourApexFold.ApexLift
