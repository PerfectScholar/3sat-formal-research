import ResidualScopeGuardDistributedEntry

/-! Native bit time includes finding every interface and checking both local phases. -/
namespace CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.Distributed

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

private abbrev C := encCNF
private abbrev R := BatchBinary.encRow
private abbrev N := encNat
private abbrev NS := encList N
private abbrev F := encList C
private abbrev B := encBool
private abbrev Q := encPair C NS
private abbrev O := encOption C
abbrev encNetwork : Network ↪ List Bool := encPair C F

private theorem distinct_poly : ComputableInPolyTime (CNF.distinctVars (V := Nat)) C NS :=
  CNF.computableInPolyTime_distinctVars N

private theorem live_poly : ComputableInPolyTime live Q NS :=
  filterWithInput (snd C NS)
    (contains (distinct_poly.comp (fst Q N).fst') (snd Q N))

theorem binaryProject_poly : ComputableInPolyTime binaryProject Q C :=
  GuardPrivate.summary_poly.comp ((fst C NS).prod live_poly)

private theorem phase_poly (b : Bool) : ComputableInPolyTime
    (fun p : CNF Nat × Nat => phase p.1 p.2 b) (encPair C N) C := by
  have started := LocalBinary.start_poly.comp (fst C N)
  have branch := (CommonPivot.branch_poly b).comp (started.snd'.prod (snd C N))
  change ComputableInPolyTime _ _ (encList R)
  exact listAppend' started.fst' branch

private theorem views_poly : ComputableInPolyTime
    (fun p : Query × Nat => views p.1 p.2) (encPair Q N) F := by
  have fields := (fst Q N).fst'.prod (snd Q N)
  have one (b : Bool) := binaryProject_poly.comp (((phase_poly b).comp fields).prod (fst Q N).snd')
  exact cons' (one false) (cons' (one true) (const []))

theorem projectOne_poly : ComputableInPolyTime projectOne Q O := by
  have s := LocalBinary.start_poly.comp (fst C NS)
  have shape : ComputableInPolyTime BatchBinary.shape BatchBinary.encBatch B := by
    unfold BatchBinary.shape
    fun_prop
  have pending := s.snd'
  have empty := (listIsEmpty' R).comp pending
  have found := CommonPivot.find_poly.comp pending
  have read := optionGetDWithInput found (const (0,false))
  have possible := (JointPhaseHull.checked_poly.comp views_poly).comp ((id' (encIn := Q)).prod read.fst')
  have program := (shape.comp s).ite (empty.ite ((optionSome C).comp binaryProject_poly)
    ((optionIsSome found).ite possible (const none))) (const none)
  apply program.of_enc_eq
  intro q
  cases valid : BatchBinary.shape (LocalBinary.start q.1) <;>
    cases nil : (LocalBinary.start q.1).2.isEmpty <;>
      cases picked : CommonPivot.find (LocalBinary.start q.1).2 <;>
        simp [projectOne,valid,nil,picked]

private theorem outside_poly : ComputableInPolyTime
    (fun p : Network × CNF Nat => outside p.1 p.2) (encPair encNetwork C) C := by
  let input := encPair encNetwork C
  have different : ComputableInPolyTime (fun p : (Network × CNF Nat) × CNF Nat => p.2 != p.1.2)
      (encPair input C) B :=
    bool_not.comp (beq (snd input C) (fst input C).snd')
  have other := filterWithInput (test := fun (p : Network × CNF Nat) g => g != p.2)
    (fst encNetwork C).snd' different
  have rest : ComputableInPolyTime
      (fun p : Network × CNF Nat => (p.1.2.filter fun g => g != p.2).flatten)
      input C := (flatten R).comp other
  exact listAppend' (fst encNetwork C).fst' rest

private theorem shared_poly : ComputableInPolyTime
    (fun q : CNF Nat × CNF Nat => GuardPrivate.shared q.1 q.2) (encPair C C) NS :=
  filterWithInput (distinct_poly.comp (fst C C))
    (contains (distinct_poly.comp (fst (encPair C C) N).snd') (snd (encPair C C) N))

attribute [local irreducible] GuardPrivate.shared outside in
theorem boundary_poly : ComputableInPolyTime
    (fun p : Network × CNF Nat => boundary p.1 p.2) (encPair encNetwork C) NS := by
  have payload : ComputableInPolyTime
      (fun p : Network × CNF Nat => (p.2,outside p.1 p.2)) (encPair encNetwork C) (encPair C C) :=
    (snd encNetwork C).prod outside_poly
  exact (shared_poly.comp payload).of_enc_eq (fun _ => rfl)

theorem reports_poly : ComputableInPolyTime reports encNetwork (encList O) :=
  mapWithInput (snd C F) (projectOne_poly.comp ((snd encNetwork C).prod boundary_poly))

theorem compile_poly : ComputableInPolyTime compile encNetwork O := by
  have binary : ComputableInPolyTime LocalBinary.isBinary R B := by
    unfold LocalBinary.isBinary
    fun_prop
  have head := allWithInput (test := fun (_ : Network) r => LocalBinary.isBinary r)
    (fst C F) (binary.comp (snd encNetwork R))
  have all := allWithInput (test := fun (_ : Network) o => Option.isSome o)
    reports_poly (optionIsSome (snd encNetwork O))
  have get : ComputableInPolyTime (fun o : Option (CNF Nat) => o.getD []) O C :=
    optionGetDWithInput id' (const [])
  have tail := flatMapWithInput (f := fun (_ : Network) o => o.getD []) reports_poly (get.comp (snd encNetwork O))
  have result := listAppend' (fst C F) tail
  exact (bool_and' head all).ite ((optionSome C).comp result) (const none)

theorem solve_poly : ComputableInPolyTime solve encNetwork (encOption B) :=
  optionMapWithInput compile_poly (TwoSAT.computableInPolyTime_solve.comp (snd encNetwork C))

end CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.Distributed
