import ResidualBinaryTorsoCompletePhase
import ResidualDemandedPhasesNative

/-! Use one binary implication table and one literal vocabulary for all
four assignments of each scheduled pair. A binary or unit conflict can
rule out a phase before its wide rows are compiled. -/
namespace CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.CoverageAnchors.SharedPhases.DoublePhases.SharedTorso.SeedOverlay.CoveringPhases

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.PinSummary.ExteriorScope
open PropagationRepair (opposite)

set_option maxHeartbeats 1750000

abbrev Ends := Nat × Nat
abbrev Bits := Bool × Bool
abbrev Prepared := Overlay.Cache × CNF Nat × Frame

def prepare (f : CNF Nat) : Prepared := (Overlay.cache (binaryPart f),widePart f,(f,vocabulary f))

def assign (p : Ends × Bits) : SeedPair := ((p.1.1,!p.2.1),(p.1.2,!p.2.2))

theorem pins_assign (p : Ends) (b : Bits) (a : Nat → Bool) :
    Holds (pins (assign (p,b))) a ↔ a p.1 = b.1 ∧ a p.2 = b.2 := by
  rcases p with ⟨u,v⟩
  rcases b with ⟨x,y⟩
  change Holds [(u,!!x),(v,!!y)] a ↔ _
  simp only [Bool.not_not,Holds,List.mem_cons,List.not_mem_nil,or_false]
  constructor
  · intro yes
    exact ⟨yes _ (.inl rfl),yes _ (.inr rfl)⟩
  · rintro ⟨left,right⟩ l (same | same)
    · exact same.symm ▸ left
    · exact same.symm ▸ right

theorem sat_iff_phase (f : CNF Nat) (p : Ends) :
    f.Satisfiable ↔ ∃ b ∈ TwoTerminal.bits,UnitConsequences.Feasible f (pins (assign (p,b))) := by
  constructor
  · rintro ⟨a,model⟩
    exact ⟨(a p.1,a p.2),TwoTerminal.bits_complete _ _,a,model,(pins_assign p _ a).mpr ⟨rfl,rfl⟩⟩
  · rintro ⟨_,_,a,model,_⟩
    exact ⟨a,model⟩

private theorem model_cofactor {f : CNF Nat} {s : SeedPair} {a : Nat → Bool} (pinned : Holds (pins s) a) :
    (cofactor (f,s)).eval a = f.eval a := by
  have left : a s.1.1 = !s.1.2 := pinned (opposite s.1) (by simp [pins])
  have right : a s.2.1 = !s.2.2 := pinned (opposite s.2) (by simp [pins])
  rw [cofactor,CNF.eval_restrict_of_eq right,CNF.eval_restrict_of_eq left]

private theorem model_binary {f : CNF Nat} {a : Nat → Bool} (model : f.eval a = true) :
    (binaryPart f).eval a = true :=
  (CNF.eval_eq_true_iff ..).mpr (fun r used => (CNF.eval_eq_true_iff ..).mp model r (List.mem_filter.mp used).1)

theorem phase_supplies_binary_context {f : CNF Nat} {s : SeedPair}
    (live : UnitConsequences.Feasible f (pins s)) :
    UnitConsequences.Feasible (binaryPart f) (pins s ++ CompletePhase.facts f s) := by
  obtain ⟨a,model,pinned⟩ := live
  have residual := (model_cofactor pinned).trans model
  have known := collect_sound (p := (cofactor (f,s),vocabulary f)) residual
  refine ⟨a,model_binary model,?_⟩
  intro l used
  exact (List.mem_append.mp used).elim (pinned l) (known l)

def phase (p : Prepared × SeedPair) : Option Bool :=
  let ((cache,wide,source),s) := p
  if UnitConsequences.rejects (cache.1,pins s) then some false else
    let cof := cofactor (source.1,s)
    let known := collect (cof,source.2)
    if conflict (cof,known) || UnitConsequences.rejects (cache.1,pins s ++ known) then some false
    else CompletePhase.checkWith (cache,CompletePhase.compileWith (cache.1,wide,s,known))

private theorem phase_cases (f : CNF Nat) (s : SeedPair) :
    phase (prepare f,s) =
      if UnitConsequences.rejects (GuardImplicationTable.build (binaryPart f),pins s) then some false else
      if conflict (cofactor (f,s),CompletePhase.facts f s) ||
        UnitConsequences.rejects (GuardImplicationTable.build (binaryPart f),pins s ++ CompletePhase.facts f s)
      then some false else CompletePhase.solve (f,s) := rfl

theorem phase_sound {f : CNF Nat} {s : SeedPair} {b : Bool} (out : phase (prepare f,s) = some b) :
    b = true ↔ UnitConsequences.Feasible f (pins s) := by
  rw [phase_cases] at out
  split at out
  · rename_i early
    cases out
    constructor
    · intro bad
      cases bad
    · intro sat
      obtain ⟨a,base,known⟩ := phase_supplies_binary_context sat
      exact (((UnitConsequences.rejects_exact (binary_width f) _).mp early)
        ⟨a,base,fun l used => known l (List.mem_append_left _ used)⟩).elim
  · split at out
    · rename_i bad
      cases out
      constructor
      · intro impossible
        cases impossible
      · intro sat
        rcases Bool.or_eq_true_iff.mp bad with unit | ctx
        · obtain ⟨a,model,pinned⟩ := sat
          exact (conflict_refutes (p := (cofactor (f,s),vocabulary f)) unit
            ⟨a,(model_cofactor pinned).trans model⟩).elim
        · exact (((UnitConsequences.rejects_exact (binary_width f) _).mp ctx) (phase_supplies_binary_context sat)).elim
    · exact CompletePhase.solve_exact out

theorem phase_retains {f : CNF Nat} {s : SeedPair} {b : Bool} (prior : CompletePhase.solve (f,s) = some b) :
    phase (prepare f,s) = some b := by
  rw [phase_cases]
  by_cases early : UnitConsequences.rejects (GuardImplicationTable.build (binaryPart f),pins s) = true
  · rw [ite_eq_left early]
    cases b
    · rfl
    · have sat := (CompletePhase.solve_exact prior).mp rfl
      have no : phase (prepare f,s) = some false := by rw [phase_cases,ite_eq_left early]
      exact Bool.noConfusion ((phase_sound no).mpr sat)
  · rw [ite_eq_right early]
    split
    · rename_i late
      cases b
      · rfl
      · have sat := (CompletePhase.solve_exact prior).mp rfl
        have no : phase (prepare f,s) = some false := by rw [phase_cases,ite_eq_right early,ite_eq_left late]
        exact Bool.noConfusion ((phase_sound no).mpr sat)
    · exact prior

def replies (p : Prepared × Ends) : List (Option Bool) :=
  TwoTerminal.bits.map fun b => phase (p.1,assign (p.2,b))

theorem replies_count (p : Prepared × Ends) : (replies p).length = 4 := rfl

def pairAnswer (p : Prepared × Ends) : Option Bool :=
  DemandedPhases.resolve (replies p)

private theorem resolve_true_iff (xs : List (Option Bool)) :
    DemandedPhases.resolve xs = some true ↔ some true ∈ xs := by
  by_cases yes : some true ∈ xs
  · simp [DemandedPhases.resolve,yes]
  · simp only [DemandedPhases.resolve,List.contains_iff_mem,yes,ite_false,iff_false]
    split <;> simp

private theorem resolve_false_iff (xs : List (Option Bool)) :
    DemandedPhases.resolve xs = some false ↔ ∀ r ∈ xs,r = some false := by
  by_cases yes : some true ∈ xs
  · rw [DemandedPhases.resolve,ite_eq_left (List.contains_iff_mem.mpr yes)]
    constructor
    · simp
    · intro all
      exact (by simpa using all _ yes : False).elim
  · have absent := Bool.eq_false_iff.mpr (fun hit => yes (List.contains_iff_mem.mp hit))
    simp only [DemandedPhases.resolve,absent,Bool.false_eq_true,ite_false]
    by_cases all : xs.all (· == some false) = true
    · rw [ite_eq_left all]
      exact ⟨fun _ r used => beq_iff_eq.mp (List.all_eq_true.mp all r used),fun _ => rfl⟩
    · rw [ite_eq_right all]
      constructor
      · intro h
        cases h
      · intro each
        exact (all (List.all_eq_true.mpr (fun r used => beq_iff_eq.mpr (each r used)))).elim

theorem pair_true_iff (f : CNF Nat) (p : Ends) :
    pairAnswer (prepare f,p) = some true ↔ ∃ b ∈ TwoTerminal.bits,phase (prepare f,assign (p,b)) = some true := by
  simp only [pairAnswer,resolve_true_iff,replies,List.mem_map]

theorem pair_false_iff (f : CNF Nat) (p : Ends) :
    pairAnswer (prepare f,p) = some false ↔ ∀ b ∈ TwoTerminal.bits,phase (prepare f,assign (p,b)) = some false := by
  rw [pairAnswer,resolve_false_iff]
  constructor
  · intro no b used
    exact no _ (List.mem_map_of_mem used)
  · intro no r used
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp used
    exact no b hb

theorem pair_sound {f : CNF Nat} {p : Ends} {b : Bool} (out : pairAnswer (prepare f,p) = some b) :
    b = true ↔ f.Satisfiable := by
  cases b
  · have no : ¬ f.Satisfiable := by
      intro sat
      obtain ⟨b,seen,possible⟩ := (sat_iff_phase f p).mp sat
      exact Bool.noConfusion ((phase_sound ((pair_false_iff f p).mp out b seen)).mpr possible)
    simp [no]
  · obtain ⟨b,seen,accepted⟩ := (pair_true_iff f p).mp out
    exact ⟨fun _ => (sat_iff_phase f p).mpr ⟨b,seen,(phase_sound accepted).mp rfl⟩,fun _ => rfl⟩

def endpoints (s : SeedPair) : Ends := (s.1.1,s.2.1)

def schedule (f : CNF Nat) : List Ends :=
  ((seeds f).map endpoints).dedup.filter fun p => p.1 != p.2

theorem schedule_count (f : CNF Nat) : (schedule f).length ≤ 3 * f.length := by
  apply (List.length_filter_le _ _).trans
  exact (List.dedup_sublist _).length_le.trans (by simpa using seeds_count_le f)

theorem schedule_covers {f : CNF Nat} {r : Clause Nat} (used : r ∈ f) (width : r.length = 3)
    {p q : Literal Nat} (left : p ∈ r) (right : q ∈ r) (order : p.1 < q.1) :
    (p.1,q.1) ∈ schedule f := by
  have scheduled := seeds_cover used width left right (Nat.ne_of_lt order)
  unfold canonicalSeed at scheduled
  rw [ite_eq_left order] at scheduled
  exact List.mem_filter.mpr ⟨List.mem_dedup.mpr (List.mem_map_of_mem scheduled),by simp [Nat.ne_of_lt order]⟩

def pick (xs : List (Option Bool)) : Option Bool := (xs.find? Option.isSome).getD none

private theorem pick_mem {xs : List (Option Bool)} {answer : Bool} (out : pick xs = some answer) :
    some answer ∈ xs := by
  unfold pick at out
  cases h : xs.find? Option.isSome with
  | none => simp [h] at out
  | some entry =>
    have eq : entry = some answer := by simpa [h] using out
    exact eq ▸ List.mem_of_find?_eq_some h

private theorem pick_none (xs : List (Option Bool)) : pick xs = none ↔ ∀ r ∈ xs,r = none := by
  unfold pick
  cases h : xs.find? Option.isSome with
  | none =>
    constructor
    · intro _ r used
      have no := List.find?_eq_none.mp h r used
      cases r <;> simp_all
    · intro _
      rfl
  | some entry =>
    constructor
    · intro eq
      have is := List.find?_some h
      cases entry <;> simp_all
    · intro all
      have eq := all _ (List.mem_of_find?_eq_some h)
      have is := List.find?_some h
      simp_all

def attempts (f : CNF Nat) : List (Option Bool) :=
  let data := prepare f
  (schedule f).map fun border => pairAnswer (data,border)

def solve (f : CNF Nat) : Option Bool :=
  match TwoTerminal.finishBinary f with
  | some b => some b
  | none => pick (attempts f)

theorem solve_sound {f : CNF Nat} {b : Bool} (out : solve f = some b) :
    b = true ↔ f.Satisfiable := by
  cases early : TwoTerminal.finishBinary f with
  | none =>
    have hit : pick (attempts f) = some b := by simpa [solve,early] using out
    obtain ⟨p,_,answer⟩ := List.mem_map.mp (pick_mem hit)
    exact pair_sound answer
  | some a =>
    have eq : a = b := by simpa [solve,early] using out
    exact eq ▸ TwoTerminal.finishBinary_sound early

theorem solve_none_iff {f : CNF Nat} (prior : TwoTerminal.finishBinary f = none) :
    solve f = none ↔ ∀ p ∈ schedule f,pairAnswer (prepare f,p) = none := by
  simp only [solve,prior,pick_none,attempts,List.forall_mem_map]

section Native

open Turing.MultiTapeTM ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev S := encPair L L
private abbrev U := encPair N N
private abbrev V := encPair B B
private abbrev Q := GuardImplicationTable.encOracle
private abbrev K := encPair Q (encList N)
private abbrev F := encPair C R
private abbrev D := encPair K (encPair C F)
private abbrev E := encPair D S
private abbrev O := encOption B
private abbrev Os := encList O
private abbrev Us := encList U

theorem prepare_poly : ComputableInPolyTime prepare C D :=
  (Overlay.cache_poly.comp binary_part_poly).prod (wide_part_poly.prod board_poly.fst')

private theorem pins_poly : ComputableInPolyTime pins S R := by
  have flip : ComputableInPolyTime (opposite (V := Nat)) L L :=
    (fst N B).prod (bool_not.comp (snd N B))
  exact cons' (flip.comp (fst L L)) (cons' (flip.comp (snd L L)) (const []))

attribute [local irreducible] CompletePhase.compileWith CompletePhase.checkWith collect cofactor
  UnitConsequences.rejects ComputableInPolyTime encList encPair in
theorem phase_poly : ComputableInPolyTime phase E O := by
  let data := fst D S
  let source := data.snd'.snd'
  let key := snd D S
  let cache := data.fst'
  have pin := pins_poly.comp key
  have early := UnitConsequences.rejects_poly.comp (cache.fst'.prod pin)
  have focus := cofactor_poly.comp (source.fst'.prod key)
  let record := encPair E F
  let original := fst E F
  let residual := snd E F
  have capture : ComputableInPolyTime (fun p : Prepared × SeedPair =>
      (p,cofactor (p.1.2.2.1,p.2),p.1.2.2.2)) E record := id'.prod (focus.prod source.snd')
  have propagate := original.prod (residual.fst'.prod (collect_poly.comp residual))
  have qCache := cache.comp original
  have qKeys := key.comp original
  have qWide := data.snd'.fst'.comp original
  have qUnits := listAppend' (pin.comp original) residual.snd'
  have bad := bool_or' (conflict_poly.comp residual) (UnitConsequences.rejects_poly.comp (qCache.fst'.prod qUnits))
  have context := qCache.fst'.prod (qWide.prod (qKeys.prod residual.snd'))
  have run := CompletePhase.check_with_poly.comp (qCache.prod (CompletePhase.compile_with_poly.comp context))
  have later := ((bad.ite (const (some false)) run).comp propagate).comp capture
  exact (early.ite (const (some false)) later).of_enc_eq (fun _ => rfl)

theorem assign_poly : ComputableInPolyTime assign (encPair U V) S := by
  let names := fst U V
  let bits := snd U V
  exact (names.fst'.prod (bool_not.comp bits.fst')).prod (names.snd'.prod (bool_not.comp bits.snd'))

theorem replies_poly : ComputableInPolyTime replies (encPair D U) Os := by
  let G := encPair D U
  let org := fst G V
  have s := assign_poly.comp (org.snd'.prod (snd G V))
  exact mapWithInput (f := fun (p : Prepared × Ends) b => phase (p.1,assign (p.2,b)))
    (const (encOut := encList V) TwoTerminal.bits) (phase_poly.comp (org.fst'.prod s))

theorem pair_answer_poly : ComputableInPolyTime pairAnswer (encPair D U) O :=
  DemandedPhases.resolve_poly.comp replies_poly

theorem schedule_poly : ComputableInPolyTime schedule C Us := by
  have project : ComputableInPolyTime endpoints S U := (fst L L).fst'.prod (snd L L).fst'
  have unique := (AutarkyProfile.dedup_poly U).comp ((map project).comp seeds_poly)
  have apart := bool_not.comp (beq (fst N N) (snd N N))
  exact (filter apart).comp unique

attribute [local irreducible] prepare pairAnswer schedule ComputableInPolyTime encList encPair in
theorem attempts_poly : ComputableInPolyTime attempts C Os := by
  let G := encPair D Us
  have run := mapWithInput (f := fun (p : Prepared × List Ends) q => pairAnswer (p.1,q))
    (snd D Us) (pair_answer_poly.comp ((fst G U).fst'.prod (snd G U)))
  exact (run.comp (prepare_poly.prod schedule_poly)).of_enc_eq (fun _ => rfl)

private theorem pick_poly : ComputableInPolyTime pick Os O := by
  have found := findWithInput (test := fun (_ : List (Option Bool)) r => r.isSome)
    id' ((snd Os O).optionIsSome)
  exact optionGetDWithInput found (const none)

attribute [local irreducible] TwoTerminal.finishBinary attempts pick in
theorem solve_poly : ComputableInPolyTime solve C O := by
  have later := pick_poly.comp attempts_poly
  have run := optionElimWithInput (body := fun (_ : CNF Nat) b => some b)
    TwoTerminal.finishBinary_poly later ((optionSome B).comp (snd C B))
  exact run.of_enc_eq (fun f => by unfold solve; cases TwoTerminal.finishBinary f <;> rfl)

end Native

private def satisfiableControl : CNF Nat :=
  [[(0,true),(1,true),(2,true)],[(0,true),(4,true),(5,true)]]

private def contradictoryControl : CNF Nat :=
  TwoTerminal.bits.flatMap fun b => [[(0,b.1),(1,b.2),(2,false)],[(0,b.1),(1,b.2),(2,true)]]

private def disconnectedControl : CNF Nat :=
  [[(0,true),(1,true),(2,true)],[(3,true),(4,true),(5,true)]]

-- Record an accepted phase, four refuted phases and a pair that leaves width three.
#eval [satisfiableControl,contradictoryControl,disconnectedControl].map fun f =>
  (replies (prepare f,(0,1)),solve f)

end CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.CoverageAnchors.SharedPhases.DoublePhases.SharedTorso.SeedOverlay.CoveringPhases
