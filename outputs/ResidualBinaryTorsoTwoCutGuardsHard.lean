import ResidualBinaryTorsoTwoCutGuards

namespace CanonicalResidual.BinaryTorsoPath.TwoCut.Guards

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open PhaseJoin.Cofactor

theorem screen_same_support (p : Pins) :
    (screen p false).map (List.map Prod.fst) = (screen p true).map (List.map Prod.fst) := rfl

theorem screen_closed (p : Pins) (different : Bool) : Symmetric.closed (screen p different) = true := by
  have h (a b : Bool) : Symmetric.flipped [(p.1,a),(p.2,b)] = [(p.1,!a),(p.2,!b)] := rfl
  cases different <;> simp [Symmetric.closed,screen,h]

private abbrev E := encPair encNat encNat
private abbrev C := encCNF
private abbrev Q := encPair C E

theorem screen_poly : ComputableInPolyTime (fun p : Pins × Bool => screen p.1 p.2) (encPair E encBool) C := by
  let pins := fst E encBool
  let d := snd E encBool
  let left := cons' (pins.fst'.prod (const true (encOut := encBool)))
    (cons' (pins.snd'.prod d) (const ([] : Clause Nat)))
  let right := cons' (pins.fst'.prod (const false (encOut := encBool)))
    (cons' (pins.snd'.prod (bool_not.comp d)) (const ([] : Clause Nat)))
  exact cons' left (cons' right (const ([] : CNF Nat)))

theorem attach_poly : ComputableInPolyTime (fun p : Query × Bool => attach p.1 p.2) (encPair Q encBool) Q := by
  let q := fst Q encBool
  have guardMachine := screen_poly.comp (q.snd'.prod (snd Q encBool))
  exact (listAppend' q.fst' guardMachine).prod q.snd'

end CanonicalResidual.BinaryTorsoPath.TwoCut.Guards

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.IncidentEquality.LinearImage.SingleScope

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.BinaryTorsoPath
open TwoCut.Guards (attach attach_admits attach_sat attach_poly)

def guarded (p : Located) (different : Bool) : CNF Nat := (attach (asQuery p) different).1

theorem guarded_poly (different : Bool) : ComputableInPolyTime (guarded · different) encoding encCNF :=
  (attach_poly.comp (asQuery_poly.prod (const different (encOut := encBool)))).fst'

theorem guarded_width (p : Located) (different : Bool) : ∀ r ∈ guarded p different, r.length ≤ 3 := by
  intro r hr
  rcases List.mem_append.mp hr with body | header
  · exact (signed_width _ r body).le
  · simp only [TwoCut.Guards.screen,List.mem_cons,List.not_mem_nil,or_false] at header
    rcases header with rfl | rfl <;> change 2 ≤ 3 <;> decide

theorem signed_header_empty (p : Located) (linear : Linear (regionQuery p).1) : TwoCut.guard (asQuery p) = [] := by
  change ((asQuery p).1.filter (fun r => !TwoTerminal.touches (TwoCut.hidden (asQuery p)).2 r)) = []
  apply List.filter_eq_nil_iff.mpr
  intro r hr
  obtain ⟨⟨x,y,z⟩,used,inPair⟩ := List.mem_flatMap.mp hr
  have pairs := row_distinct linear used
  obtain ⟨v,inRow,away₁,away₂⟩ : ∃ n, (n = x ∨ n = y ∨ n = z) ∧ n ≠ p.2.1 ∧ n ≠ p.2.2 := by
    by_contra none
    have port (n : Nat) (hit : n = x ∨ n = y ∨ n = z) : n = p.2.1 ∨ n = p.2.2 := by
      by_cases left : n = p.2.1
      · exact .inl left
      · exact .inr (by by_contra right; exact none ⟨n,hit,left,right⟩)
    rcases port x (.inl rfl) with hx | hx <;>
      rcases port y (.inr (.inl rfl)) with hy | hy <;>
      rcases port z (.inr (.inr rfl)) with hz | hz <;> simp_all
  have same : r.map Prod.fst = [x,y,z] := by
    simp only [signedRows,List.mem_cons,List.not_mem_nil,or_false] at inPair
    rcases inPair with rfl | rfl <;> rfl
  have listed : v ∈ r.map Prod.fst := by
    rw [same]
    simpa using inRow
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp listed
  have live := CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨r,hr,l.2,hl⟩)
  have inside := (TwoCut.hidden_exact (asQuery p) l.1).mpr ⟨live,away₁,away₂⟩
  simp [(TwoTerminal.touches_iff ..).mpr ⟨l,hl,inside⟩]

theorem guarded_header_exact (p : Located) (linear : Linear (regionQuery p).1) (different : Bool) :
    TwoCut.guard (attach (asQuery p) different) = TwoCut.Guards.screen (asQuery p).2 different := by
  rw [TwoCut.Guards.guard_exact,signed_header_empty p linear,List.nil_append]

theorem guarded_keeps_orbit {p : Located} (hp : Admissible p) (different : Bool) (b : TwoCut.Bits) :
    (TwoCut.guard (attach (asQuery p) different)).eval (TwoCut.assignment (asQuery p).2 b) = true ↔
      (b.1 ^^ b.2) = different := by
  rw [guarded_header_exact p hp.2.2 different]
  exact TwoCut.Guards.screen_assignment hp.1.1 different b

theorem guarded_same_support (p : Located) :
    (guarded p false).map (List.map Prod.fst) = (guarded p true).map (List.map Prod.fst) := by
  simp only [guarded,attach,List.map_append,TwoCut.Guards.screen_same_support]

theorem equal_guard_two_models (p : Located) (b : Bool) : TwoCut.admits (attach (asQuery p) false) (b,b) := by
  have model : (asQuery p).1.eval (fun _ => b) = true :=
    (cnf_exact ..).mpr (by simp [SignedSharing.Source,SignedSharing.rowHolds])
  exact (attach_admits (asQuery p) false (b,b)).mpr ⟨⟨fun _ => b,model,rfl,rfl⟩,by cases b <;> rfl⟩

theorem equal_guard_sat (p : Located) : (guarded p false).Satisfiable := by
  obtain ⟨model,h,_,_⟩ := equal_guard_two_models p false
  exact ⟨model,h⟩

theorem different_guard_sat (p : Located) : (guarded p true).Satisfiable ↔ Pinned (regionQuery p) := by
  change (attach (asQuery p) true).1.Satisfiable ↔ _
  rw [attach_sat,← opposite_orbit_exact]
  constructor
  · rintro ⟨⟨a,b⟩,ok,found⟩
    cases a <;> cases b
    · cases ok
    · exact .inr found
    · exact .inl found
    · cases ok
  · rintro (a | b)
    · exact ⟨(true,false),rfl,a⟩
    · exact ⟨(false,true),rfl,b⟩

def OppositeGuardLanguage : Set (CNF Nat) :=
  {f | (∃ p, Admissible p ∧ guarded p true = f) ∧ f.Satisfiable}

theorem opposite_guard_npHard : NPHard encCNF OppositeGuardLanguage := by
  obtain ⟨g⟩ := exists_orientedWire_unconditional (0+2)
  apply NAEEUThreeSAT_npComplete.2.trans
  refine ⟨fun f => guarded (image g f) true,(guarded_poly true).comp (image_poly g),fun f => ?_⟩
  change f ∈ NAEEUThreeSAT ↔ (∃ p, Admissible p ∧ guarded p true = guarded (image g f) true) ∧
    (guarded (image g f) true).Satisfiable
  rw [and_iff_right ⟨image g f,image_promise g f,rfl⟩,different_guard_sat,image_exact g f]

theorem P_eq_NP_of_guarded_solver (answer : CNF Nat → Bool)
    (runtime : ComputableInPolyTime answer encCNF encBool)
    (correct : ∀ p, Admissible p → (answer (guarded p true) = true ↔ (guarded p true).Satisfiable))
    {α : Type} (enc : α ↪ List Bool) : P enc = NP enc := by
  obtain ⟨g⟩ := exists_orientedWire_unconditional (0+2)
  have decides : NAEEUThreeSAT ∈ P encCNF := by
    refine ⟨fun f => answer (guarded (image g f) true),runtime.comp ((guarded_poly true).comp (image_poly g)),?_⟩
    intro f
    exact ((correct _ (image_promise g f)).trans ((different_guard_sat _).trans (image_exact g f))).symm
  exact NAEEUThreeSAT_npComplete.P_eq_NP_of_mem_P decides enc

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.IncidentEquality.LinearImage.SingleScope
