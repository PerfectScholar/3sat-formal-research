import AffineConditionalSyndromeSharedPivotBarrier
import AffineConditionalSyndromeSharedTernaryNative
import ResidualPureSweepNative
import ResidualTwoTerminalEntry

namespace BooleanWitnessAlgebra.Conditional.Syndrome.SharedPivot

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open SharedChoice (Groups encGroups panel panel_poly independent independent_poly countercheck deny Safe)
open CanonicalResidual

private abbrev N := encNat
private abbrev B := encBool
private abbrev L := encPair N B
private abbrev R := encList L
private abbrev C := encCNF
private abbrev Q := encList C
private abbrev A := encPair C C
private abbrev W := encPair A R
private abbrev X := encPair W R
private abbrev Y := encPair X L
private abbrev O := encOption B

private theorem binaryPart_poly : ComputableInPolyTime binaryPart C C :=
  filter (unary_le' (length_list L) (const 2))

private theorem deny_poly : ComputableInPolyTime deny R C :=
  map (cons' ((fst N B).prod (bool_not.comp (snd N B))) (const []))

private theorem testQuery_poly : ComputableInPolyTime
    (fun p : (CNF Nat × Clause Nat) × Literal Nat => testQuery p.1.1 p.1.2 p.2)
    (encPair (encPair C R) L) C := by
  let pair := fst (encPair C R) L
  let lit := snd (encPair C R) L
  let add := cons' (cons' lit (const (encOut := R) [])) (const (encOut := C) [])
  exact listAppend' (listAppend' pair.fst' (deny_poly.comp pair.snd')) add

theorem witnesses_poly : ComputableInPolyTime
    (fun p : (CNF Nat × CNF Nat) × Clause Nat => witnesses p.1.1 p.1.2 p.2) W B := by
  let ctx := fst X L
  let base := ctx.fst'.fst'.fst'
  let target := ctx.snd'
  let lit := snd X L
  let test := testQuery_poly.comp ((base.prod target).prod lit)
  have each : ComputableInPolyTime
      (fun p : ((CNF Nat × CNF Nat) × Clause Nat) × Clause Nat =>
        p.1.2.all fun l => !TwoSAT.solve (testQuery p.1.1.1 p.2 l)) X B :=
    allWithInput (fst W R).snd' (bool_not.comp (TwoSAT.computableInPolyTime_solve.comp test))
  exact allWithInput (fst A R).snd' each

theorem front_poly : ComputableInPolyTime (fun p : CNF Nat × CNF Nat => front p.1 p.2) A C := by
  have found := findWithInput (test := fun (p : CNF Nat × CNF Nat) c => witnesses p.1 p.2 c)
    (snd C C) witnesses_poly
  have lifted := optionMapWithInput (f := fun (_ : CNF Nat × CNF Nat) c => [c])
    found (cons' (snd A R) (const (encOut := C) []))
  have out := optionGetDWithInput lifted (snd C C)
  apply out.of_enc_eq
  intro p
  simp only [front]
  cases p.2.find? (witnesses p.1 p.2) <;> rfl

theorem part_poly (mode : Bool) : ComputableInPolyTime (fun gs => part gs mode) encGroups C :=
  front_poly.comp ((binaryPart_poly.comp independent_poly).prod (panel_poly mode))

private theorem countercheck_poly : ComputableInPolyTime
    (fun p : (CNF Nat × Clause Nat) × Clause Nat => countercheck p.1.1 p.1.2 p.2)
    (encPair (encPair C R) R) C := by
  let ctx := fst (encPair C R) R
  let right := snd (encPair C R) R
  exact listAppend' (listAppend' ctx.fst' (deny_poly.comp ctx.snd')) (deny_poly.comp right)

theorem pool_poly : ComputableInPolyTime pool encGroups Q := by
  let pack := encPair C (encPair C C)
  let pair := encPair pack R
  let ctx := fst pair R
  let check := countercheck_poly.comp ((ctx.fst'.fst'.prod ctx.snd').prod (snd pair R))
  have overRight := mapWithInput
    (f := fun (p : (CNF Nat × (CNF Nat × CNF Nat)) × Clause Nat) r => countercheck p.1.1 p.2 r)
    (fst pack R).snd'.snd' check
  have overLeft := flatMapWithInput (f := fun (p : CNF Nat × (CNF Nat × CNF Nat)) l =>
    p.2.2.map (countercheck p.1 l)) (snd C (encPair C C)).fst' overRight
  exact overLeft.comp (independent_poly.prod ((part_poly false).prod (part_poly true)))

theorem uniqueQuery_poly : ComputableInPolyTime uniqueQuery C C :=
  listHeadDWithInput (pool_poly.comp SharedTernary.challenge_poly) (const [])

def residual (f : CNF Nat) : CNF Nat := PureSweep.prepare f.unitPropagate

theorem residual_exact (f : CNF Nat) : (residual f).Satisfiable ↔ f.Satisfiable := by
  rw [residual,PureSweep.prepare_sat,CNF.satisfiable_unitPropagate_iff]

theorem residual_poly : ComputableInPolyTime residual C C :=
  PureSweep.prepare_poly.comp Probe.unit_poly

theorem challenge_residual_exact {f : CNF Nat} (width : ∀ c ∈ f, c.length ≤ 3) :
    (residual (uniqueQuery f)).Satisfiable ↔ f.Satisfiable :=
  (residual_exact _).trans (challenge_query_exact width)

theorem challenge_residual_poly : ComputableInPolyTime (residual ∘ uniqueQuery) C C :=
  residual_poly.comp uniqueQuery_poly

attribute [local irreducible] residual uniqueQuery in
theorem P_eq_NP_if_residual_decider {d : CNF Nat → Bool} (cost : ComputableInPolyTime d C B)
    (correct : ∀ f : CNF Nat, (∀ c ∈ f, c.length ≤ 3) →
      (d (residual (uniqueQuery f)) = true ↔ (residual (uniqueQuery f)).Satisfiable))
    {Input : Type} (enc : Input ↪ List Bool) : P enc = NP enc := by
  let widthTest (f : CNF Nat) := f.all fun r => decide (r.length ≤ 3)
  have costWidth : ComputableInPolyTime widthTest C B := computableInPolyTime_all_length_le 3
  let run (f : CNF Nat) : Bool := if widthTest f then d (residual (uniqueQuery f)) else false
  have runtime : ComputableInPolyTime run C B :=
    costWidth.ite (cost.comp challenge_residual_poly) (const false)
  refine PvsNPNativeBridge.P_eq_NP_of_threeSAT_decider run runtime ?_ enc
  intro f
  change run f = true ↔ (∀ c ∈ f, c.length ≤ 3) ∧ f.Satisfiable
  have fits : widthTest f = true ↔ ∀ c ∈ f, c.length ≤ 3 := by simp [widthTest,List.all_eq_true]
  by_cases width : ∀ c ∈ f, c.length ≤ 3
  · simp only [run,fits.mpr width,ite_true]
    rw [correct f width,challenge_residual_exact width]
    exact (and_iff_right width).symm
  · have test := Bool.eq_false_iff.mpr (fun yes => width (fits.mp yes))
    simp only [run,test,Bool.false_eq_true,ite_false,width,false_and]

def probe (f : CNF Nat) : Option Bool := TwoTerminal.finishBinary (residual f)

theorem probe_exact {f : CNF Nat} {b : Bool} (out : probe f = some b) :
    b = true ↔ f.Satisfiable :=
  (TwoTerminal.finishBinary_sound out).trans (residual_exact f)

def finish (cs : List (Option Bool)) : Option Bool :=
  if cs.contains (some true) then some false else if cs.all (· == some false) then some true else none

def decideSafety (gs : Groups) : Option Bool := finish ((pool gs).map probe)

theorem decideSafety_exact {gs : Groups} {b : Bool} (out : decideSafety gs = some b) :
    b = true ↔ Safe gs := by
  unfold decideSafety finish at out
  split at out
  · rename_i positive
    obtain ⟨f,hf,hit⟩ := List.mem_map.mp (List.contains_iff_mem.mp positive)
    have bad := (pool_exact gs).mpr ⟨f,hf,(probe_exact hit).mp rfl⟩
    have bit := Option.some.inj out
    simp [← bit,bad]
  · split at out
    · rename_i negative
      have safe : Safe gs := by
        by_contra bad
        obtain ⟨f,hf,satisfies⟩ := (pool_exact gs).mp bad
        have hit : probe f = some false := beq_iff_eq.mp
          (List.all_eq_true.mp negative _ (List.mem_map_of_mem hf))
        have impossible := (probe_exact hit).mpr satisfies
        exact Bool.false_ne_true impossible
      have bit := Option.some.inj out
      simp [← bit,safe]
    · contradiction

theorem decideSafety_poly : ComputableInPolyTime decideSafety encGroups O := by
  let Os := encList O
  have checked := map (TwoTerminal.finishBinary_poly.comp residual_poly)
  have positive := contains (id' (encIn := Os)) (const (some true))
  have negative := allWithInput (test := fun (_ : List (Option Bool)) b => b == some false)
    id' (beq (snd Os O) (const (some false)))
  exact (positive.ite (const (some false)) (negative.ite (const (some true)) (const none))).comp
    (checked.comp pool_poly)

end BooleanWitnessAlgebra.Conditional.Syndrome.SharedPivot
