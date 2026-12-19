import ResidualConditionalPartitionParityConsequences

namespace CanonicalResidual.ConditionalPartitionParity

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxRecDepth 9000
set_option maxHeartbeats 1800000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev E := encAffineEquation N
private abbrev K := encPair B N
private abbrev C := encPair N (encPair N B)
private abbrev L := encList C
private abbrev P := encPair N (encPair B L)
private abbrev S := encPair N (encPair L L)
private abbrev Ns := encList N
private abbrev U := encPair P N
private abbrev Q := encPair P E
private abbrev M := encPair S Ns

private theorem lookup_poly :
    ComputableInPolyTime (fun p : Chart × Nat => lookup p.1 p.2) U (encOption C) := by
  let chart := fst P N
  let name := snd P N
  exact findWithInput (test := fun (p : Chart × Nat) (c : Cell) => c.1 == p.2)
    chart.snd'.snd' (beq (snd U C).fst' (name.comp (fst U C)))

private theorem signal_poly :
    ComputableInPolyTime (fun p : Chart × Nat => signal p.1 p.2) U (encPair K B) := by
  let absent := ((const (encOut := B) false).prod (snd P N)).prod (const (encOut := B) false)
  let cell := snd U C
  let found := ((const (encOut := B) true).prod cell.snd'.fst').prod cell.snd'.snd'
  let build := optionElimWithInput (body := fun (_ : Chart × Nat) (c : Cell) =>
    ((true,c.2.1),c.2.2)) lookup_poly absent found
  exact build.of_enc_eq (fun p => by cases h : lookup p.1 p.2 <;> simp [signal,h])

private theorem atGuard_poly :
    ComputableInPolyTime (fun p : Chart × Nat => p.2 == p.1.1) U B :=
  beq (snd P N) (fst P N).fst'

private theorem base_poly :
    ComputableInPolyTime (fun p : Chart × Nat => base p.1 p.2) U B :=
  atGuard_poly.ite (fst P N).snd'.fst' signal_poly.snd'

private theorem class_poly :
    ComputableInPolyTime (fun p : Chart × Nat => classAt p.1 p.2) U K :=
  signal_poly.fst'

private theorem move_poly :
    ComputableInPolyTime (fun p : Chart × (Tag × Nat) => move p.1 p.2.1 p.2.2)
      (encPair P (encPair K N)) B := by
  let split := fst P (encPair K N)
  let args := snd P (encPair K N)
  let query := split.prod args.snd'
  exact bool_and.comp ((bool_not.comp (atGuard_poly.comp query)).prod
    (beq (class_poly.comp query) args.fst'))

private theorem sums_poly :
    ComputableInPolyTime (fun xs : List Bool => xs.sum) (encList B) B := by
  have folded : ComputableInPolyTime (fun xs : List Bool => xs.foldr Bool.xor false) (encList B) B := by
    simp only [List.foldr_eq_foldl]
    apply foldl_of_bounded_growth (encA := B) (encL := encList B) (encB := B)
      (id' (encIn := encList B)) (const false) bool_xor (growth := 0)
    intro x y
    cases x <;> cases y <;> decide
  exact folded.of_enc_eq (fun xs => by
    apply congrArg B
    induction xs with
    | nil => rfl
    | cons a as ih => rw [List.foldr_cons,List.sum_cons,ih]; rfl)

private theorem tally_poly {α : Type} {A : α ↪ List Bool} {xs : α → List Nat}
    {f : α × Nat → Bool}
    (names : ComputableInPolyTime xs A Ns) (value : ComputableInPolyTime f (encPair A N) B) :
    ComputableInPolyTime (fun p => tally (xs p) (fun v => f (p,v))) A B :=
  sums_poly.comp (mapWithInput names value)

theorem localTest_poly :
    ComputableInPolyTime (fun p : Chart × Row => localTest p.1 p.2) Q B := by
  let vars := encAffineEquation_vars_polyTime N (snd P E)
  let baseValue := tally_poly vars (base_poly.comp ((fst Q N).fst'.prod (snd Q N)))
  let origin := beq baseValue (encAffineEquation_rhs_polyTime N (snd P E))
  let chart := (fst Q N).fst'
  let candidate := class_poly.comp (chart.prod (snd Q N))
  let allVars := vars.comp (fst Q N)
  let value := move_poly.comp
    ((chart.comp (fst (encPair Q N) N)).prod
      ((candidate.comp (fst (encPair Q N) N)).prod (snd (encPair Q N) N)))
  let tested := bool_not.comp (tally_poly allVars value)
  exact bool_and.comp (origin.prod (allWithInput vars tested))

private theorem atPhase_poly :
    ComputableInPolyTime (fun p : Switch × Bool => atPhase p.1 p.2) (encPair S B) P := by
  let s := fst S B
  let b := snd S B
  exact s.fst'.prod (b.prod (b.ite s.snd'.snd' s.snd'.fst'))

theorem class_on_phase_poly :
    ComputableInPolyTime
      (fun p : Switch × (Bool × Nat) => classAt (atPhase p.1 p.2.1) p.2.2)
      (encPair S (encPair B N)) K := by
  let s := fst S (encPair B N)
  let args := snd S (encPair B N)
  exact class_poly.comp ((atPhase_poly.comp (s.prod args.fst')).prod args.snd')

theorem base_on_phase_poly :
    ComputableInPolyTime
      (fun p : Switch × (Bool × Nat) => base (atPhase p.1 p.2.1) p.2.2)
      (encPair S (encPair B N)) B := by
  let s := fst S (encPair B N)
  let args := snd S (encPair B N)
  exact base_poly.comp ((atPhase_poly.comp (s.prod args.fst')).prod args.snd')

theorem check_poly :
    ComputableInPolyTime (fun p : Switch × Row => check p.1 p.2) (encPair S E) B := by
  let s := fst S E
  let r := snd S E
  let branch (b : Bool) := localTest_poly.comp ((atPhase_poly.comp (s.prod (const b))).prod r)
  exact bool_and.comp ((branch false).prod (branch true))

private theorem phaseValue_poly (b : Bool) :
    ComputableInPolyTime (fun p : Switch × List Nat => phaseValue p.1 p.2 b) M B :=
  tally_poly (snd S Ns)
    (base_poly.comp ((atPhase_poly.comp ((fst M N).fst'.prod (const b))).prod (snd M N)))

theorem liftMask_poly : ComputableInPolyTime liftMask M E := by
  let left := phaseValue_poly false
  let right := phaseValue_poly true
  let keep := snd S Ns
  let withGuard := bool_xor.comp (left.prod right)
  let names := withGuard.ite (cons' (fst S Ns).fst' keep) keep
  exact encAffineEquation_mk_polyTime N names left

def compileMask (p : Switch × List Nat) : Option Row :=
  let r := liftMask p
  if check p.1 r then some r else none

theorem compileMask_exact (s : Switch) (names : List Nat) (r : Row) :
    compileMask (s,names) = some r ↔ Balanced s names ∧ r = liftMask (s,names) := by
  by_cases balanced : Balanced s names
  · simp [compileMask,(liftMask_exact s names).mpr balanced,balanced,eq_comm]
  · have rejected := Bool.eq_false_iff.mpr (fun h => balanced ((liftMask_exact s names).mp h))
    simp [compileMask,rejected,balanced]

theorem compileMask_sound {s : Switch} {names : List Nat} {r : Row}
    (found : compileMask (s,names) = some r) :
    ∀ (b : Bool) (bits : Tag → Bool),r.Holds (point (atPhase s b) bits) := by
  obtain ⟨balanced,rfl⟩ := (compileMask_exact ..).mp found
  exact (check_exact ..).mp ((liftMask_exact s names).mpr balanced)

theorem compileMask_poly : ComputableInPolyTime compileMask M (encOption E) := by
  let tested := check_poly.comp ((fst S Ns).prod liftMask_poly)
  exact tested.ite ((optionSome E).comp liftMask_poly) (const none)

end CanonicalResidual.ConditionalPartitionParity
