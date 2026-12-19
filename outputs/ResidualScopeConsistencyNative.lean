import ResidualScopeConsistency
import ResidualScopeInterfaceClosure

namespace CanonicalResidual.ScopeConsistency

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open SameScopeTrim (Table value)

private abbrev C := encCNF
private abbrev O := encOption encBool
private abbrev N := encList encNat
private abbrev W := encList encBool
private abbrev WS := encList W
private abbrev T := encPair N WS
private abbrev TS := encList T
private abbrev NS := encList N
private abbrev OS := encPair encBool NS

theorem tables_poly : ComputableInPolyTime tables C TS :=
  (map (snd BatchBinary.encRow T)).comp SameScopeTrim.cache_poly

private abbrev JoinArgs := (Table × Table) × (Word × Word)
private abbrev J := encPair (encPair T T) (encPair W W)

theorem agrees_poly :
    ComputableInPolyTime (fun p : JoinArgs => agrees p.1.1 p.1.2 p.2.1 p.2.2) J encBool := by
  let p := fst J encNat
  let x := snd J encNat
  let left := p.fst'.fst'.fst'
  let right := p.fst'.snd'.fst'
  let a := SameScopeTrim.value_poly.comp ((left.prod p.snd'.fst').prod x)
  let b := SameScopeTrim.value_poly.comp ((right.prod p.snd'.snd').prod x)
  let check := bool_or' (bool_not.comp (contains right x)) (beq a b)
  exact allWithInput (test := fun (p : JoinArgs) v => !p.1.2.1.contains v ||
      (value p.1.1.1 p.2.1 v == value p.1.2.1 p.2.2 v)) (fst (encPair T T) (encPair W W)).fst'.fst' check

private abbrev SupportArgs := (Tables × Table) × Word
private abbrev S := encPair (encPair TS T) W

theorem supported_poly :
    ComputableInPolyTime (fun p : SupportArgs => supported p.1.1 p.1.2 p.2) S encBool := by
  let X := encPair S T
  let p := fst X W
  let left := p.fst'.fst'.snd'
  let right := p.snd'
  let a := p.fst'.snd'
  let b := snd X W
  let check := agrees_poly.comp ((left.prod right).prod (a.prod b))
  let has := anyWithInput
    (test := fun (p : SupportArgs × Table) z => agrees p.1.1.2 p.2 p.1.2 z)
    (snd S T).snd' check
  exact allWithInput (test := fun (p : SupportArgs) u => u.2.any (agrees p.1.2 u p.2))
    (fst (encPair TS T) W).fst' has

private theorem retain_poly :
    ComputableInPolyTime (fun p : Tables × Table => retain p.1 p.2) (encPair TS T) T :=
  (snd TS T).fst'.prod (filterWithInput
    (test := fun (p : Tables × Table) w => supported p.1 p.2 w) (snd TS T).snd' supported_poly)

theorem step_poly : ComputableInPolyTime step TS TS := mapWithInput (f := retain) id' retain_poly

private theorem step_bits (ts : Tables) : (TS (step ts)).length ≤ (TS ts).length := by
  apply length_encList_map_le
  intro t _
  rw [length_encPair,length_encPair]
  have smaller := length_encList_sublist W (show (retain ts t).2.Sublist t.2 from List.filter_sublist)
  change 2 * (N t.1).length + 1 + _ ≤ 2 * (N t.1).length + 1 + _
  exact Nat.add_le_add_left smaller _

private theorem mass_poly : ComputableInPolyTime mass TS encUnary :=
  (length_list W).comp (flatMapWithInput (f := fun (_ : Tables) (t : Table) => t.2) id' (snd TS T).snd')

theorem close_poly : ComputableInPolyTime close TS TS :=
  (iterate_spec mass_poly id' step_poly (fun (ts : Tables) _ us => (TS us).length ≤ (TS ts).length)
    (fun _ => le_rfl) (fun _ _ us _ h => (step_bits us).trans h)
    (size := fun ts => (TS ts).length) PolyBounded.self (fun _ _ _ _ h => h)).1

private theorem border_poly :
    ComputableInPolyTime (fun p : Names × List Names => border p.1 p.2) (encPair N NS) N := by
  let X := encPair (encPair N NS) encNat
  let test := contains (snd X N) (fst X N).snd'
  let anyNames := anyWithInput (test := fun (p : (Names × List Names) × Nat) ns => ns.contains p.2)
    (fst (encPair N NS) encNat).snd' test
  exact filterWithInput (test := fun (p : Names × List Names) v => p.2.any (·.contains v))
    (fst N NS) anyNames

private theorem fits_poly :
    ComputableInPolyTime (fun p : Names × List Names => fits p.1 p.2) (encPair N NS) encBool := by
  let X := encPair (encPair N NS) N
  let allNames := allWithInput (test := fun (p : (Names × List Names) × Names) v => p.2.contains v)
    (fst (encPair N NS) N).fst' (contains (fst X encNat).snd' (snd X encNat))
  let scan := anyWithInput (test := fun (p : Names × List Names) parent => p.1.all parent.contains)
    (snd N NS) allNames
  exact (bool_or' ((listIsEmpty' encNat).comp (fst N NS)) scan).comp (border_poly.prod (snd N NS))

private theorem orderStep_poly : ComputableInPolyTime orderStep OS OS := by
  let pending := snd encBool NS
  let first := listHeadDWithInput pending (const ([] : Names))
  let rest := (listTail N).comp pending
  let known := bool_and' (fst encBool NS) (fits_poly.comp (first.prod rest))
  exact (((listIsEmpty' N).comp pending).ite id' (known.prod rest)).of_enc_eq (fun s => by
    rcases s with ⟨flag, _ | ⟨ns,ss⟩⟩ <;> rfl)

private theorem orderStep_bits (s : OrderState) : (OS (orderStep s)).length ≤ (OS s).length := by
  rcases s with ⟨flag, _ | ⟨first,rest⟩⟩
  · exact le_rfl
  have tail := length_encList_sublist N (List.Sublist.cons first (List.Sublist.refl rest))
  simp only [orderStep,length_encPair]
  cases flag <;> cases fits first rest <;> simp only [Bool.false_and,Bool.true_and] <;>
    exact Nat.add_le_add_left tail _

theorem checkOrder_poly : ComputableInPolyTime checkOrder NS encBool := by
  have init : ComputableInPolyTime (fun ss : List Names => (true,ss)) NS OS := (const true).prod id'
  have loop := (iterate_spec (length_list N) init orderStep_poly
    (fun ss _ s => (OS s).length ≤ (OS (true,ss)).length)
    (fun _ => le_rfl) (fun _ _ s _ h => (orderStep_bits s).trans h)
    (size := fun ss => (OS (true,ss)).length) init.polyBounded_length (fun _ _ _ _ h => h)).1
  exact (fst encBool NS).comp loop

def test (ts : Tables) : Option Bool :=
  if emptyTable (close ts) then some false
  else if checkOrder (ts.map Prod.fst) then some true else none

def attempt (f : CNF Nat) : Option Bool := if NAE.SharedSelectors.widthCheck f then test (tables f) else none

theorem attempt_exact {f : CNF Nat} {b : Bool} (hit : attempt f = some b) : b = true ↔ f.Satisfiable := by
  unfold attempt at hit
  split at hit
  · rename_i shape
    have width : ∀ r ∈ f, r.length ≤ 3 := by
      simpa [NAE.SharedSelectors.widthCheck,List.all_eq_true] using shape
    unfold test at hit
    split at hit
    · rename_i dead
      obtain rfl := Option.some.inj hit
      have unsat : ¬ f.Satisfiable := by
        rintro ⟨a,model⟩
        exact empty_rejects dead a ((models_close _ a).mpr ((tables_exact width a).mpr model))
      simp [unsat]
    · rename_i live
      split at hit
      · rename_i order
        obtain rfl := Option.some.inj hit
        have positive := (decide_on_order width ((checkOrder_exact _).mp order)).mp (Bool.eq_false_iff.mpr live)
        simp [positive]
      · contradiction
  · contradiction

theorem test_poly : ComputableInPolyTime test TS O := by
  let dead := anyWithInput (test := fun (_ : Tables) (t : Table) => t.2.isEmpty) id'
    ((listIsEmpty' W).comp (snd TS T).snd')
  let order := checkOrder_poly.comp (map (fst N WS))
  exact (dead.comp close_poly).ite (const (some false)) (order.ite (const (some true)) (const none))

theorem attempt_poly : ComputableInPolyTime attempt C O := by
  have width : ComputableInPolyTime NAE.SharedSelectors.widthCheck C encBool :=
    allWithInput id' (unary_le' ((length_list BatchBinary.encLit).comp (snd C BatchBinary.encRow)) (const 3))
  exact width.ite (test_poly.comp tables_poly) (const none)

def run (f : CNF Nat) : Option Bool := (attempt f).orElse (fun _ => ScopeInterface.solve f)

theorem run_exact {f : CNF Nat} {b : Bool} (hit : run f = some b) : b = true ↔ f.Satisfiable := by
  cases earlier : attempt f with
  | none => exact ScopeInterface.solve_exact (by simpa [run,earlier] using hit)
  | some _ => exact attempt_exact (earlier.trans (by simpa [run,earlier] using hit))

theorem run_poly : ComputableInPolyTime run C O :=
  (optionElimWithInput (body := fun (_ : CNF Nat) b => some b) attempt_poly ScopeInterface.solve_poly
    ((optionSome encBool).comp (snd C encBool))).of_enc_eq
    (fun f => by cases h : attempt f <;> simp [run,h])

end CanonicalResidual.ScopeConsistency
