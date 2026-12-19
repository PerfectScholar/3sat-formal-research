import ResidualIncidenceAutarky
import ResidualPrivatePairBatchNative

namespace CanonicalResidual.IncidenceAutarky

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open BooleanWitnessAlgebra.Conditional.Syndrome
open BooleanWitnessAlgebra.Conditional.Syndrome.SharedChoice (Groups Safe encGroups)

private abbrev N := encNat
private abbrev B := encBool
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev Ns := encList N
private abbrev Z := encList Ns
private abbrev W := encList B
private abbrev NR := encPair Ns R
private abbrev I := encPair C Ns
private abbrev O := encOption B

private theorem hasName_poly :
    ComputableInPolyTime (fun p : Clause Nat × Nat => hasName p.1 p.2) (encPair R N) B :=
  anyWithInput (fst R N) (beq (snd (encPair R N) L).fst' (fst (encPair R N) L).snd')

private theorem same_poly : ComputableInPolyTime
    (fun p : (CNF Nat × Nat) × Nat => same p.1.1 p.1.2 p.2) (encPair (encPair C N) N) B := by
  let T := encPair (encPair C N) N
  let input := fst T R
  let row := snd T R
  have left := hasName_poly.comp (row.prod input.fst'.snd')
  have right := hasName_poly.comp (row.prod input.snd')
  exact allWithInput (fst (encPair C N) N).fst' (beq left right)

theorem zone_poly : ComputableInPolyTime (fun p : CNF Nat × Nat => zone p.1 p.2) (encPair C N) Ns :=
  filterWithInput ((CNF.computableInPolyTime_distinctVars N).comp (fst C N)) same_poly

theorem zones_poly : ComputableInPolyTime zones C Z :=
  (AutarkyProfile.dedup_poly Ns).comp (mapWithInput (CNF.computableInPolyTime_distinctVars N) zone_poly)

private theorem included_poly : ComputableInPolyTime (fun p : (Names × Clause Nat) × Literal Nat =>
    p.1.1.contains p.2.1) (encPair NR L) B :=
  UniformAutarky.member_poly.comp ((fst NR L).fst'.prod (snd NR L).fst')

private theorem touch_poly : ComputableInPolyTime (fun p : Names × Clause Nat => touch p.1 p.2) NR B :=
  anyWithInput (snd Ns R) included_poly

private theorem inside_poly : ComputableInPolyTime (fun p : Names × Clause Nat => inside p.1 p.2) NR R :=
  filterWithInput (snd Ns R) included_poly

private theorem outside_poly : ComputableInPolyTime (fun p : Names × Clause Nat => outside p.1 p.2) NR R :=
  filterWithInput (snd Ns R) (bool_not.comp included_poly)

private theorem sign_poly (sign : Bool) :
    ComputableInPolyTime (fun p : (Names × Clause Nat) × Nat => p.1.2.contains (p.2,sign)) (encPair NR N) B :=
  PureSweep.contains_poly.comp ((fst NR N).snd'.prod ((snd NR N).prod (const sign)))

private theorem fit_poly : ComputableInPolyTime
    (fun p : Names × Clause Nat => SemanticSupport.ParityCatalog.fitsScope p.1 p.2) NR B := by
  have names := allWithInput (test := fun (p : Names × Clause Nat) (l : Literal Nat) => p.1.contains l.1)
    (snd Ns R) included_poly
  have signs := allWithInput (test := fun (p : Names × Clause Nat) v =>
    p.2.contains (v,false) ^^ p.2.contains (v,true)) (fst Ns R)
    (bool_xor.comp ((sign_poly false).prod (sign_poly true)))
  exact bool_and' names signs

private theorem fingerprint_poly : ComputableInPolyTime
    (fun p : Names × Clause Nat => SemanticSupport.ParityCatalog.fingerprint p.1 p.2) NR W :=
  mapWithInput (fst Ns R) (sign_poly false)

theorem patterns_poly : ComputableInPolyTime (fun p : CNF Nat × Names => patterns p.1 p.2) I (encList W) := by
  let read := (fst I R).snd'.prod (snd I R)
  have touched := filterWithInput (test := fun (p : CNF Nat × Names) r => touch p.2 r)
    (fst C Ns) (touch_poly.comp read)
  have localRows := mapWithInput (f := fun (p : CNF Nat × Names) r => inside p.2 r)
    touched (inside_poly.comp read)
  have fitted := filterWithInput (test := fun (p : CNF Nat × Names) r =>
    SemanticSupport.ParityCatalog.fitsScope p.2 r) localRows (fit_poly.comp read)
  have masks := mapWithInput (f := fun (p : CNF Nat × Names) r =>
    SemanticSupport.ParityCatalog.fingerprint p.2 r) fitted (fingerprint_poly.comp read)
  exact (AutarkyProfile.dedup_poly W).comp masks

theorem missing_poly : ComputableInPolyTime (fun p : CNF Nat × Names => missing p.1 p.2) I B := by
  have count := unary_to_binary.comp ((length_list W).comp patterns_poly)
  have capacity := SemanticSupport.ParityCatalog.quota_poly.comp ((length_list N).comp (snd C Ns))
  exact binary_lt' count capacity

theorem selected_poly : ComputableInPolyTime selected C Z := filterWithInput zones_poly missing_poly

theorem erase_poly : ComputableInPolyTime erase C C := by
  let T := encPair C R
  have bad := anyWithInput (test := fun (p : CNF Nat × Clause Nat) ns => touch ns p.2)
    (selected_poly.comp (fst C R))
    (touch_poly.comp ((snd T Ns).prod (fst T Ns).snd'))
  exact filterWithInput (test := fun f r => kept (selected f) r) id' (bool_not.comp bad)

theorem prepare_poly : ComputableInPolyTime prepare C C := by
  have rounds : ComputableInPolyTime (fun f : CNF Nat => f.length+1) C encUnary := by fun_prop
  exact (iterate_spec rounds id' erase_poly
    (fun f _ g => (C g).length ≤ (C f).length) (fun _ => le_rfl)
    (fun _ _ g _ h => (length_encList_sublist R (erase_sublist g)).trans h)
    (size := fun f => (C f).length) PolyBounded.self (fun _ _ _ _ h => h)).1

def cofactorOn (p : (CNF Nat × Names) × Names) : Bool := cofactor p.1.1 p.1.2 p.2.contains

theorem cofactorOn_poly : ComputableInPolyTime cofactorOn (encPair I Ns) B := by
  let T := encPair I Ns
  let rowData := (fst T R).fst'.snd'.prod (snd T R)
  have outsideRow := outside_poly.comp rowData
  let read : ComputableInPolyTime
      (fun p : (((CNF Nat × Names) × Names) × Clause Nat) × Nat => p.1.1.2.contains p.2)
      (encPair (encPair T R) N) B :=
    UniformAutarky.member_poly.comp ((fst (encPair T R) N).fst'.snd'.prod (snd (encPair T R) N))
  have test := Clause.computableInPolyTime_eval (encV := N)
    (σ := fun (p : ((CNF Nat × Names) × Names) × Clause Nat) => p.1.2.contains) outsideRow read
  have remaining := filterWithInput (test := fun (p : (CNF Nat × Names) × Names) r =>
    !(outside p.1.2 r).eval p.2.contains) (fst I Ns).fst' (bool_not.comp test)
  exact missing_poly.comp (remaining.prod (fst I Ns).snd')

def residual (f : CNF Nat) : CNF Nat := prepare (PrivatePairBatch.residual f)

theorem residual_exact (f : CNF Nat) : (residual f).Satisfiable ↔ f.Satisfiable :=
  (prepare_sat _).trans (PrivatePairBatch.residual_exact f)

theorem residual_poly : ComputableInPolyTime residual C C := prepare_poly.comp PrivatePairBatch.residual_poly

def probe (f : CNF Nat) : Option Bool :=
  (PrivatePairBatch.probe f).orElse (fun _ => TwoTerminal.finishBinary (residual f))

theorem probe_exact {f : CNF Nat} {b : Bool} (answer : probe f = some b) : b = true ↔ f.Satisfiable := by
  cases h : PrivatePairBatch.probe f with
  | none =>
    have next : TwoTerminal.finishBinary (residual f) = some b := by simpa [probe,h] using answer
    exact (TwoTerminal.finishBinary_sound next).trans (residual_exact f)
  | some q => exact PrivatePairBatch.probe_exact (h.trans (by simpa [probe,h] using answer))

theorem probe_poly : ComputableInPolyTime probe C O := by
  let old := PrivatePairBatch.probe_poly
  let next := TwoTerminal.finishBinary_poly.comp residual_poly
  apply ((optionIsSome old).ite old next).of_enc_eq
  intro f
  change O (probe f) = O (if (PrivatePairBatch.probe f).isSome then PrivatePairBatch.probe f else
    TwoTerminal.finishBinary (residual f))
  cases h : PrivatePairBatch.probe f <;> simp [probe,h]

def decideSafety (gs : Groups) : Option Bool := SharedPivot.finish ((SharedPivot.pool gs).map probe)

theorem decideSafety_exact {gs : Groups} {b : Bool} (out : decideSafety gs = some b) : b = true ↔ Safe gs := by
  unfold decideSafety SharedPivot.finish at out
  split at out
  · rename_i positive
    obtain ⟨f,hf,hit⟩ := List.mem_map.mp (List.contains_iff_mem.mp positive)
    have bad := (SharedPivot.pool_exact gs).mpr ⟨f,hf,(probe_exact hit).mp rfl⟩
    have bit := Option.some.inj out
    simp [← bit,bad]
  · split at out
    · rename_i negative
      have safe : Safe gs := by
        by_contra bad
        obtain ⟨f,hf,model⟩ := (SharedPivot.pool_exact gs).mp bad
        have hit : probe f = some false := beq_iff_eq.mp
          (List.all_eq_true.mp negative _ (List.mem_map_of_mem hf))
        exact Bool.false_ne_true ((probe_exact hit).mpr model)
      have bit := Option.some.inj out
      simp [← bit,safe]
    · contradiction

theorem decideSafety_poly : ComputableInPolyTime decideSafety encGroups O := by
  let Os := encList O
  have positive := contains (id' (encIn := Os)) (const (some true))
  have negative := allWithInput (test := fun (_ : List (Option Bool)) b => b == some false)
    id' (beq (snd Os O) (const (some false)))
  exact (positive.ite (const (some false)) (negative.ite (const (some true)) (const none))).comp
    ((map probe_poly).comp SharedPivot.pool_poly)

theorem challenge_residual_exact {f : CNF Nat} (width : ∀ c ∈ f, c.length ≤ 3) :
    (residual (SharedPivot.uniqueQuery f)).Satisfiable ↔ f.Satisfiable :=
  (residual_exact _).trans (SharedPivot.challenge_query_exact width)

theorem P_eq_NP_if_residual_decider {d : CNF Nat → Bool} (cost : ComputableInPolyTime d C B)
    (correct : ∀ f : CNF Nat, (∀ c ∈ f, c.length ≤ 3) →
      (d (residual (SharedPivot.uniqueQuery f)) = true ↔ (residual (SharedPivot.uniqueQuery f)).Satisfiable))
    {Input : Type} (enc : Input ↪ List Bool) : P enc = NP enc :=
  PrivatePairBatch.P_eq_NP_if_residual_decider (cost.comp prepare_poly)
    (fun f width => (correct f width).trans (prepare_sat _)) enc

end CanonicalResidual.IncidenceAutarky
