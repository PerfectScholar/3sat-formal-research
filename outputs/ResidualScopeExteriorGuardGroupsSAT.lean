import ResidualScopeExteriorGuardGroupsNative

/-! The simplification gives an actual partial SAT decision by testing singleton scopes. -/
namespace CanonicalResidual.PinSummary.ExteriorScope.GuardGroups

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

def finishBinary (f : CNF Nat) : Option Bool :=
  if guardNarrow f then some (TwoSAT.solve f) else none

def tryScope (q : Query) : Option Bool := finishBinary (reduce q)

def trials (f : CNF Nat) : List (Option Bool) :=
  f.distinctVars.map (fun v => tryScope (f,[v]))

def firstAnswer (options : List (Option Bool)) : Option Bool :=
  (options.find? Option.isSome).getD none

def trySAT (f : CNF Nat) : Option Bool :=
  (finishBinary f).orElse (fun _ => firstAnswer (trials f))

theorem finishBinary_exact {f : CNF Nat} {b : Bool} (got : finishBinary f = some b) :
    b = true ↔ f.Satisfiable := by
  unfold finishBinary at got
  split at got
  · rename_i narrow
    have result := Option.some.inj got
    rw [← result,TwoSAT.solve_eq_true_iff_mem,mem_TwoSAT,and_iff_right ((guardNarrow_exact f).mp narrow)]
  · contradiction

theorem tryScope_exact {q : Query} {b : Bool} (got : tryScope q = some b) :
    b = true ↔ q.1.Satisfiable := (finishBinary_exact got).trans (sat_reduce q)

theorem firstAnswer_mem {options : List (Option Bool)} {b : Bool} (found : firstAnswer options = some b) :
    some b ∈ options := by
  unfold firstAnswer at found
  cases selected : options.find? Option.isSome with
  | none => simp [selected] at found
  | some a =>
    have eq : a = some b := by simpa [selected] using found
    exact eq ▸ List.mem_of_find?_eq_some selected

theorem firstAnswer_ready {options : List (Option Bool)} {b : Bool} (seen : some b ∈ options) :
    (firstAnswer options).isSome = true := by
  unfold firstAnswer
  cases h : options.find? Option.isSome with
  | none =>
    have no := List.find?_eq_none.mp h _ seen
    simp at no
  | some a =>
    have yes := List.find?_some (p := Option.isSome) h
    simpa [h] using yes

theorem trySAT_exact {f : CNF Nat} {b : Bool} (answer : trySAT f = some b) : b = true ↔ f.Satisfiable := by
  cases h : finishBinary f with
  | some v =>
    have eq : v = b := by simpa [trySAT,h] using answer
    exact finishBinary_exact (eq ▸ h)
  | none =>
    have answer' : firstAnswer (trials f) = some b := by simpa [trySAT,h] using answer
    obtain ⟨v,_,got⟩ := List.mem_map.mp (firstAnswer_mem answer')
    exact tryScope_exact got

theorem trySAT_ready {f : CNF Nat} {v : Nat} (live : v ∈ f.distinctVars)
    (ready : guardNarrow (reduce (f,[v])) = true) : (trySAT f).isSome = true := by
  cases h : finishBinary f with
  | some b => simp [trySAT,h]
  | none =>
    have seen : some (TwoSAT.solve (reduce (f,[v]))) ∈ trials f :=
      List.mem_map.mpr ⟨v,live,by simp [tryScope,finishBinary,ready]⟩
    simpa [trySAT,h] using firstAnswer_ready seen

private abbrev N := encNat
private abbrev B := encBool
private abbrev C := encCNF
private abbrev K := encList N
private abbrev Q := encPair C K
private abbrev O := encOption B
private abbrev Os := encList O

theorem finishBinary_poly : ComputableInPolyTime finishBinary C O :=
  guardNarrow_poly.ite ((optionSome B).comp TwoSAT.computableInPolyTime_solve) (const none)

theorem tryScope_poly : ComputableInPolyTime tryScope Q O := finishBinary_poly.comp reduce_poly

private theorem trials_poly : ComputableInPolyTime trials C Os := by
  let one : ComputableInPolyTime (fun p : CNF Nat × Nat => [p.2]) (encPair C N) K :=
    cons' (snd C N) (const [])
  have trial : ComputableInPolyTime (fun p : CNF Nat × Nat => tryScope (p.1,[p.2])) (encPair C N) O :=
    tryScope_poly.comp ((fst C N).prod one)
  have machine := mapWithInput (f := fun (f : CNF Nat) v => tryScope (f,[v]))
    (CNF.computableInPolyTime_distinctVars N) trial
  exact machine.of_enc_eq (fun _ => rfl)

private theorem firstAnswer_poly : ComputableInPolyTime firstAnswer Os O := by
  let t := encPair Os O
  have active : ComputableInPolyTime (fun p : List (Option Bool) × Option Bool => p.2.isSome) t B := by
    have different := bool_not.comp (beq (snd Os O) (const (encOut := O) none))
    exact different.of_enc_eq (fun ⟨_,tag⟩ => by cases tag <;> rfl)
  have pick := findWithInput (test := fun (_ : List (Option Bool)) row => row.isSome) (id' (encIn := Os)) active
  exact optionGetDWithInput pick (const none)

set_option maxHeartbeats 650000 in
theorem trySAT_poly : ComputableInPolyTime trySAT C O := by
  have otherwise := firstAnswer_poly.comp trials_poly
  have choose := optionElimWithInput (body := fun (_ : CNF Nat) b => some b)
    finishBinary_poly otherwise ((optionSome B).comp (snd C B))
  exact choose.of_enc_eq (fun f => by cases h : finishBinary f <;> simp [trySAT,h])

end CanonicalResidual.PinSummary.ExteriorScope.GuardGroups
