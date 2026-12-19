import ResidualFourCubeContextNative

/-! Use only untouched binary clauses when a pair's isolated projection is too wide. -/
namespace CanonicalResidual.IncidenceContext

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime ProjectionWidth
open IncidenceSaturated (Input ready bundle retained finish pairNames)

def query (p : Input) : FourCube.Context.Query := (BinaryAffine.binaryCore (retained p),bundle p)

def compile (p : Input) : Option (CNF Nat) :=
  if ready p then (FourCube.Context.synth (query p)).map (finish p) else none

theorem compile_exact {p : Input} {g : CNF Nat} (hit : compile p = some g) (a : Nat → Bool) :
    g.eval a = true ↔ ∃ b, (∀ v ∉ pairNames p, b v = a v) ∧ p.1.eval b = true := by
  unfold compile at hit
  split at hit
  · rename_i ok
    obtain ⟨h,out,rfl⟩ := Option.map_eq_some_iff.mp hit
    apply IncidenceSaturated.finish_replace ok _ a
    intro x kept
    have model : (BinaryAffine.binaryCore (retained p)).eval x = true :=
      (CNF.eval_eq_true_iff ..).mpr (fun r hr => (CNF.eval_eq_true_iff ..).mp kept r (List.mem_filter.mp hr).1)
    have finishes := (FourCube.Context.synth_exact out).2 x
    simpa [FourCube.Context.Holds,query,model] using finishes
  · contradiction

theorem compile_sat {p : Input} {g : CNF Nat} (hit : compile p = some g) : g.Satisfiable ↔ p.1.Satisfiable := by
  constructor
  · rintro ⟨a,model⟩
    obtain ⟨b,_,yes⟩ := (compile_exact hit a).mp model
    exact ⟨b,yes⟩
  · rintro ⟨a,model⟩
    exact ⟨a,(compile_exact hit a).mpr ⟨a,fun _ _ => rfl,model⟩⟩

def entry (p : CNF Nat × List Nat) : Option (CNF Nat) :=
  if p.2.length == 2 then compile (p.1,p.2.getD 0 0,p.2.getD 1 0) else none

def find (f : CNF Nat) : Option (List Nat) := (IncidenceAutarky.zones f).find? (fun ns => (entry (f,ns)).isSome)

def reduce (f : CNF Nat) : Option (CNF Nat) := ((find f).map (fun ns => entry (f,ns))).getD none

theorem reduce_sat {f g : CNF Nat} (got : reduce f = some g) : g.Satisfiable ↔ f.Satisfiable := by
  cases h : find f with
  | none => simp [reduce,h] at got
  | some ns =>
    have hit : entry (f,ns) = some g := by simpa [reduce,h] using got
    unfold entry at hit
    split at hit
    · exact compile_sat hit
    · contradiction

def binary (f : CNF Nat) : Option Bool := (reduce f).elim none TwoTerminal.finishBinary

theorem binary_exact {f : CNF Nat} {b : Bool} (out : binary f = some b) : b = true ↔ f.Satisfiable := by
  cases got : reduce f with
  | none => simp [binary,got] at out
  | some g =>
    have answer : TwoTerminal.finishBinary g = some b := by simpa [binary,got] using out
    exact (TwoTerminal.finishBinary_sound answer).trans (reduce_sat got)

private abbrev N := encNat
private abbrev B := encBool
private abbrev C := encCNF
private abbrev Ns := encList N
private abbrev I := encPair C (encPair N N)
private abbrev O := encOption C
private abbrev Result := encOption B

theorem query_poly : ComputableInPolyTime query I FourCube.Context.encQuery :=
  (BinaryAffine.binaryCore_poly.comp IncidenceSaturated.retained_poly).prod IncidenceSaturated.bundle_poly

theorem compile_poly : ComputableInPolyTime compile I O := by
  have summary := FourCube.Context.synth_poly.comp query_poly
  have output := optionMapWithInput (f := finish) summary IncidenceSaturated.finish_poly
  exact IncidenceSaturated.ready_poly.ite output (const none)

private theorem entry_poly : ComputableInPolyTime entry (encPair C Ns) O := by
  let ns := snd C Ns
  let first := listGetDWithInput ns (const 0) 0
  let second := listGetDWithInput ns (const 1) 0
  have synthesis := compile_poly.comp ((fst C Ns).prod (first.prod second))
  exact (beq ((length_list N).comp ns) (const 2)).ite synthesis (const none)

private theorem find_poly : ComputableInPolyTime find C (encOption Ns) :=
  findWithInput (test := fun f ns => (entry (f,ns)).isSome) IncidenceAutarky.zones_poly (optionIsSome entry_poly)

theorem reduce_poly : ComputableInPolyTime reduce C O :=
  optionGetDWithInput (optionMapWithInput (f := fun f ns => entry (f,ns)) find_poly entry_poly) (const none)

theorem binary_poly : ComputableInPolyTime binary C Result :=
  optionElimWithInput (body := fun (_ : CNF Nat) g => TwoTerminal.finishBinary g) reduce_poly
    (const none) (TwoTerminal.finishBinary_poly.comp (snd C C))

def probe (f : CNF Nat) : Option Bool := (IncidenceSaturated.probe f).orElse
  (fun _ => binary (IncidenceAutarky.residual f))

attribute [local irreducible] IncidenceSaturated.probe IncidenceAutarky.residual binary in
theorem probe_exact {f : CNF Nat} {b : Bool} (out : probe f = some b) : b = true ↔ f.Satisfiable := by
  cases h : IncidenceSaturated.probe f with
  | none =>
    have new : binary (IncidenceAutarky.residual f) = some b := by simpa [probe,h] using out
    exact (binary_exact new).trans (IncidenceAutarky.residual_exact f)
  | some q => exact IncidenceSaturated.probe_exact (h.trans (by simpa [probe,h] using out))

attribute [local irreducible] IncidenceSaturated.probe IncidenceAutarky.residual binary in
theorem probe_poly : ComputableInPolyTime probe C Result := by
  let old := IncidenceSaturated.probe_poly
  let next := binary_poly.comp IncidenceAutarky.residual_poly
  have check : ComputableInPolyTime (fun f : CNF Nat => if (IncidenceSaturated.probe f).isSome
      then IncidenceSaturated.probe f else binary (IncidenceAutarky.residual f)) C Result :=
    (optionIsSome old).ite old next
  apply check.of_enc_eq
  intro f
  cases h : IncidenceSaturated.probe f <;> simp [probe,h]

end CanonicalResidual.IncidenceContext
