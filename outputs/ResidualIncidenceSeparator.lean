import ResidualFourCubeSeparatorNative
import ResidualIncidenceComponentFrames

namespace CanonicalResidual.IncidenceSeparator

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime ProjectionWidth
open IncidenceSaturated (Input ready pairNames)
open IncidenceGuarded (query fix)

def compile (p : Input) : Option (CNF Nat) :=
  if ready p then (FourCube.Separator.synth (query p)).map (fix p) else none

theorem compile_adaptive {p : Input} {g : CNF Nat} (hit : compile p = some g) :
    IncidenceGuarded.compile (query p).2.1.length p = some g := by
  by_cases ok : ready p = true
  · simp only [compile,ok,ite_true] at hit
    obtain ⟨h,found,output⟩ := Option.map_eq_some_iff.mp hit
    simp [IncidenceGuarded.compile,ok,FourCube.Separator.synth_adaptive found,output]
  · simp [compile,ok] at hit

theorem compile_exact {p : Input} {g : CNF Nat} (hit : compile p = some g) :
    FourCube.Context.Binary g ∧ ∀ a, g.eval a = true ↔
      ∃ b, (∀ v ∉ pairNames p,b v = a v) ∧ p.1.eval b = true :=
  IncidenceGuarded.compile_exact (compile_adaptive hit)

def entry (p : CNF Nat × List Nat) : Option Bool :=
  if p.2.length == 2 then (compile (p.1,p.2.getD 0 0,p.2.getD 1 0)).map TwoSAT.solve else none

theorem entry_exact {p : CNF Nat × List Nat} {b : Bool} (hit : entry p = some b) :
    b = true ↔ p.1.Satisfiable := by
  unfold entry at hit
  split at hit
  · obtain ⟨g,got,rfl⟩ := Option.map_eq_some_iff.mp hit
    obtain ⟨short,eq⟩ := compile_exact got
    rw [TwoSAT.solve_eq_true_iff_mem,mem_TwoSAT,and_iff_right short]
    constructor
    · rintro ⟨a,accepted⟩
      obtain ⟨w,_,model⟩ := (eq a).mp accepted
      exact ⟨w,model⟩
    · rintro ⟨a,model⟩
      exact ⟨a,(eq a).mpr ⟨a,fun _ _ => rfl,model⟩⟩
  · contradiction

def binary (f : CNF Nat) : Option Bool :=
  (IncidenceAutarky.zones f).findSome? (fun ns => entry (f,ns))

theorem binary_exact {f : CNF Nat} {b : Bool} (hit : binary f = some b) :
    b = true ↔ f.Satisfiable := by
  obtain ⟨ns,_,picked⟩ := List.exists_of_findSome?_eq_some hit
  exact entry_exact (p := (f,ns)) picked

theorem binary_of_entry {f : CNF Nat} {ns : List Nat} {b : Bool}
    (tested : ns ∈ IncidenceAutarky.zones f) (hit : entry (f,ns) = some b) :
    binary f = some b := by
  cases answer : binary f with
  | none =>
    have rejects := List.findSome?_eq_none_iff.mp answer ns tested
    rw [hit] at rejects
    contradiction
  | some found =>
    have same : (found = true) ↔ (b = true) :=
      (binary_exact answer).trans (entry_exact (p := (f,ns)) hit).symm
    rw [Bool.eq_iff_iff.mpr same]

private abbrev N := encNat
private abbrev B := encBool
private abbrev C := encCNF
private abbrev Ns := encList N
private abbrev I := encPair C (encPair N N)
private abbrev O := encOption C
private abbrev Result := encOption B

private theorem fix_poly : ComputableInPolyTime (fun p : Input × CNF Nat => fix p.1 p.2) (encPair I C) C := by
  let names := (fst I C).snd'
  have first := TwoTerminal.restrict_poly.comp ((snd I C).prod (names.fst'.prod (const false)))
  exact TwoTerminal.restrict_poly.comp (first.prod (names.snd'.prod (const false)))

theorem compile_poly : ComputableInPolyTime compile I O := by
  have found := FourCube.Separator.synth_poly.comp IncidenceGuarded.query_poly
  exact IncidenceSaturated.ready_poly.ite (optionMapWithInput (f := fix) found fix_poly) (const none)

private theorem entry_poly : ComputableInPolyTime entry (encPair C Ns) Result := by
  let ns := snd C Ns
  let u := listGetDWithInput ns (const 0) 0
  let v := listGetDWithInput ns (const 1) 0
  have found := compile_poly.comp ((fst C Ns).prod (u.prod v))
  have run := optionMapWithInput (f := fun (_ : CNF Nat × List Nat) g => TwoSAT.solve g)
    found (TwoSAT.computableInPolyTime_solve.comp (snd (encPair C Ns) C))
  exact (beq ((length_list N).comp ns) (const 2)).ite run (const none)

private theorem find_bind {α β : Type} (xs : List α) (f : α → Option β) :
    ((xs.find? (fun x => (f x).isSome)).map f).getD none = xs.findSome? f := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.find?_cons,List.findSome?_cons]
    cases h : f x <;> simp [h,ih]

theorem binary_poly : ComputableInPolyTime binary C Result := by
  have found := findWithInput (test := fun f ns => (entry (f,ns)).isSome)
    IncidenceAutarky.zones_poly (optionIsSome entry_poly)
  have run := optionGetDWithInput (optionMapWithInput (f := fun f ns => entry (f,ns)) found entry_poly) (const none)
  exact run.of_enc_eq (fun f => congrArg Result (find_bind (IncidenceAutarky.zones f) (fun ns => entry (f,ns))).symm)

def probe (cap : Nat) (f : CNF Nat) : Option Bool :=
  (IncidenceComponentFrames.probe cap f).orElse (fun _ => binary f)

attribute [local irreducible] IncidenceComponentFrames.probe binary in
theorem probe_exact {cap : Nat} {f : CNF Nat} {b : Bool} (out : probe cap f = some b) :
    b = true ↔ f.Satisfiable := by
  cases old : IncidenceComponentFrames.probe cap f with
  | none => exact binary_exact (by simpa [probe,old] using out)
  | some ans => exact IncidenceComponentFrames.probe_exact (old.trans (by simpa [probe,old] using out))

attribute [local irreducible] IncidenceComponentFrames.probe binary in
theorem probe_of_binary {cap : Nat} {f : CNF Nat} {b : Bool} (hit : binary f = some b) :
    probe cap f = some b := by
  cases old : IncidenceComponentFrames.probe cap f with
  | none => simpa [probe,old] using hit
  | some ans =>
    have same : (ans = true) ↔ (b = true) :=
      (IncidenceComponentFrames.probe_exact old).trans (binary_exact hit).symm
    simp [probe,old,Bool.eq_iff_iff.mpr same]

attribute [local irreducible] IncidenceComponentFrames.probe binary in
theorem probe_poly (cap : Nat) : ComputableInPolyTime (probe cap) C Result := by
  let old := IncidenceComponentFrames.probe_poly cap
  have run : ComputableInPolyTime (fun f : CNF Nat => if (IncidenceComponentFrames.probe cap f).isSome
      then IncidenceComponentFrames.probe cap f else binary f) C Result :=
    (optionIsSome old).ite old binary_poly
  apply run.of_enc_eq
  intro f
  cases h : IncidenceComponentFrames.probe cap f <;> simp [probe,h]

end CanonicalResidual.IncidenceSeparator
