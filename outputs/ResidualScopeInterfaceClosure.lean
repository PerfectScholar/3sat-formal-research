import ResidualScopeInterfaceExamples

/-! Recompute interfaces after a contraction. A newly identified name can
turn a one-name overlap into a two-name interface. -/
namespace CanonicalResidual.ScopeInterface

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

def saturate (f : CNF Nat) : CNF Nat := HornPair.runWith edges f

theorem saturate_sat (f : CNF Nat) : (saturate f).Satisfiable ↔ f.Satisfiable :=
  HornPair.runWith_sat (extract := edges) (fun _ _ model _ used => edges_sound model used) f

theorem saturate_width (f : CNF Nat) (width : Nat) (small : ∀ r ∈ f, r.length ≤ width) :
    ∀ r ∈ saturate f, r.length ≤ width := HornPair.runWith_width edges f width small

theorem saturate_exhausted (f : CNF Nat) : edges (saturate f) = [] :=
  HornPair.runWith_exhausted (extract := edges) (fun _ _ used => edges_live used) f

theorem saturate_idempotent (f : CNF Nat) : saturate (saturate f) = saturate f :=
  HornPair.runWith_idempotent (extract := edges) (fun _ _ used => edges_live used) f

theorem saturate_poly : ComputableInPolyTime saturate encCNF encCNF :=
  HornPair.runWith_poly edges_poly

def solve (f : CNF Nat) : Option Bool :=
  (run f).orElse (fun _ => SameScopeTrim.run (saturate f))

theorem solve_exact {f : CNF Nat} {out : Bool} (answer : solve f = some out) :
    out = true ↔ f.Satisfiable := by
  cases old : run f with
  | none =>
    have hit : SameScopeTrim.run (saturate f) = some out := by simpa [solve,old] using answer
    exact (SameScopeTrim.run_exact hit).trans (saturate_sat f)
  | some _ => exact run_exact (old.trans (by simpa [solve,old] using answer))

theorem solve_poly : ComputableInPolyTime solve encCNF (encOption encBool) :=
  (optionElimWithInput (body := fun (_ : CNF Nat) b => some b) run_poly
    (SameScopeTrim.run_poly.comp saturate_poly) ((optionSome encBool).comp (snd encCNF encBool))).of_enc_eq
      (fun f => by cases h : run f <;> simp [solve,h])

theorem saturated_twins_decided (b : Bool) : solve (twin b) = some (!b) := by
  simp [solve,twins_decided]

def relay : CNF Nat :=
  graph 0 1 2 (· || ·) ++ graph 0 1 3 (· || ·) ++
  graph 2 4 5 (· || ·) ++ graph 3 4 6 (· || ·)

private def relayQuotient : CNF Nat :=
  graph 0 1 2 (· || ·) ++ graph 0 1 2 (· || ·) ++
  graph 2 4 5 (· || ·) ++ graph 2 4 6 (· || ·)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4500000 in
theorem second_interface_created :
    edges relay = [(2,3,false)] ∧ edges (merged relay) = [(5,6,false)] := by
  have first : edges relay = [(2,3,false)] := by decide +kernel
  have reduced : merged relay = relayQuotient := by
    rw [merged,first]
    decide +kernel
  refine ⟨first,?_⟩
  rw [reduced]
  decide +kernel

end CanonicalResidual.ScopeInterface
