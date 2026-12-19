import ResidualPhaseGateEval
import ResidualPhaseAliasRun

/-! Decide when the discovered definitions leave a bounded set of free names. -/
namespace CanonicalResidual.PhaseJoin.Gate

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open TernaryTable (Sample samples assignment)

def unresolved (learn : Network → List Binding) (net : Network) : List Nat :=
  (Bucket.names net).filter fun v => !(writes (learn net)).contains v

theorem mem_unresolved {learn : Network → List Binding} {net : Network} {v : Nat} :
    v ∈ unresolved learn net ↔ v ∈ Bucket.names net ∧ v ∉ writes (learn net) := by
  simp [unresolved]

def solveWith (learn : Network → List Binding) (test : Network × Sample → Bool)
    (k : Nat) (net : Network) : Option Bool :=
  if (unresolved learn net).length ≤ k then
    some ((samples k (unresolved learn net)).any fun s => test (net,s))
  else none

theorem solveWith_exact {learn : Network → List Binding} {test : Network × Sample → Bool}
    (projection : ∀ net s, test (net,s) = true ↔
      ∃ a : Nat → Bool, (∀ v, v ∉ writes (learn net) → a v = assignment s v) ∧ eval net a = true)
    {k : Nat} {net : Network} {answer : Bool} (found : solveWith learn test k net = some answer) :
    answer = true ↔ Alias.Sat net := by
  have fits : (unresolved learn net).length ≤ k := by
    by_contra wide
    simp [solveWith,wide] at found
  have returned : ((samples k (unresolved learn net)).any fun s => test (net,s)) = answer := by
    simpa [solveWith,fits] using found
  rw [← returned,List.any_eq_true]
  constructor
  · rintro ⟨s,_,yes⟩
    obtain ⟨b,_,model⟩ := (projection net s).mp yes
    exact ⟨b,model⟩
  · rintro ⟨a,model⟩
    have distinct : (unresolved learn net).Nodup := (List.nodup_dedup _).filter _
    obtain ⟨s,seen,same⟩ := TernaryTable.samples_complete fits distinct a
    let b (v : Nat) := if v ∈ Bucket.names net then a v else assignment s v
    have valid : eval net b = true :=
      (Bucket.eval_congr (fun v seen => show b v = a v by simp [b,seen])).trans model
    refine ⟨s,seen,(projection net s).mpr ⟨b,?_,valid⟩⟩
    intro v off
    by_cases live : v ∈ Bucket.names net
    · simpa [b,live] using (same v (mem_unresolved.mpr ⟨live,off⟩)).symm
    · simp [b,live]

theorem unresolved_poly {learn : Network → List Binding} (h : ComputableInPolyTime learn encNetwork encBindings) :
    ComputableInPolyTime (unresolved learn) encNetwork (encList encNat) := by
  have writesPoly : ComputableInPolyTime writes encBindings (encList encNat) :=
    map (fst encNat (encPair encPorts encTable))
  let net := fst encNetwork encNat
  let v := snd encNetwork encNat
  exact filterWithInput Bucket.names_poly (bool_not.comp (contains (writesPoly.comp (h.comp net)) v))

theorem solveWith_poly {learn : Network → List Binding} {test : Network × Sample → Bool}
    (h : ComputableInPolyTime learn encNetwork encBindings) (check : ComputableInPolyTime test encInput encBool)
    (k : Nat) : ComputableInPolyTime (solveWith learn test k) encNetwork (encOption encBool) := by
  have left := unresolved_poly h
  have fits := unary_le' ((length_list encNat).comp left) (const k)
  have enumerated := (TernaryTable.samples_poly k).comp left
  have verdict := anyWithInput (test := fun (net : Network) s => test (net,s)) enumerated check
  exact (fits.ite ((optionSome encBool).comp verdict) (const none)).of_enc_eq (fun net => by
    simp only [solveWith,Function.comp_apply,decide_eq_true_eq])

abbrev remaining := unresolved discover

theorem mem_remaining {net : Network} {v : Nat} :
    v ∈ remaining net ↔ v ∈ Bucket.names net ∧ v ∉ writes (discover net) := mem_unresolved

def solve (k : Nat) (net : Network) : Option Bool :=
  if (remaining net).length ≤ k then some ((samples k (remaining net)).any fun s => compiledSample (net,s)) else none

theorem solve_exact {k : Nat} {net : Network} {answer : Bool} (found : solve k net = some answer) :
    answer = true ↔ Alias.Sat net := solveWith_exact (fun net s => compiledSample_exact (net,s)) found

theorem remaining_poly : ComputableInPolyTime remaining encNetwork (encList encNat) := unresolved_poly discover_poly

theorem solve_poly (k : Nat) : ComputableInPolyTime (solve k) encNetwork (encOption encBool) :=
  solveWith_poly discover_poly compiledSample_poly k

def solveCNF (k : Nat) (f : CNF Nat) : Option Bool := solve k (Alias.ofCNF f)

theorem solveCNF_exact {k : Nat} {f : CNF Nat} {answer : Bool} (found : solveCNF k f = some answer) :
    answer = true ↔ ∃ a : Nat → Bool, f.eval a = true :=
  (solve_exact found).trans (exists_congr (Alias.ofCNF_eval f))

theorem solveCNF_poly (k : Nat) : ComputableInPolyTime (solveCNF k) encCNF (encOption encBool) :=
  (solve_poly k).comp Alias.ofCNF_poly

end CanonicalResidual.PhaseJoin.Gate

#print axioms CanonicalResidual.PhaseJoin.Gate.solveCNF_exact
#print axioms CanonicalResidual.PhaseJoin.Gate.solveCNF_poly
