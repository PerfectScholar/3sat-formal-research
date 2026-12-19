import ResidualAffineCoverTwoCutsLearning

namespace CanonicalResidual.PhaseJoin.AffineCoverTwoCuts.Learning.Controls

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open AffineRows (Eqn Equations)
open AffineCoverLeaf (Query Denials)

set_option maxRecDepth 15100
set_option maxHeartbeats 16000000

def zone (i : Fin 3) : List Nat := [3*i.val,3*i.val+1,3*i.val+2]

def block (changed : Bool) (i : Fin 3) : Denials :=
  let x := 3*i.val
  let y := x+1
  let z := x+2
  [[⟨[y],false⟩,⟨[x],true⟩],
   [⟨[z],changed && (i == 0)⟩,⟨[x],true⟩],
   [⟨[y,z],true⟩,⟨[x],false⟩],
   [⟨[z],true⟩,⟨[y],true⟩]]

def fixture (changed : Bool) : Query := ([],(List.finRange 3).flatMap (block changed))

def first (i : Fin 3) : Eqn := ⟨[3*i.val],true⟩
def second (i : Fin 3) : Eqn := ⟨[3*i.val+1],true⟩
def selected : Denials := (List.finRange 3).map fun i => [second i,first i]

private def reads (a : Assignment) (e : Eqn) : Bool := ((e.vars.map a).sum == e.rhs)

private def tested (q : Query) (a : Assignment) : Bool :=
  q.1.all (reads a) && q.2.all fun d => !(d.all (reads a))

private theorem tested_exact (q : Query) (a : Assignment) :
    tested q a = true ↔ AffineCoverClosure.Holds q a := by
  simp only [tested,Bool.and_eq_true,reads,List.all_eq_true,beq_iff_eq,
    Bool.not_eq_true',Bool.eq_false_iff,ne_eq,AffineCoverClosure.Holds,AffineSystem.Holds,AffineEquation.Holds]

theorem full_query_has_a_model : AffineCoverLeaf.SAT (fixture false) :=
  ⟨fun _ => false,(tested_exact _ _).mp (by decide +kernel)⟩

theorem fixture_fixed : AffineCoverGrouped.Saturation.close (fixture false) = fixture false := by
  have step : AffineCoverGrouped.Saturation.step (fixture false) = fixture false := by decide +kernel
  exact Function.iterate_fixed step _

theorem three_local_certificates (i : Fin 3) :
    first i ∈ keys (fixture false) ∧ second i ∈ keys (fixture false) ∧
      Certified (fixture false) (first i) (second i) := by
  have e : first i ∈ keys (fixture false) := by fin_cases i <;> decide +kernel
  have f : second i ∈ keys (fixture false) := by fin_cases i <;> decide +kernel
  have live : XORSAT.solve (cell (fixture false) (first i) (second i)).1 = true := by
    fin_cases i <;> decide +kernel
  have fresh : repeats (fixture false) (first i) (second i) = false := by
    fin_cases i <;> decide +kernel
  have no : ask (cell (fixture false) (first i) (second i)) = some false := by fin_cases i <;> decide +kernel
  exact ⟨e,f,(XORSAT.solve_eq_true_iff _).mp live,fresh,no⟩

theorem three_certificates_suffice : runLearned (fixture false) = some true := by
  have subset : selected ⊆ learn (fixture false) := by
    intro d hd
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hd
    obtain ⟨he,hf,proof⟩ := three_local_certificates i
    exact learned_exact.mpr ⟨first i,he,second i,hf,proof,rfl⟩
  have ready : AffineCoverGrouped.Saturation.run ((fixture false).1,(fixture false).2 ++ selected) =
      some true := by decide +kernel
  exact keeps_learned_subfamily subset ready

theorem changed_bit_invalidates_one_certificate :
    ((fixture false).2.map fun d => d.map (fun e => e.vars)) =
      ((fixture true).2.map fun d => d.map (fun e => e.vars)) ∧
    Certified (fixture false) (first 0) (second 0) ∧
    ¬ Certified (fixture true) (first 0) (second 0) := by
  refine ⟨by decide +kernel,(three_local_certificates 0).2.2,?_⟩
  intro claimed
  let a : Assignment := fun v => (v == 0) || (v == 1)
  have applied : AffineCoverClosure.Holds (cell (fixture true) (first 0) (second 0)) a :=
    (tested_exact _ _).mp (by decide +kernel)
  exact (by decide : false ≠ true)
    ((ask_correct _ false claimed.2.2).mpr ⟨a,applied⟩)

end CanonicalResidual.PhaseJoin.AffineCoverTwoCuts.Learning.Controls

