import ResidualSameScopeNative
import ResidualPhaseRelativeBorderPortChainTables

/-! For a capped formula, test one word per assignment in the fixed order of its names. -/
namespace CanonicalResidual.ClosedComponentSqueeze

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open TwoTerminal (Names)
open SameScopeTrim (value value_poly)
open ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge (bitWords mem_bitWords)

private def wordTable (cap : Nat) : List (List (List Bool)) :=
  (List.range (cap+1)).map bitWords

def assignments (cap : Nat) (ns : Names) : List (List Bool) :=
  (wordTable cap)[ns.length]?.getD []

theorem assignments_of_fits {cap : Nat} {ns : Names} (fits : ns.length ≤ cap) :
    assignments cap ns = bitWords ns.length := by
  have index : ns.length < (wordTable cap).length := by
    simpa [wordTable] using Nat.lt_succ_of_le fits
  rw [assignments,← List.getD_eq_getElem?_getD,List.getD_eq_getElem _ _ index]
  simp [wordTable]

private theorem bit_words_count (n : Nat) : (bitWords n).length = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [bitWords,List.length_append,List.length_map,ih,pow_succ]; omega

theorem assignments_count {cap : Nat} {ns : Names} (fits : ns.length ≤ cap) :
    (assignments cap ns).length = 2^ns.length := by rw [assignments_of_fits fits,bit_words_count]

def localAccepts (cap : Nat) (p : CNF Nat × Names) : Bool :=
  (assignments cap p.2).any (fun w => p.1.eval (value p.2 w))

theorem local_model_sound {cap : Nat} {p : CNF Nat × Names} (answer : localAccepts cap p = true) :
    p.1.Satisfiable := by
  obtain ⟨w,_,model⟩ := List.any_eq_true.mp answer
  exact ⟨_,model⟩

theorem local_model_complete {cap : Nat} {p : CNF Nat × Names} (fits : p.2.length ≤ cap)
    (within : p.1.vars ⊆ p.2) (model : p.1.Satisfiable) : localAccepts cap p = true := by
  obtain ⟨a,accepted⟩ := model
  apply List.any_eq_true.mpr
  refine ⟨p.2.map a,?_,?_⟩
  · rw [assignments_of_fits fits,mem_bitWords,List.length_map]
  · have agrees (v : Nat) (live : v ∈ p.1.vars) : value p.2 (p.2.map a) v = a v := by
      simp [value, List.idxOf_lt_length_iff.2 (within live)]
    exact (CNF.eval_congr agrees).trans accepted

private abbrev C := encCNF
private abbrev N := encNat
private abbrev K := encList N
private abbrev B := encBool
private abbrev W := encList B
private abbrev Ws := encList W
private abbrev P := encPair C K

theorem assignments_poly (cap : Nat) : ComputableInPolyTime (assignments cap) K Ws := by
  have get := listGetDWithInput (const (encIn := K) (encOut := encList Ws) (wordTable cap))
    (length_list N) []
  exact get.of_enc_eq (fun _ => by rw [assignments,List.getD_eq_getElem?_getD])

private theorem check_word_poly :
    ComputableInPolyTime (fun p : (CNF Nat × Names) × List Bool => p.1.1.eval (value p.1.2 p.2))
      (encPair P W) B := by
  let input := encPair P W
  let arg := fst input N
  let named := arg.fst'.snd'.prod arg.snd'
  exact CNF.computableInPolyTime_eval (encV := N)
    (σ := fun p : (CNF Nat × Names) × List Bool => value p.1.2 p.2)
    (fst P W).fst' (value_poly.comp (named.prod (snd input N)))

theorem localAccepts_poly (cap : Nat) : ComputableInPolyTime (localAccepts cap) P B :=
  anyWithInput ((assignments_poly cap).comp (snd C K)) check_word_poly

end CanonicalResidual.ClosedComponentSqueeze
