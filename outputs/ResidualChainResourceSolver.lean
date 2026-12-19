
import ResidualChainResourceWitness

namespace CanonicalResidual.ChainMatching.Resource

open Cslib.Logic.PL
open ChainMatching.Layout (Arranged layout layout_exact)
open SemanticSupport.ChoiceMatching (Choice Lists Matchable representatives representatives_fit
  representatives_injective representatives_length)
open SemanticSupport.ChoiceMatching.Relations (verified)
set_option maxHeartbeats 1850000

def validChoices (ls : Lists) (cs : List Choice) : Bool :=
  (cs.length == ls.length && (cs.zip ls).all (fun p => p.2.contains p.1)) &&
    (cs.dedup.length == cs.length)

theorem validChoices_sound {ls : Lists} {cs : List Choice} (ok : validChoices ls cs = true) :
    Matchable ls := by
  simp only [validChoices,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨length,used⟩,unique⟩ := ok
  have distinct : cs.Nodup := by
    have eq := (List.dedup_sublist cs).eq_of_length unique
    exact eq ▸ List.nodup_dedup cs
  let get (i : Fin ls.length) : Choice := cs[i.val]'(by rw [length]; exact i.isLt)
  refine ⟨get,fun i j equal => Fin.ext (distinct.getElem_inj_iff.mp equal),?_⟩
  intro i
  have idx : i.val < (cs.zip ls).length := by rw [List.length_zip,length,min_self]; exact i.isLt
  have here := List.all_eq_true.mp used _ (List.getElem_mem idx)
  rw [List.getElem_zip] at here
  exact List.contains_iff_mem.mp here

theorem validChoices_complete {ls : Lists} (ok : Matchable ls) :
    validChoices ls (representatives ls) = true := by
  let cs := representatives ls
  have length := representatives_length ls
  have unique : cs.Nodup := by
    apply List.nodup_iff_eq_of_getElem_eq.mpr
    intro i j hi hj eq
    let ii : Fin ls.length := ⟨i,by rwa [← length]⟩
    let jj : Fin ls.length := ⟨j,by rwa [← length]⟩
    have same : cs.getD ii.val (0,0,false) = cs.getD jj.val (0,0,false) := by
      change cs.getD i (0,0,false) = cs.getD j (0,0,false)
      rwa [List.getD_eq_getElem _ _ hi,List.getD_eq_getElem _ _ hj]
    have ids := representatives_injective ok same
    exact congrArg (fun i : Fin ls.length => i.val) ids
  change validChoices ls cs = true
  have len : cs.length = ls.length := length
  simp only [validChoices,Bool.and_eq_true,beq_iff_eq,List.dedup_eq_self.mpr unique,
    len,true_and,and_true]
  apply List.all_eq_true.mpr
  intro p hp
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hp
  have limit : i < ls.length := lt_of_lt_of_le hi (by rw [List.length_zip]; exact min_le_right _ _)
  have left : i < cs.length := by rwa [length]
  have used := representatives_fit ok (⟨i,limit⟩ : Fin ls.length)
  change cs.getD i (0,0,false) ∈ ls[i] at used
  rw [List.getD_eq_getElem _ _ left] at used
  rw [List.getElem_zip]
  exact List.contains_iff_mem.mpr used

theorem validChoices_iff (ls : Lists) :
    validChoices ls (representatives ls) = true ↔ Matchable ls :=
  ⟨validChoices_sound,validChoices_complete⟩

/-- The inner option is a checked model when present and a Hall rejection
    when absent. The outer option is empty when the route gives no verdict. -/
def reportWith (f : CNF Nat) (w : Work) : Option (Option TrueNames) :=
  if verified (compatible f) w.2 then
    let ls := menus w
    let pick := representatives ls
    if validChoices ls pick then
      let result := planNames (network f).1 w pick
      if f.eval result.contains then some (some result) else none
    else some none
  else none

def report (f : CNF Nat) : Option (Option TrueNames) := reportWith f (work f)

theorem report_sat {f : CNF Nat} {model : TrueNames} (yes : report f = some (some model)) :
    f.eval model.contains = true := by
  unfold report reportWith at yes
  split at yes
  · dsimp only at yes
    split at yes
    · split at yes
      · rename_i ok
        obtain rfl := (Option.some.inj (Option.some.inj yes)).symm
        exact ok
      · simp at yes
    · simp at yes
  · simp at yes

theorem report_unsat {f : CNF Nat} (no : report f = some none) : ¬ f.Satisfiable := by
  unfold report reportWith at no
  split at no
  · rename_i shape
    dsimp only at no
    split at no
    · split at no <;> simp at no
    · rename_i unavailable
      rintro ⟨a,model⟩
      exact unavailable (validChoices_complete (matching_necessary shape model))
  · contradiction

theorem report_has_answer {sizes : Lengths} {carrier ticket : Names} {pairs f : CNF Nat}
    (ok : DistinctNames sizes carrier ticket) (hp : PairRows sizes ticket pairs)
    (rel : Arranged f (formula sizes carrier ticket pairs))
    (shape : verified (compatible (layout f)) (work (layout f)).2 = true) :
    ∃ answer, report (layout f) = some answer := by
  by_cases available : Matchable (menus (work (layout f)))
  · have proof := candidate_arranged_ragged ok hp rel shape available
    have final : (layout f).eval (candidate (layout f)).contains = true := by
      rw [layout_exact]
      exact proof
    refine ⟨some (candidate (layout f)),?_⟩
    unfold candidate at final ⊢
    simp [report,reportWith,shape,validChoices_complete available,final]
  · have absent : validChoices (menus (work (layout f))) (representatives (menus (work (layout f)))) = false :=
      Bool.eq_false_of_not_eq_true (fun h => available (validChoices_sound h))
    exact ⟨none,by simp [report,reportWith,shape,absent]⟩

def solve (f : CNF Nat) : Option Bool := (report (layout f)).map Option.isSome

theorem solve_exact {f : CNF Nat} {b : Bool} (hit : solve f = some b) : b = true ↔ f.Satisfiable := by
  obtain ⟨result,read,eq⟩ := Option.map_eq_some_iff.mp hit
  obtain rfl := eq.symm
  cases result with
  | none =>
    have fail := report_unsat read
    have raw : ¬ f.Satisfiable := fun ⟨a,m⟩ => fail ⟨a,by rwa [layout_exact]⟩
    simp [raw]
  | some names =>
    have yes : f.Satisfiable := ⟨names.contains,by simpa only [layout_exact] using report_sat read⟩
    simp [yes]

theorem solve_ragged {sizes : Lengths} {carrier ticket : Names} {pairs f : CNF Nat}
    (ok : DistinctNames sizes carrier ticket) (hp : PairRows sizes ticket pairs)
    (rel : Arranged f (formula sizes carrier ticket pairs))
    (law : SemanticSupport.ChoiceMatching.Relations.Scheme (compatible (layout f))
      (ProjectionWidth.ChoicePair.options (work (layout f)).1.zipIdx) color) :
    ∃ b, solve f = some b ∧ (b = true ↔ f.Satisfiable) := by
  obtain ⟨answer,done⟩ := report_has_answer ok hp rel (palette_checked law)
  have hit : solve f = some answer.isSome := by simp [solve,done]
  exact ⟨_,hit,solve_exact hit⟩

#print axioms validChoices_iff
#print axioms report_sat
#print axioms report_unsat
#print axioms solve_ragged

end CanonicalResidual.ChainMatching.Resource
