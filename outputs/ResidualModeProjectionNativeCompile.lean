import ResidualModeProjectionNativeSolver
import ResidualFourChoiceRecodingCompile

namespace CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Indexed

open Cslib.Logic.PL Cslib.Complexity

set_option maxRecDepth 19500
set_option maxHeartbeats 1750000

def localRows (rs : Relation) (p q : Mode) : CNF Port :=
  (BinaryCoreSummary.catalog ports).filter fun c =>
    rs.all fun a => c.eval (pack (encode p a.1) (encode q a.2))

theorem local_rows_eq (rs : Relation) (p q : Mode) :
    localRows rs p q = localCNF (fun a b => rs.contains (a,b)) p q := by
  unfold localRows localCNF BinaryCoreSummary.summary
  apply List.filter_congr
  intro c _
  apply Bool.eq_iff_iff.mpr
  change (rs.all (fun a => c.eval (pack (encode p a.1) (encode q a.2))) = true) ↔
    ((choices.flatMap fun a => (choices.filter fun b => rs.contains (decode p a,decode q b)).map (pack a)).all
      (fun a => c.eval a)) = true
  rw [List.all_eq_true,List.all_eq_true]
  constructor
  · intro given a used
    obtain ⟨x,_,seen⟩ := List.mem_flatMap.mp used
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp seen
    have h : (decode p x,decode q y) ∈ rs := List.contains_iff_mem.mp (List.mem_filter.mp hy).2
    simpa only [encode_decode] using given _ h
  · intro given a ha
    have inside : pack (encode p a.1) (encode q a.2) ∈
        choices.flatMap (fun x => (choices.filter fun y => rs.contains (decode p x,decode q y)).map (pack x)) :=
      List.mem_flatMap.mpr ⟨_,mem_choices _,List.mem_map_of_mem (List.mem_filter.mpr
        ⟨mem_choices _,by simpa only [decode_encode] using List.contains_iff_mem.mpr ha⟩)⟩
    exact given _ inside

def tag (v : Nat × Bool) : Nat := 2*v.1 + v.2.toNat

theorem tag_inj : Function.Injective tag := by
  rintro ⟨i,a⟩ ⟨j,b⟩ eq
  cases a <;> cases b <;> simp [tag] at eq ⊢ <;> omega

def labels (i j : Nat) : Port → Nat × Bool := Sum.elim (fun b => (i,b)) (fun b => (j,b))

def pairedRows (s : SquareInput) (w : Reading) : CNF (Nat × Bool) :=
  s.1.flatMap fun i => s.1.flatMap fun j =>
    (localRows (relation s i j) (reading w i) (reading w j)).relabel (labels i j)

def numbered (s : SquareInput) (w : Reading) : CNF Nat := (pairedRows s w).relabel tag

def SquareModel (s : SquareInput) (a : Nat → Choice) : Prop :=
  ∀ i ∈ s.1, ∀ j ∈ s.1, legalPair s i j (a i) (a j) = true

def squareAt (a : Nat × Bool → Bool) (i : Nat) : Choice := (a (i,false),a (i,true))

theorem paired_rows_eval {s : SquareInput} {w : Reading} (works : IsRecoding s (reading w))
    (a : Nat × Bool → Bool) :
    (pairedRows s w).eval a = true ↔ SquareModel s (fun i => decode (reading w i) (squareAt a i)) := by
  have endpoint (i : Nat) (hi : i ∈ s.1) (j : Nat) (hj : j ∈ s.1) :
      ((localRows (relation s i j) (reading w i) (reading w j)).relabel (labels i j)).eval a = true ↔
        legalPair s i j (decode (reading w i) (squareAt a i)) (decode (reading w j) (squareAt a j)) = true := by
    have closed : Compatible (fun x y => (relation s i j).contains (x,y) = true) (reading w i) (reading w j) := by
      simpa only [List.contains_iff_mem, relation, List.mem_filter, mem_choicePairs, true_and] using works i hi j hj
    rw [CNF.eval_relabel,local_rows_eq,localCNF_exact closed]
    change (relation s i j).contains (decode (reading w i) (squareAt a i),decode (reading w j) (squareAt a j))
      = true ↔ _
    rw [List.contains_iff_mem]
    simp only [relation,List.mem_filter,mem_choicePairs,true_and]
  constructor
  · intro yes i hi j hj
    apply (endpoint i hi j hj).mp
    exact (CNF.eval_eq_true_iff ..).mpr (fun c hc => (CNF.eval_eq_true_iff ..).mp yes c
      (List.mem_flatMap.mpr ⟨i,hi,List.mem_flatMap.mpr ⟨j,hj,hc⟩⟩))
  · intro model
    apply (CNF.eval_eq_true_iff ..).mpr
    intro c used
    obtain ⟨i,hi,tail⟩ := List.mem_flatMap.mp used
    obtain ⟨j,hj,hc⟩ := List.mem_flatMap.mp tail
    exact (CNF.eval_eq_true_iff ..).mp ((endpoint i hi j hj).mpr (model i hi j hj)) c hc

theorem numbered_exact {s : SquareInput} {w : Reading} (works : IsRecoding s (reading w)) :
    (numbered s w).Satisfiable ↔ ∃ a, SquareModel s a := by
  rw [numbered,CNF.satisfiable_relabel tag_inj]
  constructor
  · rintro ⟨a,found⟩
    exact ⟨_,(paired_rows_eval works a).mp found⟩
  · rintro ⟨a,found⟩
    let q (x : Nat × Bool) := bit (encode (reading w x.1) (a x.1)) x.2
    have same (i : Nat) : decode (reading w i) (squareAt q i) = a i := decode_encode _ _
    exact ⟨q,(paired_rows_eval works q).mpr (by simpa only [same] using found)⟩

theorem numbered_width (s : SquareInput) (w : Reading) :
    ∀ c ∈ numbered s w,c.length ≤ 2 := by
  intro c found
  obtain ⟨row,hu,rfl⟩ := List.mem_map.mp found
  obtain ⟨i,_,tail⟩ := List.mem_flatMap.mp hu
  obtain ⟨j,_,rest⟩ := List.mem_flatMap.mp tail
  obtain ⟨original,old,rfl⟩ := List.mem_map.mp rest
  have bound := ((BinaryCoreSummary.catalog_spec ..).mp (List.mem_filter.mp old).1).1
  simpa [Clause.relabel] using bound

def solveSquareInput (s : SquareInput) : Option Bool :=
  (recognize s).map fun w => TwoSAT.solve (numbered s w)

theorem solve_squared_exact {s : SquareInput} {v : Bool} (hit : solveSquareInput s = some v) :
    v = true ↔ ∃ a, SquareModel s a := by
  cases selected : recognize s with
  | none => simp [solveSquareInput,selected] at hit
  | some w =>
    have eq : TwoSAT.solve (numbered s w) = v := by simpa [solveSquareInput,selected] using hit
    rw [← eq,TwoSAT.solve_eq_true_iff,and_iff_right (numbered_width s w)]
    exact numbered_exact (recognize_sound selected)

theorem solve_squared_defined (s : SquareInput) :
    (solveSquareInput s).isSome = true ↔ ∃ w, IsRecoding s w := by
  rw [← recognize_exact]
  unfold solveSquareInput
  cases recognize s <;> rfl

#print axioms local_rows_eq
#print axioms paired_rows_eval
#print axioms numbered_exact
#print axioms solve_squared_exact
#print axioms solve_squared_defined

end CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Indexed
