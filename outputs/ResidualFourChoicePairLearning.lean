import ResidualFourChoiceJointRefutationSolve

/-! Probe a pair once, publish its refutation in both directions, and retain
    a satisfying probe as a witness for the entire relation network. -/
namespace CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Replacement.PairLearning

open JointRefutation (condition condition_exact)
open ThinTorso (EdgeMatrix lookup)

abbrev Cell (n : Nat) := Tag n × Tag n

def cellValue {n : Nat} (edges : Edges n) (c : Cell n) : Bool :=
  edges c.1.1 c.2.1 c.1.2 c.2.2

def selected {n : Nat} (w : Fin n → Choice) (c : Cell n) : Prop :=
  w c.1.1 = c.1.2 ∧ w c.2.1 = c.2.2

def cells {n : Nat} : List (Cell n) :=
  (allTags n).flatMap fun a => (allTags n).map (a,·)

theorem cells_mem {n : Nat} (c : Cell n) : c ∈ cells (n := n) :=
  List.mem_flatMap.mpr ⟨c.1,allTags_mem _,List.mem_map.mpr ⟨c.2,allTags_mem _,by cases c; rfl⟩⟩

theorem cells_count (n : Nat) : (cells (n := n)).length = (4*n)*(4*n) := by
  simp [cells,List.length_flatMap,List.map_const',List.sum_replicate,allTags_count,Nat.mul_comm]

def active {n : Nat} (edges : Edges n) : Nat :=
  ((cells (n := n)).filter (cellValue edges)).length

theorem active_le {n : Nat} (edges : Edges n) : active edges ≤ (4*n)*(4*n) :=
  (List.length_filter_le _ _).trans_eq (cells_count n)

def eligible {n : Nat} (edges : Edges n) (c : Cell n) : Bool :=
  (c.1.1 ≤ c.2.1) && cellValue edges c && agrees edges c.1 c.2 &&
    edges c.1.1 c.1.1 c.1.2 c.1.2 && edges c.2.1 c.2.1 c.2.2 c.2.2

def probe {n : Nat} (edges : Edges n) (live : List (Tag n)) (c : Cell n) : Option Bool :=
  if eligible edges c then
    ThinTorso.solveSaturated (lookup (materialize edges (condition edges live [c.1,c.2])))
  else none

theorem probe_exact {n : Nat} {edges : Edges n} {c : Cell n} {b : Bool}
    (ran : probe edges (initial edges) c = some b) :
    b = true ↔ ∃ w, original edges w ∧ selected w c := by
  by_cases good : eligible edges c = true
  · have tested : ThinTorso.solveSaturated
        (lookup (materialize edges (condition edges (initial edges) [c.1,c.2]))) = some b := by
      simpa only [probe,good,↓reduceIte] using ran
    exact (ThinTorso.solveSaturated_exact tested).trans (exists_congr fun w => by
      rw [materialize_exact,condition_exact,initial_exact]
      simp [selected])
  · simp [probe,good] at ran

theorem probe_active {n : Nat} {edges : Edges n} {live : List (Tag n)} {c : Cell n} {b : Bool}
    (ran : probe edges live c = some b) : cellValue edges c = true := by
  by_cases good : eligible edges c = true
  · simp only [eligible,Bool.and_eq_true] at good
    exact good.1.1.1.2
  · simp [probe,good] at ran

-- A found model short-circuits the round. Otherwise return all new exclusions.
def scan {n : Nat} (edges : Edges n) (live : List (Tag n)) :
    List (Cell n) → Option (List (Cell n))
  | [] => some []
  | c::rest =>
      match probe edges live c with
      | some true => none
      | some false => (scan edges live rest).map (c::·)
      | none => scan edges live rest

theorem scan_witness {n : Nat} {edges : Edges n} {cs : List (Cell n)}
    (ran : scan edges (initial edges) cs = none) : ∃ w, original edges w := by
  induction cs with
  | nil => simp [scan] at ran
  | cons c rest ih =>
      cases tested : probe edges (initial edges) c with
      | none => exact ih (by simpa [scan,tested] using ran)
      | some b =>
          cases b
          · exact ih (by simpa [scan,tested] using ran)
          · obtain ⟨w,model,_⟩ := (probe_exact tested).mp rfl
            exact ⟨w,model⟩

theorem scan_excludes {n : Nat} {edges : Edges n} {cs bad : List (Cell n)}
    (ran : scan edges (initial edges) cs = some bad) :
    ∀ c ∈ bad, c ∈ cs ∧ cellValue edges c = true ∧
      ∀ w, original edges w → ¬ selected w c := by
  induction cs generalizing bad with
  | nil =>
      simp only [scan,Option.some.injEq] at ran
      subst bad
      simp
  | cons c rest ih =>
      cases tested : probe edges (initial edges) c with
      | none =>
          have kept := ih (by simpa [scan,tested] using ran)
          exact fun d hd => ⟨List.mem_cons_of_mem _ (kept d hd).1,(kept d hd).2⟩
      | some b =>
          cases b
          · cases more : scan edges (initial edges) rest with
            | none => simp [scan,tested,more] at ran
            | some tail =>
                simp only [scan,tested,more,Option.map_some,Option.some.injEq] at ran
                subst bad
                intro d used
                rcases List.mem_cons.mp used with rfl | inTail
                · exact ⟨List.mem_cons_self,probe_active tested,fun w model fixes =>
                    Bool.false_ne_true ((probe_exact tested).mpr ⟨w,model,fixes⟩)⟩
                · obtain ⟨inRest,on,deny⟩ := ih more d inTail
                  exact ⟨List.mem_cons_of_mem _ inRest,on,deny⟩
          · simp [scan,tested] at ran

def writePair {n : Nat} (edges : Edges n) (bad : List (Cell n))
    (i j : Fin n) (a b : Choice) : Bool :=
  edges i j a b && !(bad.contains ((i,a),(j,b)) || bad.contains ((j,b),(i,a)))

def writeMatrix {n : Nat} (edges : Edges n) (bad : List (Cell n)) : EdgeMatrix n :=
  Vector.ofFn fun i => Vector.ofFn fun j => Vector.ofFn fun a : Fin 4 => Vector.ofFn fun b : Fin 4 =>
    writePair edges bad i j (fromIndex a) (fromIndex b)

@[local simp] private theorem get_ofFn {A : Type} {n : Nat} (f : Fin n → A) (i : Fin n) :
    (Vector.ofFn f).get i = f i := by
  change (Vector.ofFn f)[i.val]'i.isLt = _
  rw [Vector.getElem_ofFn]

theorem writeMatrix_lookup {n : Nat} (edges : Edges n) (bad : List (Cell n))
    (i j : Fin n) (a b : Choice) :
    lookup (writeMatrix edges bad) i j a b = writePair edges bad i j a b := by
  simp [lookup,writeMatrix,fromIndex_inverse]

theorem writeMatrix_exact {n : Nat} {edges : Edges n} {bad : List (Cell n)}
    (sound : ∀ c ∈ bad, ∀ w, original edges w → ¬ selected w c)
    (w : Fin n → Choice) : original (lookup (writeMatrix edges bad)) w ↔ original edges w := by
  constructor
  · intro model i j
    have ok := model i j
    rw [writeMatrix_lookup,writePair,Bool.and_eq_true] at ok
    exact ok.1
  · intro model i j
    have forward : ((i,w i),(j,w j)) ∉ bad :=
      fun mem => sound _ mem w model ⟨rfl,rfl⟩
    have backward : ((j,w j),(i,w i)) ∉ bad :=
      fun mem => sound _ mem w model ⟨rfl,rfl⟩
    simp [writeMatrix_lookup,writePair,model i j,forward,backward]

theorem writeMatrix_progress {n : Nat} {edges : Edges n} {bad : List (Cell n)}
    {c : Cell n} (mem : c ∈ bad) (on : cellValue edges c = true) :
    active (lookup (writeMatrix edges bad)) < active edges := by
  have test (d : Cell n) :
      cellValue (lookup (writeMatrix edges bad)) d = true →
        cellValue edges d = true := by
    cases d with
    | mk a b =>
        simp only [cellValue,writeMatrix_lookup,writePair,Bool.and_eq_true]
        exact And.left
  have off : cellValue (lookup (writeMatrix edges bad)) c = false := by
    rcases c with ⟨a,b⟩
    simp [cellValue,writeMatrix_lookup,writePair,mem]
  have eq :
      (cells.filter (cellValue (lookup (writeMatrix edges bad)))) =
        ((cells.filter (cellValue edges)).filter (cellValue (lookup (writeMatrix edges bad)))) := by
    rw [List.filter_filter]
    apply List.filter_congr
    intro d _
    cases yes : cellValue (lookup (writeMatrix edges bad)) d
    · simp
    · simp [test d yes]
  unfold active
  rw [eq,List.length_filter_lt_length_iff_exists]
  exact ⟨c,List.mem_filter.mpr ⟨cells_mem c,on⟩,by simp [off]⟩

def learn {n : Nat} (edges : Edges n) : Option (List (Cell n)) :=
  scan edges (initial edges) cells

def closeFuel {n : Nat} : Nat → Edges n → Option Bool
  | 0, edges => ThinTorso.solveSaturated edges
  | k+1, edges =>
      match ThinTorso.solveSaturated edges with
      | some b => some b
      | none =>
          match learn edges with
          | none => some true
          | some [] => none
          | some (c::bad) => closeFuel k (lookup (writeMatrix edges (c::bad)))

theorem closeFuel_exact {n : Nat} (k : Nat) (edges : Edges n) {b : Bool}
    (done : closeFuel k edges = some b) : b = true ↔ ∃ w, original edges w := by
  induction k generalizing edges with
  | zero => exact ThinTorso.solveSaturated_exact done
  | succ k ih =>
      cases base : ThinTorso.solveSaturated edges with
      | some a => exact ThinTorso.solveSaturated_exact (by simpa [closeFuel,base] using done)
      | none =>
          cases ran : learn edges with
          | none =>
              have sat := scan_witness ran
              have eq : true = b := by simpa [closeFuel,base,ran] using done
              exact ⟨fun _ => sat,fun _ => eq.symm⟩
          | some bad =>
              cases bad with
              | nil => simp [closeFuel,base,ran] at done
              | cons c tail =>
                  have after := ih (lookup (writeMatrix edges (c::tail)))
                    (by simpa [closeFuel,base,ran] using done)
                  exact after.trans (exists_congr (writeMatrix_exact
                    (fun d used => (scan_excludes ran d used).2.2)))

theorem closeFuel_at_stall {n : Nat} (k : Nat) (edges : Edges n)
    (budget : active edges < k) (stalled : closeFuel k edges = none) :
    ∃ out, (∀ w, original out w ↔ original edges w) ∧
      ThinTorso.solveSaturated out = none ∧ learn out = some [] := by
  induction k generalizing edges with
  | zero => omega
  | succ k ih =>
      cases base : ThinTorso.solveSaturated edges with
      | some b => simp [closeFuel,base] at stalled
      | none =>
          cases ran : learn edges with
          | none => simp [closeFuel,base,ran] at stalled
          | some bad =>
              cases bad with
              | nil => exact ⟨edges,fun _ => Iff.rfl,base,ran⟩
              | cons c tail =>
                  have cuts := scan_excludes ran
                  have down := writeMatrix_progress (List.mem_cons_self (a := c) (l := tail))
                    (cuts c List.mem_cons_self).2.1
                  have enough : active (lookup (writeMatrix edges (c::tail))) < k := by omega
                  obtain ⟨out,models,emptyBase,emptyLearn⟩ := ih _ enough
                    (by simpa [closeFuel,base,ran] using stalled)
                  exact ⟨out,fun w => (models w).trans
                    (writeMatrix_exact (fun d used => (cuts d used).2.2) w),emptyBase,emptyLearn⟩

-- Count one possible query per candidate per fuelled pass, including all
-- candidates bypassed by eligibility or by a previously found model.
def probeEnvelope {n : Nat} (edges : Edges n) : Nat :=
  (active edges + 1) * (cells (n := n)).length

theorem probeEnvelope_le {n : Nat} (edges : Edges n) :
    probeEnvelope edges ≤ ((4*n)*(4*n)+1) * ((4*n)*(4*n)) := by
  rw [probeEnvelope,cells_count]
  exact Nat.mul_le_mul_right _ (Nat.succ_le_succ (active_le edges))

def solveWithPairLearning {n : Nat} (edges : Edges n) : Option Bool :=
  let q := Transport.quotient edges (Transport.discover edges)
  (closeFuel (active q + 1) q).orElse (fun _ => JointRefutation.solveWithJointRefutation edges)

theorem solveWithPairLearning_exact {n : Nat} {edges : Edges n} {b : Bool}
    (done : solveWithPairLearning edges = some b) : b = true ↔ ∃ w, original edges w := by
  let q := Transport.quotient edges (Transport.discover edges)
  cases ran : closeFuel (active q + 1) q with
  | none =>
      exact JointRefutation.solveWithJointRefutation_exact
        (by simpa [solveWithPairLearning,q,ran] using done)
  | some a =>
      have eq : a = b := by simpa [solveWithPairLearning,q,ran] using done
      exact (closeFuel_exact _ _ (eq ▸ ran)).trans (Transport.quotient_exact edges)

theorem solveWithPairLearning_split_exact {n : Nat} {edges : Edges n} {b : Bool}
    (done : solveWithPairLearning edges = some b) :
    b = true ↔ (splitWithEdges edges).Satisfiable :=
  (solveWithPairLearning_exact done).trans (splitWithEdges_exact edges).symm

end CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Replacement.PairLearning
