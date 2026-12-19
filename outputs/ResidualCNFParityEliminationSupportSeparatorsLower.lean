import ResidualCNFParityEliminationSupportSeparatorsControls

namespace CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Separators.Controls

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.PhaseJoin.AffineRows (Eqn)
open CanonicalResidual.AffineFrameConsequences (hull hull_holds)
open CanonicalResidual.AffineRelativeBasis (holds_append select_exact)

set_option maxHeartbeats 3300000
set_option maxRecDepth 8800

theorem key_injective : Function.Injective key := by
  intro e d same
  have equal : edgeId e = edgeId d := by
    change 2 * edgeId e + 1 = 2 * edgeId d + 1 at same
    omega
  change Nat.pair e.1 e.2 = Nat.pair d.1 d.2 at equal
  exact Prod.ext (Nat.pair_eq_pair.mp equal).1 (Nat.pair_eq_pair.mp equal).2

private theorem right_injective : Function.Injective right := by
  intro i j h
  have equal := congrArg Prod.snd h
  change i+3 = j+3 at equal
  omega

noncomputable def probe {n : Nat} (bits : Fin n → Bool) (v : Nat) : Bool := by
  classical
  exact if h : ∃ i : Fin n, v = key (right i.val) then bits h.choose else false

private theorem probe_right {n : Nat} (bits : Fin n → Bool) (i : Fin n) :
    probe bits (key (right i.val)) = bits i := by
  classical
  have hasIndex : ∃ j : Fin n, key (right i.val) = key (right j.val) := ⟨i,rfl⟩
  have unique : hasIndex.choose = i := Fin.ext (right_injective (key_injective hasIndex.choose_spec.symm))
  simp only [probe,dite_eq_left hasIndex,unique]

private theorem probe_center {n : Nat} (bits : Fin n → Bool) : probe bits (key center) = false := by
  classical
  have no : ¬ ∃ i : Fin n, key center = key (right i.val) := by
    rintro ⟨i,h⟩
    have ends := congrArg Prod.snd (key_injective h)
    change 2 = i.val + 3 at ends
    omega
  simp [probe,no]

private theorem probe_left {n : Nat} (bits : Fin n → Bool) (i : Nat) :
    probe bits (key (left i)) = false := by
  classical
  have no : ¬ ∃ j : Fin n, key (left i) = key (right j.val) := by
    rintro ⟨j,h⟩
    have ends := congrArg Prod.fst (key_injective h)
    change 1 = 2 at ends
    omega
  simp [probe,no]

private theorem parity_add (vs : List Nat) (a b : Nat → Bool) :
    (vs.map fun v => a v + b v).sum = (vs.map a).sum + (vs.map b).sum := by
  induction vs with
  | nil => rfl
  | cons v rest ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    ac_rfl

private theorem parity_zero (vs : List Nat) : (vs.map fun _ => false).sum = false := by
  induction vs with
  | nil => rfl
  | cons v rest ih => rw [List.map_cons,List.sum_cons,ih]; rfl

private theorem zero_cycles (n : Nat) : (cycleBoard (supportEdges (book n))).Holds (fun _ => false) :=
  (cycleBoard_exact _ _).mpr ⟨fun _ => false,fun _ _ => rfl⟩

private theorem all_hull (n : Nat) (a : Nat → Bool) : (hull (labelFrame (book n))).Holds a :=
  hull_holds (frame_width (book_shape n)) (book_frame_taut n a)

private theorem triangle_bit (p : Potential) (i : Nat) :
    edgeBit p (right i) = edgeBit p center + edgeBit p (left i) := by
  change (p 2 ^^ p (i+3)) = (p 1 ^^ p 2) + (p 1 ^^ p (i+3))
  cases p 1 <;> cases p 2 <;> cases p (i+3) <;> rfl

noncomputable def signature (n : Nat) (bits : Fin n → Bool) :
    Fin ((residual (book n)).length) → Bool :=
  fun r => ((residual (book n))[r.val].vars.map (probe bits)).sum

private theorem signature_injective (n : Nat) : Function.Injective (signature n) := by
  intro x y equal
  let delta (v : Nat) : Bool := probe x v + probe y v
  let board := cycleBoard (supportEdges (book n))
  let binaryHull := hull (labelFrame (book n))
  have base : (residual (book n)).Holds (fun _ => false) :=
    (select_exact binaryHull board _ (all_hull n _)).mpr (zero_cycles n)
  have passes : (residual (book n)).Holds delta := by
    intro eq he
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp he
    have same := congrFun equal ⟨i,hi⟩
    change (((residual (book n))[i].vars.map (probe x)).sum) =
      (((residual (book n))[i].vars.map (probe y)).sum) at same
    have rhsZero : (residual (book n))[i].rhs = false :=
      (base _ (List.getElem_mem hi)).symm.trans (parity_zero _)
    change ((residual (book n))[i].vars.map delta).sum = _
    rw [rhsZero,parity_add,same]
    cases (((residual (book n))[i].vars.map (probe y)).sum) <;> decide
  have valid : board.Holds delta := (select_exact binaryHull board delta (all_hull n delta)).mp passes
  obtain ⟨p,labels⟩ := (cycleBoard_exact _ _).mp valid
  funext i
  have spine := labels center ((support_book n center).mpr (Or.inl rfl))
  have leftArm := labels (left i.val) ((support_book n (left i.val)).mpr (Or.inr ⟨i.val,i.isLt,Or.inl rfl⟩))
  have rightArm := labels (right i.val) ((support_book n (right i.val)).mpr (Or.inr ⟨i.val,i.isLt,Or.inr rfl⟩))
  change edgeBit p center = delta (key center) at spine
  change edgeBit p (left i.val) = delta (key (left i.val)) at leftArm
  change edgeBit p (right i.val) = delta (key (right i.val)) at rightArm
  simp only [delta,probe_center,probe_left,probe_right] at spine leftArm rightArm
  rw [triangle_bit,spine,leftArm] at rightArm
  have sameBit : ∀ a b : Bool, false = a + b → a = b := by decide +kernel
  exact sameBit _ _ rightArm

theorem book_relative_rank_lower (n : Nat) : n ≤ (residual (book n)).length := by
  have card := Fintype.card_le_of_injective (signature n) (signature_injective n)
  simpa only [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,Nat.pow_le_pow_iff_right (by decide : 1 < (2 : Nat))]
    using card

def triangleRow (i : Nat) : Eqn := ⟨[key center,key (left i),key (right i)],false⟩

private theorem triangleRow_exact (i : Nat) (a : Nat → Bool) :
    (triangleRow i).Holds a ↔ a (key (right i)) = a (key center) + a (key (left i)) := by
  simp only [triangleRow,AffineEquation.Holds,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
  cases a (key center) <;> cases a (key (left i)) <;> cases a (key (right i)) <;> decide

theorem book_cycle_rows (n : Nat) (a : Nat → Bool) :
    AffineSystem.Holds ((List.range n).map triangleRow) a ↔ (cycleBoard (supportEdges (book n))).Holds a := by
  rw [cycleBoard_exact]
  constructor
  · intro model
    let p (v : Nat) : Bool := if v = 1 then false else if v = 2 then a (key center) else a (key (left (v-3)))
    have atTip (i : Nat) : p (i+3) = a (key (left i)) := by
      have notFirst : i+3 ≠ 1 := by omega
      have notSecond : i+3 ≠ 2 := by omega
      simp [p,notFirst,notSecond]
    have c : edgeBit p center = a (key center) := by simp [edgeBit,p,center]
    have l (i : Nat) : edgeBit p (left i) = a (key (left i)) := by
      change (p 1 ^^ p (i+3)) = _
      rw [atTip,show p 1 = false by simp [p]]
      simp
    refine ⟨p,?_⟩
    intro e used
    rcases (support_book n e).mp used with rfl | ⟨i,hi,rfl | rfl⟩
    · exact c
    · exact l i
    · rw [triangle_bit,c,l]
      exact ((triangleRow_exact i a).mp (model _ (List.mem_map_of_mem (List.mem_range.mpr hi)))).symm
  · rintro ⟨p,labels⟩ r used
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp used
    have position := List.mem_range.mp hi
    have c := labels center ((support_book n center).mpr (Or.inl rfl))
    have l := labels (left i) ((support_book n (left i)).mpr (Or.inr ⟨i,position,Or.inl rfl⟩))
    have q := labels (right i) ((support_book n (right i)).mpr (Or.inr ⟨i,position,Or.inr rfl⟩))
    exact (triangleRow_exact i a).mpr (q.symm.trans ((triangle_bit p i).trans (congrArg₂ (· + ·) c l)))

theorem book_relative_rank_exact (n : Nat) : (residual (book n)).length = n := by
  let board := cycleBoard (supportEdges (book n))
  let binaryHull := hull (labelFrame (book n))
  have affineOK : XORSAT.Satisfiable (board ++ binaryHull) :=
    ⟨_,(holds_append _ _ (fun _ => false)).mpr ⟨zero_cycles n,all_hull n _⟩⟩
  have cap := AffineRelativeBasis.select_minimal binaryHull board ((List.range n).map triangleRow) affineOK
    (fun a _ => book_cycle_rows n a)
  exact (show (residual (book n)).length ≤ n from by simpa [residual,board,binaryHull] using cap).antisymm
    (book_relative_rank_lower n)

theorem global_declines {n k : Nat} (over : k < n) : Cycles.run k (book n) = none := by
  have frameOK : (labelFrame (book n)).Satisfiable := ⟨_,book_frame_taut n (fun _ => false)⟩
  have affineOK : XORSAT.Satisfiable (cycleBoard (supportEdges (book n)) ++ hull (labelFrame (book n))) :=
    ⟨_,(holds_append _ _ (fun _ => false)).mpr ⟨zero_cycles n,all_hull n _⟩⟩
  have notFit : ¬ (residual (book n)).length ≤ k := fun eq => (Nat.not_le_of_lt over) ((book_relative_rank_lower n).trans eq)
  have no : ¬ (Cycles.run k (book n)).isSome = true := by
    rw [run_domain (book_shape n)]
    simp [frameOK,affineOK,notFit]
  cases seen : Cycles.run k (book n) <;> simp_all

end CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Separators.Controls
