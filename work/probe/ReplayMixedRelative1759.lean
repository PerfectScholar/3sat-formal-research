import ModThreeMixedRelativeNative

namespace CanonicalResidual.ModThreeDense.MixedMasks.Relative.Replay

open Cslib.Logic.PL Cslib.Complexity
open Signatures (trace prepare prepare_exact)
open CoordinateMasks (coordinates active)
open PinSummary.ExteriorScope
open BinaryBankHull (Models names)

set_option maxHeartbeats 2300000
set_option maxRecDepth 30000

/- Column order is x, y, four Boolean slack variables, a, b, c, d, h, k.
The slack rows encode the two paths b → h → c and d → k → a. -/
def input : Input := ⟨12,[
  ⟨[1,0,0,0,0,0,2,2,0,0,0,0],0⟩,
  ⟨[0,1,0,0,0,0,0,0,2,2,0,0],0⟩,
  ⟨[0,0,1,0,0,0,0,1,0,0,2,0],0⟩,
  ⟨[0,0,0,1,0,0,0,0,2,0,1,0],0⟩,
  ⟨[0,0,0,0,1,0,0,0,0,1,0,2],0⟩,
  ⟨[0,0,0,0,0,1,2,0,0,0,0,1],0⟩]⟩

private def c : Clause Nat := [(0,true),(1,true)]
private def side : CNF Nat := [c]
private def base : System := coordinates input.width (trace input.width input.rows)
private def fs : BinaryBankHull.Banks := Split.banks base c
private def g : CNF Nat := PairMasks.Contract.core base
private def o : Oracle := GuardImplicationTable.build g

private def atMost : CNF Nat := [[(6,false),(7,false)],[(8,false),(9,false)]]
private def pathOne : CNF Nat := [[(7,false),(10,true)],[(8,true),(10,false)]]
private def pathTwo : CNF Nat := [[(9,false),(11,true)],[(6,true),(11,false)]]
private def expected : CNF Nat := atMost ++ [[(6,true),(8,true)]]

private theorem qualifies : Split.ready base c = true := by decide +kernel
private theorem ports : names fs = [6,7,8,9] := by decide +kernel
private theorem core_shape : g = (atMost ++ pathOne) ++ pathTwo := by decide +kernel

private theorem bank_eval (a : Nat → Bool) : Models fs a ↔ atMost.eval a = true ∧
    (a 6 = true ∨ a 7 = true ∨ a 8 = true ∨ a 9 = true) := by
  have shape : fs = [atMost ++ [[(6,true),(7,true)]], atMost ++ [[(8,true),(9,true)]]] := by
    decide +kernel
  rw [shape]
  simp only [Models,List.mem_cons,List.not_mem_nil,or_false,or_and_right,exists_or,exists_eq_left,
    CNF.eval_append,Bool.and_eq_true,CNF.eval_cons,CNF.eval_nil,Clause.eval_cons,Clause.eval_nil,
    Bool.or_false,Bool.or_eq_true,Bool.and_true,Literal.eval,beq_true]
  tauto

private theorem expected_eval (a : Nat → Bool) : expected.eval a = true ↔
    atMost.eval a = true ∧ (a 6 = true ∨ a 8 = true) := by
  simp [expected,CNF.eval_append,CNF.eval_cons,CNF.eval_nil,Clause.eval_cons,Clause.eval_nil,Literal.eval]

private theorem pathOne_eval (a : Nat → Bool) : pathOne.eval a = true ↔
    (a 7 = true → a 10 = true) ∧ (a 10 = true → a 8 = true) := by
  cases h₇ : a 7 <;> cases h₁₀ : a 10 <;> cases h₈ : a 8 <;>
    simp [pathOne,CNF.eval_cons,CNF.eval_nil,Clause.eval_cons,Clause.eval_nil,Literal.eval,h₇,h₁₀,h₈]

private theorem pathTwo_eval (a : Nat → Bool) : pathTwo.eval a = true ↔
    (a 9 = true → a 11 = true) ∧ (a 11 = true → a 6 = true) := by
  cases h₉ : a 9 <;> cases h₁₁ : a 11 <;> cases h₆ : a 6 <;>
    simp [pathTwo,CNF.eval_cons,CNF.eval_nil,Clause.eval_cons,Clause.eval_nil,Literal.eval,h₉,h₁₁,h₆]

private theorem keep_atMost {a b : Nat → Bool} (same : GuardedCoreProjection.Agree (names fs) b a) :
    atMost.eval b = atMost.eval a := by
  apply CNF.eval_congr
  intro v hv
  apply same
  rw [ports]
  obtain ⟨r,hr,l,hl⟩ := CNF.mem_vars.mp hv
  simp [atMost] at hr
  rcases hr with rfl | rfl <;> simp at hl <;> rcases hl with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> simp

theorem two_paths_exact (a : Nat → Bool) : RelativeModels g fs a ↔ expected.eval a = true := by
  have agree_port {b : Nat → Bool} (keep : GuardedCoreProjection.Agree (names fs) b a) :
      b 6 = a 6 ∧ b 8 = a 8 :=
    ⟨keep 6 (by rw [ports]; simp),keep 8 (by rw [ports]; simp)⟩
  rw [expected_eval]
  constructor
  · rintro ⟨b,binary,hb,keep⟩
    obtain ⟨pair,bits⟩ := (bank_eval b).mp hb
    rw [core_shape,CNF.eval_append,CNF.eval_append,Bool.and_eq_true,Bool.and_eq_true,
      pathOne_eval,pathTwo_eval] at binary
    have x := binary.1.2.2.comp binary.1.2.1
    have y := binary.2.2.comp binary.2.1
    have good : b 6 = true ∨ b 8 = true := by tauto
    rw [(agree_port keep).1,(agree_port keep).2] at good
    exact ⟨(keep_atMost keep) ▸ pair,good⟩
  · rintro ⟨pair,good⟩
    let b (i : Nat) : Bool := if i == 10 then a 8 else if i == 11 then a 6 else a i
    have keep : GuardedCoreProjection.Agree (names fs) b a := by
      intro i hi
      rw [ports] at hi
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl <;> rfl
    have bb : atMost.eval b = true := (keep_atMost keep).trans pair
    have forces₁ : a 7 = true → a 8 = true := by
      intro on
      rcases good with left | right
      · simp [atMost,CNF.eval_cons,CNF.eval_nil,Clause.eval_cons,Clause.eval_nil,Literal.eval,left,on] at pair
      · exact right
    have forces₂ : a 9 = true → a 6 = true := by
      intro on
      rcases good with left | right
      · exact left
      · simp [atMost,CNF.eval_cons,CNF.eval_nil,Clause.eval_cons,Clause.eval_nil,Literal.eval,right,on] at pair
    refine ⟨b,?_,(bank_eval b).mpr ⟨bb,?_⟩,keep⟩
    · rw [core_shape,CNF.eval_append,CNF.eval_append,Bool.and_eq_true,Bool.and_eq_true,pathOne_eval,pathTwo_eval]
      exact ⟨⟨bb,forces₁,id⟩,forces₂,id⟩
    · rcases good with left | right
      · exact Or.inl (show b 6 = true from left)
      · exact Or.inr (Or.inr (Or.inl (show b 8 = true from right)))

theorem two_paths_compile : ∃ out, plan o base c = some out ∧
    ∀ a : Nat → Bool,out.eval a = true ↔ expected.eval a = true := by
  have narrow := PairMasks.Contract.core_width base
  have closed : BoundaryStates.MajorityClosed (RelativeModels g fs) := by
    intro a b d ha hb hd
    exact (two_paths_exact _).mpr (BinaryCoreSummary.widthTwo_majority expected (by decide +kernel)
      a b d ((two_paths_exact _).mp ha) ((two_paths_exact _).mp hb) ((two_paths_exact _).mp hd))
  obtain ⟨out,pick⟩ := (plan_iff narrow qualifies).mpr closed
  exact ⟨out,pick,fun a => (plan_exact narrow pick a).trans (two_paths_exact a)⟩

private def single (j : Nat) (i : Nat) : Bool := i == j

private theorem one_yes (j : Nat) (used : j = 6 ∨ j = 8 ∨ j = 9) : RelativeModels pathOne fs (single j) := by
  refine ⟨single j,?_,?_,fun _ _ => rfl⟩
  · rcases used with rfl | rfl | rfl <;> decide +kernel
  · apply (bank_eval _).mpr
    rcases used with rfl | rfl | rfl <;> decide +kernel

theorem one_path_refuses : plan (GuardImplicationTable.build pathOne) base c = none := by
  have narrow : ∀ r ∈ pathOne,r.length ≤ 2 := by decide +kernel
  have no : ¬ BoundaryStates.MajorityClosed (RelativeModels pathOne fs) := by
    intro close
    have yes := close (single 6) (single 8) (single 9)
      (one_yes 6 (by simp)) (one_yes 8 (by simp)) (one_yes 9 (by simp))
    have zero : (fun i => BoundaryStates.majority (single 6 i) (single 8 i) (single 9 i)) = fun _ => false := by
      funext i
      by_cases h₆ : i = 6 <;> by_cases h₈ : i = 8 <;> by_cases h₉ : i = 9 <;>
        simp_all [single,BoundaryStates.majority]
    rw [zero] at yes
    obtain ⟨b,_,hb,same⟩ := yes
    have atZero : Models fs (fun _ => false) := (BinaryBankHull.agrees_on_names same).mp hb
    simpa using (bank_eval (fun _ => false)).mp atZero |>.2
  cases found : plan (GuardImplicationTable.build pathOne) base c with
  | none => rfl
  | some out => exact (no ((plan_iff narrow qualifies).mp ⟨out,found⟩)).elim

theorem one_path_no_aux : ¬ ∃ q : CNF Nat,(∀ r ∈ q,r.length ≤ 2) ∧ ∀ a : Nat → Bool,
    GuardedCoreProjection.Projects q (names fs) a ↔ RelativeModels pathOne fs a := by
  intro yes
  have thin : ∀ r ∈ pathOne,r.length ≤ 2 := by decide +kernel
  obtain ⟨out,found⟩ := (plan_iff_aux thin qualifies).mpr yes
  rw [one_path_refuses] at found
  contradiction

private theorem short_row_available (n : Nat) (d : Clause Nat) (short : d.length ≤ 2) :
    PairMasks.available (PairMasks.Bucket.Sweep.row n d) = true := by
  let r := PairMasks.Bucket.Sweep.row n d
  let nz := active r.coeffs 0
  let support := nz.map Prod.snd
  have distinct : support.Nodup :=
    ((List.filter_sublist : nz.Sublist r.coeffs.zipIdx).map Prod.snd).nodup
      (List.nodup_zipIdx_map_snd r.coeffs)
  have reads (i : Nat) (hi : i ∈ support) : PairMasks.Peel.reads r i = true := by
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hi
    obtain ⟨seen,nonzero⟩ := List.mem_filter.mp hp
    have got := List.mem_zipIdx_iff_getElem?.mp seen
    unfold PairMasks.Peel.reads
    simpa [List.getD_eq_getElem?_getD,got] using nonzero
  have subset : support ⊆ d.map Prod.fst := by
    intro i hi
    by_contra miss
    have absent : ∀ l ∈ d,l.1 ≠ i := fun l hl eq => miss (eq ▸ List.mem_map_of_mem hl)
    exact Bool.false_ne_true ((PairMasks.Bucket.Sweep.row_unread absent).symm.trans (reads i hi))
  have bound : support.length ≤ 2 := (distinct.length_le_of_subset subset).trans (by simpa using short)
  exact decide_eq_true (show (active r.coeffs 0).length ≤ 2 from by simpa [support,nz] using bound)

attribute [local irreducible] plan in
private theorem compiled_available : ∀ r ∈ forms input.width base side,PairMasks.available r = true := by
  obtain ⟨out,pick,_⟩ := two_paths_compile
  have thin := plan_scope pick
  have availableBase : base.all PairMasks.available = true := by decide +kernel
  intro r hr
  change r ∈ base ++ side.flatMap (compile input.width o base) at hr
  rcases List.mem_append.mp hr with known | added
  · exact List.all_eq_true.mp availableBase r known
  · have singleClause (fn : Clause Nat → System) : side.flatMap fn = fn c := by simp [side]
    have selected : compile input.width o base c = out.map (PairMasks.Bucket.Sweep.row input.width) :=
      congrArg (fun opt : Option (CNF Nat) => opt.elim (Split.compile input.width base c)
        (fun rows => rows.map (PairMasks.Bucket.Sweep.row input.width))) pick
    rw [singleClause,selected] at added
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp added
    exact short_row_available _ d (thin d hd).1

private theorem source_model : Sat (input,side) := by
  refine ⟨fun i => [0,5,6].contains i,?_⟩
  change Holds input.rows (PairMasks.seed input.width (fun i => [0,5,6].contains i)) ∧
    side.eval (fun i => [0,5,6].contains i) = true
  unfold Holds
  decide +kernel

private theorem accepts_thin {q : Problem}
    (checked : (ModThreeDense.checks q.1 && checkSide q.1.width q.2) = true)
    (allRows : ∀ r ∈ forms q.1.width (coordinates q.1.width (trace q.1.width q.1.rows)) q.2,
      PairMasks.available r = true)
    (model : Sat q) : solve q = some true := by
  let n := q.1.width
  let ps := trace n q.1.rows
  let rows := forms n (coordinates n ps) q.2
  have w : Width n q.1.rows := by
    simpa only [ModThreeDense.checks,Width,List.all_eq_true,beq_iff_eq] using
      (Bool.and_eq_true_iff.mp checked).1
  have possible : ModThreeDense.decide q.1 = true := by
    obtain ⟨a,ha,_⟩ := model
    exact (ModThreeDense.decide_exact q.1).mpr ⟨w,PairMasks.seed n a,by simp [PairMasks.seed,n],ha⟩
  have prepared : prepare q.1 = some ps := by
    simp only [prepare_exact q.1 w,possible,ite_true,ps,n]
  obtain ⟨reduced,built⟩ := PairMasks.build_exists allRows
  have direct : PairMasks.verdict rows = some (TwoSAT.solve reduced) :=
    congrArg (Option.map TwoSAT.solve) built
  have localVerdict : PairMasks.Contract.verdict n rows = some (TwoSAT.solve reduced) := by
    simp only [PairMasks.Contract.verdict,direct,Option.orElse_some]
  have answered : solve q = some (TwoSAT.solve reduced) := by
    have reducedRoute : verdict n ps q.2 = some (TwoSAT.solve reduced) := by
      change (PairMasks.Contract.verdict n rows).orElse _ = _
      simp only [localVerdict,Option.orElse_some]
    simpa only [solve,checked,ite_true,prepared,Option.elim_some,n] using reducedRoute
  exact answered.trans (congrArg some ((solve_exact answered).mpr model))

theorem two_paths_solve : solve (input,side) = some true :=
  accepts_thin (by decide +kernel) compiled_available source_model

end CanonicalResidual.ModThreeDense.MixedMasks.Relative.Replay
