import ResidualBinaryTorsoCenterSaturationNative
import ResidualBinaryTorsoCenterBinaryGuardCoverage

namespace CanonicalResidual.BinaryTorsoPath.TwoCut.CenterSelector.Saturation

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.PinSummary.ExteriorScope
open CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.CoverageAnchors.SharedPhases.DoublePhases.SharedTorso

def wire (i : Nat) : CNF Nat :=
  [[(0,true),(i,false),(i+1,true)],[(0,false),(i,true),(i+1,false)]]

def links (i : Nat) : Nat → CNF Nat
  | 0 => []
  | n+1 => wire i ++ links (i+1) n

def stage (i n : Nat) : CNF Nat := Guards.screen (0,i) true ++ links i n

private theorem later_wire_unchanged {i j : Nat} (iPos : 0 < i) (later : i < j) :
    (wire j).flatMap (output (0,i) 0) = wire j := by
  have j0 : j ≠ 0 := by omega
  have ji : j ≠ i := by omega
  have ki : j+1 ≠ i := by omega
  simp [wire,output,CenterContraction.touches,CenterContraction.hit,remainder,outside,List.filter_cons,
    j0,ji,ki,Ne.symm j0,Ne.symm ji,Ne.symm ki,Nat.ne_of_gt iPos]

private theorem later_links_unchanged {i j : Nat} (iPos : 0 < i) (later : i < j) (n : Nat) :
    (links j n).flatMap (output (0,i) 0) = links j n := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    simp only [links,List.flatMap_append,later_wire_unchanged iPos later,ih (j := j+1) (by omega)]

theorem merge_stage_succ {i : Nat} (iPos : 0 < i) (n : Nat) :
    merge (stage i (n+1),(0,i)) = stage (i+1) n := by
  have base : (Guards.screen (0,i) true).flatMap (output (0,i) 0) = [] := by
    simp [Guards.screen,output,CenterContraction.touches,CenterContraction.hit]
  have hd : (wire i).flatMap (output (0,i) 0) = Guards.screen (0,i+1) true := by
    have old : i ≠ 0 := Nat.ne_of_gt iPos
    simp [wire,Guards.screen,output,CenterContraction.touches,CenterContraction.hit,remainder,outside,old,Ne.symm old]
  change ((Guards.screen (0,i) true) ++ (wire i ++ links (i+1) n)).flatMap (output (0,i) 0) = _
  rw [List.flatMap_append,List.flatMap_append,base,hd,later_links_unchanged iPos (by omega),List.nil_append]
  rfl

theorem merge_stage_zero (i : Nat) : merge (stage i 0,(0,i)) = [] := by
  simp [merge,stage,links,Guards.screen,output,CenterContraction.touches,CenterContraction.hit]

private theorem links_shape (i n : Nat) {r : Clause Nat} (h : r ∈ links i n) :
    r.length = 3 ∧ r.head?.map Prod.fst = some 0 := by
  induction n generalizing i with
  | zero => simp [links] at h
  | succ n ih =>
    rcases List.mem_append.mp h with head | tail
    · simp only [wire,List.mem_cons,List.not_mem_nil,or_false] at head
      rcases head with rfl | rfl <;> exact ⟨rfl,rfl⟩
    · exact ih (i+1) tail

private theorem stage_binary_part (i n : Nat) : binaryPart (stage i n) = Guards.screen (0,i) true := by
  let short (r : Clause Nat) := Decidable.decide (r.length ≤ 2)
  have remove : (links i n).filter short = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro r hr
    simp [short,(links_shape i n hr).1]
  change (Guards.screen (0,i) true ++ links i n).filter short = _
  rw [List.filter_append,remove,List.append_nil]
  rfl

private theorem stage_has_no_guard {i : Nat} (positive : 0 < i) (n : Nat) (p : Pins) :
    CenterContraction.hasGuard (stage i n,p) = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨r,_,built⟩ := List.any_eq_true.mp h
  let g := CenterContraction.guess r
  have linked (c : Clause Nat) (used : c ∈ CenterContraction.certificate p g) : c ∈ stage i n :=
    List.contains_iff_mem.mp (List.all_eq_true.mp built c used)
  have first := linked [(g.1,true),(g.2,true)] List.mem_cons_self
  have names : g.1 = 0 ∧ g.2 = i := by
    rcases List.mem_append.mp first with h | h
    · simpa [Guards.screen] using h
    · have bad := (links_shape i n h).1
      change 2 = 3 at bad
      omega
  have incoming : CenterContraction.link p g.2 ∈ CenterContraction.certificate p g :=
    List.mem_append_right _ (by simp)
  have row : CenterContraction.link p i ∈ stage i n := by simpa only [names.2] using linked _ incoming
  rcases List.mem_append.mp row with source | tail
  · simp [CenterContraction.link,Guards.screen] at source
  · have firstName := (links_shape i n tail).2
    change some i = some 0 at firstName
    exact (Nat.ne_of_gt positive) (Option.some.inj firstName)

private theorem stage_certified {i : Nat} (positive : 0 < i) (n : Nat) (p : Pins) :
    certified (BinaryGuard.prepare (stage i n)) p = true ↔ p = (0,i) := by
  simp only [certified,BinaryGuard.prepare,stage_has_no_guard positive n,Bool.or_false,Bool.and_eq_true,
    decide_eq_true_eq]
  rw [BinaryGuard.excludes_equal_iff,stage_binary_part]
  constructor
  · rintro ⟨order,forces⟩
    have rightModel : (Guards.screen (0,i) true).eval (fun v => v == i) = true :=
      (Guards.screen_exact (0,i) true _).mpr (by simp [Ne.symm (Nat.ne_of_gt positive)])
    have leftModel : (Guards.screen (0,i) true).eval (fun v => v == 0) = true :=
      (Guards.screen_exact (0,i) true _).mpr (by simp [Nat.ne_of_gt positive])
    have usesI : p.1 = i ∨ p.2 = i := by
      by_contra miss
      push Not at miss
      exact forces _ rightModel (by simp [miss.1,miss.2])
    have uses0 : p.1 = 0 ∨ p.2 = 0 := by
      by_contra miss
      push Not at miss
      exact forces _ leftModel (by simp [miss.1,miss.2])
    rcases uses0 with x | x <;> rcases usesI with y | y
    · omega
    · exact Prod.ext x y
    · omega
    · omega
  · rintro rfl
    refine ⟨positive,fun a model equal => ?_⟩
    have xor := (Guards.screen_exact (0,i) true a).mp model
    simp [equal] at xor

theorem pick_stage {i : Nat} (positive : 0 < i) (n : Nat) : pick (stage i n) = some (0,i) := by
  cases h : pick (stage i n) with
  | none =>
    have present : [(0,true),(i,true)] ∈ stage i n := List.mem_append_left _ List.mem_cons_self
    have names : (0,i) ∈ candidates (stage i n) := mem_candidates.mpr
      ⟨CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨_,present,true,List.mem_cons_self⟩),
        CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨_,present,true,List.mem_cons_of_mem _ List.mem_cons_self⟩)⟩
    exfalso
    exact Bool.false_ne_true (((pick_none_iff _).mp h _ names).symm.trans ((stage_certified positive n _).mpr rfl))
  | some p =>
    have seen : (candidates (stage i n)).find? (certified (BinaryGuard.prepare (stage i n))) = some p := h
    exact congrArg some ((stage_certified positive n p).mp (List.find?_some seen))

theorem stage_after_prefix {i : Nat} (positive : 0 < i) (k n : Nat) :
    (step^[k]) (stage i (k+n)) = stage (i+k) n := by
  induction k generalizing i with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_add,Function.iterate_succ_apply,step,pick_stage positive,Option.elim_some,merge_stage_succ positive]
    exact (ih (i := i+1) (by omega)).trans (by congr 1; omega)

theorem stage_still_active {i k n : Nat} (positive : 0 < i) (k_le : k ≤ n) :
    pick ((step^[k]) (stage i n)) = some (0,i+k) := by
  have size : k+(n-k) = n := by omega
  have current := stage_after_prefix positive k (n-k)
  rw [size] at current
  rw [current,pick_stage (by omega)]

theorem stage_finishes {i : Nat} (positive : 0 < i) (n : Nat) :
    (step^[n+1]) (stage i n) = [] := by
  have penultimate : (step^[n]) (stage i n) = stage (i+n) 0 := by
    simpa only [Nat.add_zero] using stage_after_prefix positive n 0
  rw [Function.iterate_succ_apply',penultimate,step,pick_stage (by omega : 0 < i+n),Option.elim_some,merge_stage_zero]

theorem old_declines_stage : BinaryGuard.solve (stage 1 2) = none := by
  have h : BinaryGuard.binarySelect (stage 1 2) = none := rfl
  have old : CenterSelector.select (stage 1 2) = none := rfl
  simp [BinaryGuard.solve,BinaryGuard.select,h,old]

theorem stage_replay : step (stage 1 2) = stage 2 1 ∧
    step (stage 2 1) = stage 3 0 ∧ step (stage 3 0) = [] := by
  have h₁ := pick_stage (i := 1) (by decide) 2
  have h₂ := pick_stage (i := 2) (by decide) 1
  have h₃ := pick_stage (i := 3) (by decide) 0
  exact ⟨(by simp only [step,h₁,Option.elim_some]; exact merge_stage_succ (by decide) 1),
    (by simp only [step,h₂,Option.elim_some]; exact merge_stage_succ (by decide) 0),
    (by simp only [step,h₃,Option.elim_some]; exact merge_stage_zero 3)⟩

theorem stage_run_empty : run (stage 1 2) = [] := by
  have n : (stage 1 2).distinctVars.length = 4 := rfl
  have stop : step ([] : CNF Nat) = [] := rfl
  rw [run_projection,n]
  change step (step (step (step (stage 1 2)))) = []
  rw [stage_replay.1,stage_replay.2.1,stage_replay.2.2,stop]

theorem stage_accepted : solve (stage 1 2) = some true := by
  have result := sweep_solves_binary ([] : CNF Nat) (by simp)
  have yes := (Articulation.Contraction.Sweep.solve_exact result).mpr ⟨fun _ => false,rfl⟩
  simp only [solve,stage_run_empty,result,yes,Option.orElse_some]

private theorem ternary_binary_part_empty {f : CNF Nat} (width : ∀ r ∈ f,r.length = 3) : binaryPart f = [] := by
  apply List.filter_eq_nil_iff.mpr
  intro r hr
  simp [width r hr]

theorem ternary_has_no_guard {f : CNF Nat} (width : ∀ r ∈ f,r.length = 3) (p : Pins) :
    CenterContraction.hasGuard (f,p) = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨r,_,witness⟩ := List.any_eq_true.mp h
  let g := CenterContraction.guess r
  have first : [(g.1,true),(g.2,true)] ∈ CenterContraction.certificate p g := List.mem_cons_self
  have used : [(g.1,true),(g.2,true)] ∈ f :=
    List.contains_iff_mem.mp (List.all_eq_true.mp witness _ first)
  have impossible := width _ used
  change 2 = 3 at impossible
  omega

theorem ternary_pick_none {f : CNF Nat} (width : ∀ r ∈ f,r.length = 3) : pick f = none := by
  apply (pick_none_iff f).mpr
  intro p _
  have noBinary : BinaryGuard.excludesEqual (GuardImplicationTable.build (binaryPart f)) p = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    have free : (binaryPart f).eval (fun _ => false) = true := by rw [ternary_binary_part_empty width]; rfl
    exact (BinaryGuard.excludes_equal_iff f p).mp h (fun _ => false) free rfl
  simp [certified,BinaryGuard.prepare,noBinary,ternary_has_no_guard width]

theorem ternary_run_fixed {f : CNF Nat} (width : ∀ r ∈ f,r.length = 3) : run f = f := by
  rw [run_projection,Function.iterate_fixed (step_fixed (ternary_pick_none width))]

theorem P_eq_NP_if_ternary_fixed_backend_total
    (total : ∀ f : CNF Nat, f.IsExactThreeDistinct → (Articulation.Contraction.Sweep.solve (run f)).isSome = true)
    {α : Type} (enc : α ↪ List Bool) : P enc = NP enc := by
  apply EUThreeSAT_npComplete.P_eq_NP_of_mem_P ?_ enc
  let answer (f : CNF Nat) := if EUThreeSAT.syntaxCheck f then (Articulation.Contraction.Sweep.solve (run f)).getD false else false
  have computation := optionGetDWithInput (Articulation.Contraction.Sweep.solve_poly.comp run_poly) (const false)
  refine ⟨answer,EUThreeSAT.computableInPolyTime_syntaxCheck.ite computation (const false),fun f => ?_⟩
  symm
  change answer f = true ↔ f.IsExactThreeDistinct ∧ f.Satisfiable
  by_cases shape : EUThreeSAT.syntaxCheck f = true
  · have well := (EUThreeSAT.syntaxCheck_iff f).mp shape
    cases res : Articulation.Contraction.Sweep.solve (run f) with
    | none => have h := total f well; simp [res] at h
    | some b =>
      have exactAnswer := (Articulation.Contraction.Sweep.solve_exact res).trans (run_sat f)
      simpa [answer,shape,well,res] using exactAnswer
  · have bad : ¬ f.IsExactThreeDistinct := fun well => shape ((EUThreeSAT.syntaxCheck_iff f).mpr well)
    simp [answer,shape,bad]

end CanonicalResidual.BinaryTorsoPath.TwoCut.CenterSelector.Saturation
