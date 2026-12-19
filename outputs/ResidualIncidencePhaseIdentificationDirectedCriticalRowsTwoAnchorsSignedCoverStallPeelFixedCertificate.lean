import ResidualIncidencePhaseIdentificationDirectedCriticalRowsTwoAnchorsSignedCoverStallPeelRecovery

namespace CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Indexed.Incidence.PhaseIdentification.Directed.CriticalRows.TwoAnchors.SignedCover.Stall.Peel.Fixed

open Cslib.Logic.PL Cslib.Complexity
open TwoTerminal (Names mem_local mem_outside outsideRows)
open BinaryTorsoPath.Articulation (regions region_excludes region_closed)

set_option maxRecDepth 19500
set_option maxHeartbeats 2600000

private theorem truth_flip (a : Nat → Bool) (l : Literal Nat) :
    Literal.eval (fun v => !a v) l = Literal.eval a l.negate := by
  obtain ⟨v,b⟩ := l
  cases h : a v <;> cases b <;> simp [Literal.eval,Std.Sat.Literal.negate,h]

private theorem twice_negate (l : Literal Nat) : l.negate.negate = l := by
  obtain ⟨v,b⟩ := l
  cases b <;> rfl

theorem row_flip (r : Clause') (a : Nat → Bool) :
    (rowCode r).eval (fun v => !a v) = (rowCode r).eval a := by
  cases r with
  | nil => rfl
  | cons l rest =>
    cases h : partner l rest with
    | none => simp [rowCode,h,CNF.eval_cons]
    | some k =>
      simp only [rowCode,h,Option.elim_some,pairRows,CNF.eval_cons,CNF.eval_nil,Clause.eval_cons,
        Clause.eval_nil,truth_flip,twice_negate,Bool.or_false,Bool.and_true]
      exact Bool.and_comm _ _

theorem row_code_names {r : Clause'} {v : Nat} (seen : v ∈ (rowCode r).vars) :
    v ∈ r.map Prod.fst := by
  cases r with
  | nil => simp [rowCode,CNF.vars] at seen
  | cons l rest =>
    cases h : partner l rest with
    | none => simp [rowCode,h,CNF.vars] at seen
    | some k =>
      have either : v = l.1 ∨ v = k.1 := by
        simp [rowCode,h,pairRows,CNF.vars,Std.Sat.Literal.negate] at seen
        tauto
      rcases either with same | same
      · exact List.mem_map.mpr ⟨l,by simp,same.symm⟩
      · exact List.mem_map.mpr ⟨k,List.mem_cons_of_mem _ (partner_member h),same.symm⟩

theorem code_rows {f : Rows} {a : Nat → Bool} :
    (code f).eval a = true ↔ ∀ r ∈ f,(rowCode r).eval a = true := by
  simp only [code,CNF.eval_eq_true_iff,List.mem_flatMap]
  exact ⟨fun h r hr q hq => h q ⟨r,hr,hq⟩,fun h q ⟨r,hr,hq⟩ => h r hr q hq⟩

theorem code_flip {f : Rows} {a : Nat → Bool} (yes : (code f).eval a = true) :
    (code f).eval (fun v => !a v) = true := by
  apply code_rows.mpr
  intro r hr
  rw [row_flip]
  exact code_rows.mp yes r hr

def CodeFree (f : Rows) (inside : Names) : Prop :=
  ∀ a : Nat → Bool,∃ b : Nat → Bool,(∀ v ∉ inside,b v = a v) ∧
    (code (TwoTerminal.localRows f inside)).eval b = true

theorem code_free_mono {f g : Rows} {s : Names} (sub : g ⊆ f) (good : CodeFree f s) :
    CodeFree g s := by
  intro a
  obtain ⟨b,agree,ok⟩ := good a
  refine ⟨b,agree,code_rows.mpr ?_⟩
  intro r used
  obtain ⟨fromG,l,inRow,inS⟩ := mem_local.mp used
  exact code_rows.mp ok r (mem_local.mpr ⟨sub fromG,l,inRow,inS⟩)

theorem qualified_code_free {q : Rows × Nat} {s : Names} (chosen : s ∈ qualified q) :
    CodeFree q.1 s := by
  classical
  obtain ⟨region,yes⟩ := List.mem_filter.mp chosen
  intro a
  obtain ⟨u,low⟩ := (check_exact _).mp yes
  let phase (v : Nat) := if u q.2 = a q.2 then u v else !u v
  have works : (code (TwoTerminal.localRows q.1 s)).eval phase = true := by
    by_cases h : u q.2 = a q.2
    · simpa [phase,h] using low
    · simpa [phase,h] using code_flip low
  have port : phase q.2 = a q.2 := by
    unfold phase
    cases h : u q.2 <;> cases j : a q.2 <;> simp_all
  let b (v : Nat) := if v ∈ s then phase v else a v
  refine ⟨b,fun v off => by simp [b,off],code_rows.mpr ?_⟩
  intro r hr
  rw [CNF.eval_congr (τ := phase) ?_]
  · exact code_rows.mp works r hr
  · intro v used
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp (row_code_names used)
    by_cases atPort : l.1 = q.2
    · rw [atPort,show b q.2 = a q.2 by simp [b,region_excludes region],port]
    · have inside := region_closed region hr hl atPort
      simp [b,inside]

theorem area_code_free {f : Rows} {s : Names} (used : s ∈ areas f) : CodeFree f s := by
  obtain ⟨root,_,hs⟩ := List.mem_flatMap.mp used
  exact qualified_code_free hs

theorem erase_code_check {f : Rows} {s : Names} (good : CodeFree f s) :
    check (outsideRows f s) = true ↔ check f = true := by
  constructor
  · intro yes
    obtain ⟨a,live⟩ := (check_exact _).mp yes
    obtain ⟨b,agree,inside⟩ := good a
    refine (check_exact f).mpr ⟨b,code_rows.mpr ?_⟩
    intro r hr
    cases touching : TwoTerminal.touches s r with
    | true =>
      exact code_rows.mp inside r (List.mem_filter.mpr ⟨hr,touching⟩)
    | false =>
      have there : r ∈ outsideRows f s := List.mem_filter.mpr ⟨hr,by simp [touching]⟩
      have same : (rowCode r).eval b = (rowCode r).eval a := by
        apply CNF.eval_congr
        intro v used
        obtain ⟨l,hl,key⟩ := List.mem_map.mp (row_code_names used)
        exact agree v (fun inS => (mem_outside.mp there).2 l hl (key.symm ▸ inS))
      exact same.trans (code_rows.mp live r there)
  · exact check_mono (fun _ hr => (mem_outside.mp hr).1)

theorem outside_nil (f : Rows) : outsideRows f [] = f := by
  apply List.filter_eq_self.mpr
  intro r _
  have off : TwoTerminal.touches [] r = false := Bool.eq_false_of_not_eq_true (fun yes => by
    obtain ⟨_,_,bad⟩ := (TwoTerminal.touches_iff [] r).mp yes
    exact (List.not_mem_nil bad).elim)
  simp [off]

theorem erase_code_batch {f : Rows} {picked : List Names} (each : ∀ s ∈ picked,CodeFree f s) :
    check (outsideRows f picked.flatten) = true ↔ check f = true := by
  induction picked generalizing f with
  | nil => rw [List.flatten_nil,outside_nil]
  | cons s rest ih =>
    have stay : ∀ t ∈ rest,CodeFree (outsideRows f s) t :=
      fun t ht => code_free_mono (fun _ hr => (mem_outside.mp hr).1) (each t (List.mem_cons_of_mem _ ht))
    rw [List.flatten_cons,← CanonicalResidual.SemanticSupport.NeutralFlood.outside_append]
    exact (ih stay).trans (erase_code_check (each _ List.mem_cons_self))

#print axioms row_flip
#print axioms row_code_names
#print axioms qualified_code_free
#print axioms erase_code_batch

end CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Indexed.Incidence.PhaseIdentification.Directed.CriticalRows.TwoAnchors.SignedCover.Stall.Peel.Fixed
