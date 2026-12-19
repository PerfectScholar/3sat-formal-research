import ResidualWideRelativePaletteCore

namespace CanonicalResidual.WideRelativeCompletion.PairCompatibility.Palette

open Cslib.Logic.PL
open CompatibilityClosure (Domains Feasible)
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch.ProjectedPins
open PinSummary.ExteriorScope.GuardImplicationTable (build encOracle)
open Shared renaming check -> checkPins

def rowChoices (r : Clause Nat) : List (Clause Nat) := r.map fun l => [l]

def normalize (f : CNF Nat) : CNF Nat :=
  if f.any List.isEmpty then [[(0,false)],[(0,true)]] else [(0,false),(0,true)] :: f

def base (f : CNF Nat) : Board :=
  prepare (build []) ((normalize f).map rowChoices)

def image (f : CNF Nat) : Board := pad (base f)

private theorem normalize_nonempty (f : CNF Nat) : normalize f ≠ [] := by
  unfold normalize
  split <;> simp

theorem normalize_rows {f : CNF Nat} {r : Clause Nat} (seen : r ∈ normalize f) : r ≠ [] := by
  unfold normalize at seen
  split at seen
  · rcases List.mem_pair.mp seen with rfl | rfl <;> simp
  · rename_i noEmpty
    rcases List.mem_cons.mp seen with rfl | tail
    · simp
    · intro nil
      subst r
      exact noEmpty (List.any_eq_true.mpr ⟨[],tail,rfl⟩)

theorem normalize_sat (f : CNF Nat) : (normalize f).Satisfiable ↔ f.Satisfiable := by
  unfold normalize
  split
  · rename_i hasNil
    obtain ⟨r,hr,h⟩ := List.any_eq_true.mp hasNil
    have nil := List.isEmpty_iff.mp h
    subst r
    have no : ¬ f.Satisfiable := by
      rintro ⟨a,good⟩
      have impossible := (CNF.eval_eq_true_iff ..).mp good [] hr
      simp at impossible
    have bad : ¬ CNF.Satisfiable ([[(0,false)],[(0,true)]] : CNF Nat) := by
      rintro ⟨a,good⟩
      cases eq : a 0 <;> simp [CNF.eval_cons,Clause.eval_cons,Literal.eval,eq] at good
    simp [bad,no]
  · constructor
    · rintro ⟨a,h⟩
      exact ⟨a,(Bool.and_eq_true_iff.mp h).2⟩
    · rintro ⟨a,h⟩
      exact ⟨a,Bool.and_eq_true_iff.mpr ⟨by cases eq : a 0 <;> simp [Clause.eval_cons,Literal.eval,eq],h⟩⟩

private theorem no_clauses_is_binary : Binary ([] : CNF Nat) := by simp [Binary]

private theorem empty_oracle_exact (pins : Clause Nat) :
    checkPins (build []) pins = true ↔ ∃ a : Nat → Bool,∀ l ∈ pins,a l.1 = l.2 := by
  rw [Shared.pairwise_extend no_clauses_is_binary,viable_exact no_clauses_is_binary]
  simp

private theorem empty_oracle_live : checkPins (build []) [] = true :=
  (empty_oracle_exact []).mpr ⟨fun _ => false,by simp⟩

private theorem domains_exact (f : CNF Nat) :
    Feasible (build []) (f.map rowChoices) ↔ f.Satisfiable := by
  constructor
  · rintro ⟨pins,hp,rows⟩
    obtain ⟨a,extends_⟩ := (empty_oracle_exact pins).mp hp
    refine ⟨a,(CNF.eval_eq_true_iff ..).mpr (fun r hr => ?_)⟩
    obtain ⟨p,hp,sub⟩ := rows _ (List.mem_map_of_mem hr)
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hp
    exact (Clause.eval_eq_true_iff ..).mpr ⟨l,hl,extends_ l (sub List.mem_cons_self)⟩
  · rintro ⟨a,good⟩
    let pins := f.flatten.filter fun l => l.eval a
    refine ⟨pins,(empty_oracle_exact _).mpr ⟨a,fun l hl => (Literal.eval_eq_true_iff ..).mp
      (List.mem_filter.mp hl).2⟩,?_⟩
    intro d hd
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hd
    obtain ⟨l,hl,value⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp good r hr)
    refine ⟨[l],List.mem_map_of_mem hl,?_⟩
    intro k hk
    obtain rfl := List.mem_singleton.mp hk
    exact List.mem_filter.mpr ⟨List.mem_flatten.mpr ⟨r,hr,hl⟩,(Literal.eval_eq_true_iff ..).mpr value⟩

theorem base_exact (f : CNF Nat) : Model (base f) ↔ f.Satisfiable :=
  (prepare_exact empty_oracle_live _).trans ((domains_exact _).trans (normalize_sat f))

theorem base_live (f : CNF Nat) : HasLive (base f) := by
  intro v hv
  obtain ⟨⟨d,i⟩,used,eq⟩ := List.mem_map.mp hv
  obtain ⟨r,hr,hd⟩ := List.mem_map.mp (List.fst_mem_of_mem_zipIdx used)
  obtain ⟨l,hl⟩ := List.exists_mem_of_ne_nil _ (normalize_rows hr)
  have row : [l] ∈ v.2 := by
    rw [← eq]
    change [l] ∈ d
    change rowChoices r = d at hd
    rw [← hd]
    exact List.mem_map_of_mem (f := fun t => [t]) hl
  have endpoint : (v.1,[l]) ∈ endpoints (base f).1 :=
    List.mem_flatMap.mpr ⟨v,hv,List.mem_map_of_mem row⟩
  have one : checkPins (build []) ([l] ++ [l]) = true :=
    (empty_oracle_exact _).mpr ⟨fun _ => l.2,by simp⟩
  have edge : ((v.1,[l]),(v.1,[l])) ∈ (base f).2 :=
    prepare_pair.mpr ⟨endpoint,endpoint,one⟩
  have good : [l] ∈ liveRows (base f) v :=
    live_exact.mpr ⟨row,(allowed_exact ..).mpr ⟨edge,edge⟩⟩
  exact fun nil => List.not_mem_nil (nil ▸ good)

theorem base_nonempty (f : CNF Nat) : (base f).1 ≠ [] := by
  intro nil
  have count := congrArg List.length nil
  have empty : (normalize f).length = 0 := by simpa [base,prepare,vertices] using count
  exact normalize_nonempty f (List.length_eq_zero_iff.mp empty)

theorem image_exact (f : CNF Nat) : Model (image f) ↔ f.Satisfiable :=
  (pad_exact _).trans (base_exact f)

def Stalled (s : Board) : Prop :=
  Unique s ∧ step s = none ∧ Helly.step s = none ∧ inspect s = none

theorem image_stalled (f : CNF Nat) : Stalled (image f) := by
  have stuck := pad_steps_stop (base_live f) (base_nonempty f)
  exact ⟨pad_unique (prepare_unique (build []) ((normalize f).map rowChoices)),
    stuck.1,stuck.2,pad_inspect_unknown (base_live f)⟩

private theorem close_stopped {next : Board → Option Board} {s : Board} (stop : next s = none) :
    closeWith next s = s := by
  have mark : tickWith next (false,s) = (true,s) := by simp [tickWith,stop]
  have frozen : tickWith next (true,s) = (true,s) := by simp [tickWith]
  simp only [closeWith,Function.iterate_succ_apply,mark,Function.iterate_fixed frozen]

theorem stalled_from_board {s : Board} (stuck : Stalled s) : Helly.fromBoard s = none := by
  have first : close s = s := close_stopped stuck.2.1
  have second : Helly.close s = s := close_stopped stuck.2.2.1
  simp only [Helly.fromBoard,first,second,stuck.2.2.2,Option.orElse_none]

end CanonicalResidual.WideRelativeCompletion.PairCompatibility.Palette
