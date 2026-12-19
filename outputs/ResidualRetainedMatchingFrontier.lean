import ResidualRetainedPolarityHornNative
import CslibFrontier.Computability.Complexity.Problems.EUThreeSAT

namespace CanonicalResidual.PinSummary.ExteriorScope.SharedBinaryProbeClosure.Witness.Repair.Batch.Horn.Matching

open Cslib.Logic.PL Cslib.Complexity

set_option maxRecDepth 5500
set_option maxHeartbeats 1200000
attribute [local irreducible] HornSAT.solve HornSAT.assignment

def tag (v : Nat) (b : Bool) : Nat := 2 * v + if b then 1 else 0

def choice (l : Literal Nat) : Literal Nat := (tag l.1 l.2,true)

def choices (f : CNF Nat) : CNF Nat := f.map (fun r => r.map choice)

def conflict (v : Nat) : Clause Nat := [(tag v false,false),(tag v true,false)]

def conflicts (names : List Nat) : CNF Nat := names.map conflict

def board (f : CNF Nat) : CNF Nat := choices f ++ conflicts f.distinctVars

def Shape (f : CNF Nat) : Prop :=
  ∃ rows : CNF Nat, ∃ names : List Nat, rows ≠ [] ∧ names.Nodup ∧
    (∀ r ∈ rows, r.length = 3 ∧ (r.map (fun l => l.1 / 2)).Nodup ∧
      ∀ l ∈ r, l.2 = true ∧ l.1 / 2 ∈ names) ∧ f = rows ++ conflicts names

theorem tag_div (v : Nat) (b : Bool) : tag v b / 2 = v := by
  cases b <;> simp [tag]
  omega

theorem tag_mod (v : Nat) (b : Bool) : tag v b % 2 = (if b then 1 else 0) := by
  cases b <;> simp [tag]

theorem tag_injective {u v : Nat} {a b : Bool} (same : tag u a = tag v b) : u = v ∧ a = b := by
  constructor
  · have vars : tag u a / 2 = tag v b / 2 := congrArg (· / 2) same
    rw [tag_div,tag_div] at vars
    exact vars
  · have parity := congrArg (· % 2) same
    rw [tag_mod,tag_mod] at parity
    cases a <;> cases b <;> simp_all

theorem no_shared_endpoints {u v : Nat} (different : u ≠ v) {l : Literal Nat}
    (left : l ∈ conflict u) (right : l ∈ conflict v) : False := by
  have pairName (w : Nat) (h : l ∈ conflict w) : l.1 / 2 = w := by
    simp only [conflict,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with eq | eq <;> rw [eq] <;> exact tag_div _ _
  exact different ((pairName u left).symm.trans (pairName v right))

private theorem conflict_iff (v : Nat) (a : Nat → Bool) :
    (conflict v).eval a = true ↔ a (tag v false) = false ∨ a (tag v true) = false := by
  simp [conflict,Clause.eval_cons]

theorem conflicts_iff (names : List Nat) (a : Nat → Bool) :
    (conflicts names).eval a = true ↔
      ∀ v ∈ names, a (tag v false) = false ∨ a (tag v true) = false := by
  simp only [conflicts,CNF.eval_eq_true_iff,List.forall_mem_map,conflict_iff]

def lift (a : Nat → Bool) (t : Nat) : Bool := a (t / 2) == (t % 2 == 1)

def project (a : Nat → Bool) (v : Nat) : Bool := a (tag v true)

theorem lift_tag (a : Nat → Bool) (v : Nat) (b : Bool) :
    lift a (tag v b) = (a v == b) := by
  cases b <;> simp [lift,tag_div,tag_mod]

theorem lift_model {f : CNF Nat} {a : Nat → Bool} (model : f.eval a = true) :
    (board f).eval (lift a) = true := by
  rw [board,CNF.eval_append,Bool.and_eq_true_iff]
  constructor
  · apply (CNF.eval_eq_true_iff ..).mpr
    intro r hr
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hr
    obtain ⟨l,hl,good⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp model s hs)
    refine (Clause.eval_eq_true_iff ..).mpr ⟨choice l,List.mem_map_of_mem hl,?_⟩
    change lift a (tag l.1 l.2) = true
    simp [lift_tag,good]
  · apply (conflicts_iff ..).mpr
    intro v _
    cases h : a v <;> simp [lift_tag,h]

theorem project_model {f : CNF Nat} {a : Nat → Bool} (model : (board f).eval a = true) :
    f.eval (project a) = true := by
  rw [board,CNF.eval_append,Bool.and_eq_true_iff] at model
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r hr
  have chosen := (CNF.eval_eq_true_iff ..).mp model.1 (r.map choice) (List.mem_map_of_mem hr)
  obtain ⟨_,pos,value⟩ := (Clause.eval_eq_true_iff ..).mp chosen
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp pos
  refine (Clause.eval_eq_true_iff ..).mpr ⟨l,hl,?_⟩
  change a (tag l.1 l.2) = true at value
  change a (tag l.1 true) = l.2
  cases h : l.2 with
  | true => simpa only [h] using value
  | false =>
    have occurs : l.1 ∈ f.distinctVars :=
      CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨r,hr,l.2,by simpa using hl⟩)
    rcases (conflicts_iff ..).mp model.2 l.1 occurs with no | yes
    · have selected : a (tag l.1 false) = true := by simpa only [h] using value
      exact (Bool.false_ne_true (no.symm.trans selected)).elim
    · exact yes

theorem board_sat (f : CNF Nat) : (board f).Satisfiable ↔ f.Satisfiable := by
  constructor
  · rintro ⟨a,model⟩
    exact ⟨project a,project_model model⟩
  · rintro ⟨a,model⟩
    exact ⟨lift a,lift_model model⟩

theorem shape_board {f : CNF Nat} (valid : f.IsExactThreeDistinct) (nonempty : f ≠ []) : Shape (board f) := by
  refine ⟨choices f,f.distinctVars,?_,CNF.nodup_distinctVars _,?_,rfl⟩
  · intro empty
    apply nonempty
    exact List.map_eq_nil_iff.mp empty
  · intro r hr
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hr
    have good := valid s hs
    have same : (List.map choice s).map (fun l => l.1 / 2) = s.map Prod.fst := by
      simp only [List.map_map]
      congr 1
      funext l
      exact tag_div l.1 l.2
    refine ⟨by simpa using good.length_eq,same.symm ▸ good.nodup_map_fst,?_⟩
    intro l hl
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hl
    have present : p.1 ∈ f.distinctVars :=
      CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨s,hs,p.2,by simpa using hp⟩)
    exact ⟨rfl,by simpa only [choice,tag_div] using present⟩

private theorem strip_empty_of_nodup {r : Clause Nat} (unique : r.Nodup) : strip [] r = r := by
  have keep : r.filter (keepLit []) = r := List.filter_eq_self.mpr (fun l _ => by simp [keepLit])
  rw [strip,keep,List.dedup_eq_self.mpr unique]

private theorem selection_nodup {r : Clause Nat} (pairs : (r.map (fun l => l.1 / 2)).Nodup) : r.Nodup :=
  List.Nodup.of_map _ pairs

private theorem conflict_nodup (v : Nat) : (conflict v).Nodup := by
  simp [conflict,tag]

private theorem conflict_horn (v : Nat) : (conflict v).IsHorn := by
  simp [Clause.IsHorn,conflict]

theorem core_eq_conflicts {rows : CNF Nat} {names : List Nat}
    (shape : ∀ r ∈ rows, r.length = 3 ∧ (r.map (fun l => l.1 / 2)).Nodup ∧
      ∀ l ∈ r, l.2 = true ∧ l.1 / 2 ∈ names) :
    core (rows ++ conflicts names) [] = conflicts names := by
  have selectors : ∀ r ∈ rows, isHornRow (strip [] r) = false := by
    intro r hr
    obtain ⟨len,nodup,positive⟩ := shape r hr
    rw [strip_empty_of_nodup (selection_nodup nodup)]
    have self : r.filter Prod.snd = r :=
      List.filter_eq_self.mpr (fun l used => (positive l used).1)
    simp [isHornRow,self,len]
  have rejected : ((rows.map (strip [])).filter isHornRow) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro r hr
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hr
    simp only [selectors s hs,Bool.false_eq_true,not_false_eq_true]
  have preserve : (conflicts names).map (strip []) = conflicts names := by
    unfold conflicts
    rw [List.map_map]
    exact List.map_congr_left (fun v _ => strip_empty_of_nodup (conflict_nodup v))
  have retained : (conflicts names).filter isHornRow = conflicts names := by
    apply List.filter_eq_self.mpr
    intro r hr
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hr
    exact (isHornRow_exact _).mpr (conflict_horn v)
  simp only [core,units,List.map_nil,List.nil_append,List.map_append,List.filter_append,rejected,preserve,retained]

theorem simultaneous_core_exact {rows : CNF Nat} {names : List Nat}
    (shape : ∀ r ∈ rows, r.length = 3 ∧ (r.map (fun l => l.1 / 2)).Nodup ∧
      ∀ l ∈ r, l.2 = true ∧ l.1 / 2 ∈ names) (pins : Word) :
    (∃ a : Nat → Bool, (core (rows ++ conflicts names) []).eval a = true ∧ ∀ t ∈ pins, a t = true) ↔
      ∀ v ∈ names, ¬ (tag v false ∈ pins ∧ tag v true ∈ pins) := by
  rw [core_eq_conflicts shape]
  constructor
  · rintro ⟨a,model,above⟩ v used ⟨low,high⟩
    rcases (conflicts_iff ..).mp model v used with no | no
    · exact Bool.false_ne_true (no.symm.trans (above _ low))
    · exact Bool.false_ne_true (no.symm.trans (above _ high))
  · intro safe
    refine ⟨pins.contains,(conflicts_iff ..).mpr ?_,fun t ht => List.contains_iff_mem.mpr ht⟩
    intro v used
    by_cases lo : tag v false ∈ pins
    · exact .inr (Bool.eq_false_of_not_eq_true (fun yes => safe v used ⟨lo,List.contains_iff_mem.mp yes⟩))
    · exact .inl (Bool.eq_false_of_not_eq_true (fun yes => lo (List.contains_iff_mem.mp yes)))

private theorem all_false_conflicts (names : List Nat) : (conflicts names).eval (fun _ => false) = true :=
  (conflicts_iff ..).mpr (fun _ _ => .inl rfl)

theorem no_denial_of_shape {f : CNF Nat} (shape : Shape f) : step f [] = [] := by
  obtain ⟨rows,names,_,_,rules,rfl⟩ := shape
  apply List.filter_eq_nil_iff.mpr
  intro v _
  have coreSat : ∃ a : Nat → Bool, (core (rows ++ conflicts names) []).eval a = true ∧ a v = true := by
    obtain ⟨a,model,all⟩ := (simultaneous_core_exact rules [v]).mpr (fun u _ blocked => by
      obtain ⟨left,right⟩ := blocked
      have eq := (List.mem_singleton.mp left).trans (List.mem_singleton.mp right).symm
      have same := (tag_injective eq).2
      contradiction)
    exact ⟨a,model,all v List.mem_cons_self⟩
  obtain ⟨a,model,yes⟩ := coreSat
  simp only [List.contains_nil,Bool.false_or]
  intro deny
  have no := (impossible_exact (core_horn _ _) v).mp deny a model
  exact Bool.false_ne_true (no.symm.trans yes)

theorem denied_empty_of_shape {f : CNF Nat} (shape : Shape f) : deniedFix f = [] :=
  Function.iterate_fixed (no_denial_of_shape shape) _

theorem fixed_point_undecided {f : CNF Nat} (shape : Shape f) : run f = none := by
  have fixed := denied_empty_of_shape shape
  obtain ⟨rows,names,nonempty,_,rules,eq⟩ := shape
  have h : frame f = conflicts names := by
    rw [frame,fixed,eq,core_eq_conflicts rules]
  have live : HornSAT.solve (frame f) = true := (HornSAT.solve_eq_true_iff _).mpr
    ⟨core_horn _ _,fun _ => false,by rw [h]; exact all_false_conflicts names⟩
  have least : HornSAT.assignment (frame f) = (fun _ => false) := by
    funext v
    have model : (frame f).eval (fun _ => false) = true := by rw [h]; exact all_false_conflicts names
    have below := HornSAT.assignment_le_of_eval (show (frame f).IsHorn from core_horn _ _) model v
    cases hv : HornSAT.assignment (frame f) v with
    | false => rfl
    | true => exact ((by decide : ¬ (true ≤ false)) (hv ▸ below)).elim
  have missed : f.eval (fun _ => false) = false := by
    apply Bool.eq_false_of_not_eq_true
    intro model
    obtain ⟨r,hr⟩ := List.exists_mem_of_ne_nil rows nonempty
    have all := (CNF.eval_eq_true_iff ..).mp model r (eq.symm ▸ List.mem_append_left _ hr)
    obtain ⟨l,hl,yes⟩ := (Clause.eval_eq_true_iff ..).mp all
    exact Bool.false_ne_true (yes.trans ((rules r hr).2.2 l hl).1)
  simp [run,live,least,missed]

end CanonicalResidual.PinSummary.ExteriorScope.SharedBinaryProbeClosure.Witness.Repair.Batch.Horn.Matching
