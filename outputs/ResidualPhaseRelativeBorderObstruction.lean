import ResidualPhaseRelativeBorderPoolNative
import ResidualPhaseHullSplitExamples

/-! An undecided Horn query can be certified by a protected complementary clause pair. -/
namespace CanonicalResidual.ProjectionWidth.RelativeBorder.Obstruction

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin.Cofactor.HornBlock.Orientation (decideHorn decideHorn_spec)
open HullSplit (row)

def Tautological (r : Clause Nat) : Prop := ∃ v, (v,true) ∈ r ∧ (v,false) ∈ r

theorem taut_eval {r : Clause Nat} (h : Tautological r) (a : Nat → Bool) : r.eval a = true := by
  obtain ⟨v,pos,neg⟩ := h
  cases value : a v
  · exact (Clause.eval_eq_true_iff ..).mpr ⟨(v,false),neg,value⟩
  · exact (Clause.eval_eq_true_iff ..).mpr ⟨(v,true),pos,value⟩

theorem row_group {i : Nat} {b : Bool} {l : Literal Nat} (used : l ∈ row i b) : l.1 / 3 = i := by
  simp only [row,List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with rfl | rfl | rfl <;> omega

structure Protected (i : Nat) (f : CNF Nat) : Prop where
  pos : row i true ∈ f
  neg : row i false ∈ f
  touch : ∀ r ∈ f, (∃ l ∈ r, l.1 / 3 = i) → r = row i true ∨ r = row i false ∨ Tautological r

theorem kept_row {f : CNF Nat} {r : Clause Nat} {v : Nat} (present : r ∈ f)
    (away : ∀ l ∈ r, l.1 ≠ v) (b : Bool) : r ∈ f.restrict v b := by
  apply CNF.mem_restrict.mpr
  refine ⟨r,present,fun h => away _ h rfl,List.filter_eq_self.mpr ?_⟩
  intro l hl
  have off : l ≠ (v,!b) := fun eq => away l hl (congrArg Prod.fst eq)
  simpa using off

private theorem taut_filter {r : Clause Nat} {v : Nat} {b : Bool} (taut : Tautological r) (survives : (v,b) ∉ r) :
    Tautological (r.filter (· ≠ (v,!b))) := by
  obtain ⟨w,pos,neg⟩ := taut
  have off : w ≠ v := by
    rintro rfl
    cases b <;> contradiction
  exact ⟨w,List.mem_filter.mpr ⟨pos,by simp [off]⟩,List.mem_filter.mpr ⟨neg,by simp [off]⟩⟩

theorem Protected.restrict {i v : Nat} {f : CNF Nat} (hold : Protected i f) (off : v / 3 ≠ i) (b : Bool) :
    Protected i (f.restrict v b) := by
  have away {s : Bool} : ∀ l ∈ row i s, l.1 ≠ v := fun l hl eq => off (eq ▸ row_group hl)
  refine ⟨kept_row hold.pos away b,kept_row hold.neg away b,?_⟩
  intro c hc
  obtain ⟨r,hr,survives,rfl⟩ := CNF.mem_restrict.mp hc
  rintro ⟨l,hl,group⟩
  rcases hold.touch r hr ⟨l,(List.mem_filter.mp hl).1,group⟩ with rfl | rfl | taut
  · apply Or.inl
    exact List.filter_eq_self.mpr (fun t ht => by simpa using
      (show t ≠ (v,!b) from fun eq => away t ht (congrArg Prod.fst eq)))
  · apply Or.inr
    apply Or.inl
    exact List.filter_eq_self.mpr (fun t ht => by simpa using
      (show t ≠ (v,!b) from fun eq => away t ht (congrArg Prod.fst eq)))
  · exact Or.inr (Or.inr (taut_filter taut survives))

private theorem Protected.unit_away {i : Nat} {f : CNF Nat} (hold : Protected i f) {l : Literal Nat}
    (unit : [l] ∈ f) : l.1 / 3 ≠ i := by
  intro group
  rcases hold.touch [l] unit ⟨l,List.mem_cons_self,group⟩ with h | h | ⟨v,h,k⟩
  · have len := congrArg List.length h
    change 1 = 3 at len
    omega
  · have len := congrArg List.length h
    change 1 = 3 at len
    omega
  · have bad := (List.mem_singleton.mp h).trans (List.mem_singleton.mp k).symm
    exact Bool.false_ne_true (congrArg Prod.snd bad).symm

theorem Protected.propagate {i : Nat} {f : CNF Nat} (hold : Protected i f) : Protected i f.unitPropagate := by
  have keep (fuel : Nat) (g : CNF Nat) (h : Protected i g) : Protected i (CNF.unitPropagateWithTrailAux fuel g).2 := by
    induction fuel generalizing g with
    | zero => exact h
    | succ n ih =>
      cases hit : g.findUnit? with
      | none => simpa [CNF.unitPropagateWithTrailAux,hit] using h
      | some l =>
        simpa [CNF.unitPropagateWithTrailAux,hit] using
          ih (g.restrict l.1 l.2) (h.restrict (h.unit_away (CNF.mem_of_findUnit?_eq_some hit)) l.2)
  exact keep f.length f hold

theorem binary_width (f : CNF Nat) : ∀ r ∈ HornHull.binaryPart f, r.length ≤ 2 :=
  fun _ hr => of_decide_eq_true (List.mem_filter.mp hr).2

private theorem binary_model {i : Nat} {f : CNF Nat} (hold : Protected i f) {a : Nat → Bool}
    (model : f.eval a = true) (bit : Bool) :
    (HornHull.binaryPart f).eval (fun v => if v/3 = i then bit else a v) = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r hr
  have base := (List.mem_filter.mp hr).1
  by_cases meets : ∃ l ∈ r, l.1 / 3 = i
  · rcases hold.touch r base meets with rfl | rfl | taut
    · have cap := binary_width f _ hr
      contradiction
    · have cap := binary_width f _ hr
      contradiction
    · exact taut_eval taut _
  · obtain ⟨l,hl,value⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp model r base)
    exact (Clause.eval_eq_true_iff ..).mpr ⟨l,hl,by simp [show l.1 / 3 ≠ i from fun h => meets ⟨l,hl,h⟩,value]⟩

private theorem row_failed (i : Nat) (b : Bool) (a : Nat → Bool) :
    (row i b).eval (fun v => if v/3=i then !b else a v) = false := by
  apply Bool.eq_false_of_not_eq_true
  intro yes
  obtain ⟨l,hl,value⟩ := (Clause.eval_eq_true_iff ..).mp yes
  have bit : l.2 = b := by
    simp only [row,List.mem_cons,List.not_mem_nil,or_false] at hl
    rcases hl with rfl | rfl | rfl <;> rfl
  simp only [row_group hl,ite_true,bit] at value
  cases b <;> contradiction

theorem absorb_keeps {f : CNF Nat} {r : Clause Nat} (used : r ∈ f) {a : Nat → Bool}
    (base : (HornHull.binaryPart f).eval a = true) (bad : r.eval a = false) : r ∈ HornHull.absorb f := by
  have notImplied : JointPivot.implies (HornHull.binaryPart f,[r]) = false := by
    apply Bool.eq_false_of_not_eq_true
    intro h
    have obeys := (JointPivot.implies_spec _ _ (binary_width f)).mp h a base
    have yes := (CNF.eval_eq_true_iff ..).mp obeys r List.mem_cons_self
    rw [bad] at yes
    contradiction
  exact List.mem_filter.mpr ⟨used,by simp [notImplied]⟩

theorem query_pending {f : CNF Nat} {pins : Clause Nat} {i : Nat}
    (hold : Protected i (HornHull.restrict f pins)) (sat : (HornHull.restrict f pins).Satisfiable) :
    HornHull.query f pins = none := by
  let h := HornHull.reduced f pins
  have safe : Protected i h := hold.propagate
  obtain ⟨a,model⟩ := (CNF.satisfiable_unitPropagate_iff _).mpr sat
  have bits : TwoSAT.solve (HornHull.binaryPart h) = true := (TwoSAT.solve_eq_true_iff_mem _).mpr
    ⟨binary_width h,_,binary_model safe model false⟩
  have pos := absorb_keeps safe.pos (binary_model safe model (!true)) (row_failed i true a)
  have neg := absorb_keeps safe.neg (binary_model safe model (!false)) (row_failed i false a)
  have blocked := HornHull.complementary_triples_obstruct_horn pos neg
  change (if TwoSAT.solve (HornHull.binaryPart h) then decideHorn (HornHull.absorb h) else some false) = none
  rw [ite_eq_left bits]
  cases result : decideHorn (HornHull.absorb h) with
  | none => rfl
  | some x => exact (blocked ((decideHorn_spec _ _).mp result).1).elim

theorem restrict_empty (f : CNF Nat) : HornHull.restrict f [] = f := by
  have survive : HornHull.surviving ([] : Clause Nat) = fun _ => true := by
    funext r
    simp [HornHull.surviving]
  have erase : HornHull.erasePins ([] : Clause Nat) = id := by
    funext r
    simp [HornHull.erasePins]
  simp [HornHull.restrict,survive,erase]

theorem restrict_single (f : CNF Nat) (v : Nat) (b : Bool) : HornHull.restrict f [(v,b)] = f.restrict v (!b) := by
  have survives (r : Clause Nat) : HornHull.surviving [(v,b)] r = decide ((v,!b) ∉ r) := by
    have search : (r.any (fun l => ([(v,b)] : Clause Nat).contains (Unate.flip l)) = true) ↔ (v,!b) ∈ r := by
      rw [List.any_eq_true]
      constructor
      · rintro ⟨⟨w,s⟩,used,hit⟩
        have eq := List.mem_singleton.mp (List.contains_iff_mem.mp hit)
        obtain ⟨rfl,bs⟩ := Prod.mk.inj (show (w,!s) = (v,b) from eq)
        cases s <;> cases b <;> simp_all
      · intro used
        exact ⟨(v,!b),used,by cases b <;> simp [Unate.flip]⟩
    apply Bool.eq_iff_iff.mpr
    simp only [HornHull.surviving,Bool.not_eq_true',Bool.eq_false_iff,ne_eq,decide_eq_true_eq,search]
  have erase (r : Clause Nat) : HornHull.erasePins [(v,b)] r = r.filter (· ≠ (v,b)) := by
    apply List.filter_congr
    intro l _
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.not_eq_true',Bool.eq_false_iff,ne_eq,List.contains_iff_mem,
      List.mem_singleton,decide_eq_true_eq]
  rw [HornHull.restrict,CNF.restrict,funext survives,funext erase]
  simp only [Bool.not_not]

private theorem branch_cannot_accept {f : CNF Nat} {v i : Nat} (hold : Protected i f) (off : v / 3 ≠ i) (b : Bool) :
    HullSplit.branch f (v,b) ≠ some true := by
  intro hit
  obtain ⟨a,model,neg⟩ := (HullSplit.branch_exact hit).mp rfl
  have bit : a v = !b := by
    cases h : a v <;> cases b <;> simp_all [Clause.eval_cons,Clause.eval_nil,Literal.eval]
  have sat : (f.restrict v (!b)).Satisfiable := ⟨a,(CNF.eval_restrict_of_eq bit).trans model⟩
  have safe := hold.restrict off (!b)
  have notBinary : HullSplit.binary (f.restrict v (!b)) = false := by
    apply Bool.eq_false_of_not_eq_true
    intro yes
    have small := (HullSplit.binary_iff _).mp yes _ safe.pos
    contradiction
  have pending : HornHull.query f [(v,b)] = none := by
    apply query_pending (i := i) <;> rwa [restrict_single]
  simp [HullSplit.branch,restrict_single,notBinary,pending] at hit

theorem trial_pending {f : CNF Nat} {v i : Nat} (sat : f.Satisfiable) (hold : Protected i f)
    (off : v/3 ≠ i) : HullSplit.trial f v = none := by
  cases h : HullSplit.trial f v with
  | none => rfl
  | some b =>
    have yes : b = true := (HullSplit.trial_exact h).mpr sat
    subst b
    have a : (HullSplit.branch f (v,false) == some true) = false :=
      Bool.eq_false_of_not_eq_true (fun he => branch_cannot_accept hold off false (beq_iff_eq.mp he))
    have b : (HullSplit.branch f (v,true) == some true) = false :=
      Bool.eq_false_of_not_eq_true (fun he => branch_cannot_accept hold off true (beq_iff_eq.mp he))
    unfold HullSplit.trial HullSplit.joinBits at h
    rw [a,b] at h
    split at h <;> simp_all

theorem classify_pending {p : HullSplit.Piece} {i j : Nat} (sat : p.2.Satisfiable)
    (a : Protected i p.2) (b : Protected j p.2) (distinct : i ≠ j) : HullSplit.classify p = none := by
  have root : HornHull.query p.2 [] = none := by apply query_pending (i := i) <;> rwa [restrict_empty]
  have all (v : Nat) : HullSplit.trial p.2 v = none := by
    by_cases h : v/3 = i
    · exact trial_pending sat b (fun eq => distinct (h.symm.trans eq))
    · exact trial_pending sat a h
  have lacks (bit : Bool) : (p.1.map (HullSplit.trial p.2)).contains (some bit) = false := by
    apply Bool.eq_false_of_not_eq_true
    intro yes
    obtain ⟨v,_,tested⟩ := List.mem_map.mp (List.contains_iff_mem.mp yes)
    rw [all v] at tested
    contradiction
  simp only [HullSplit.classify,root,Option.orElse_none,HullSplit.firstDecision,lacks,Bool.false_eq_true,ite_false]

theorem solve_pending_of_piece {f : CNF Nat} {p : HullSplit.Piece} (sat : f.Satisfiable)
    (used : p ∈ HullSplit.pieces f) (pending : HullSplit.classify p = none) : HullSplit.solve f = none := by
  have clear : f.contains [] = false := by
    apply Bool.eq_false_of_not_eq_true
    intro yes
    obtain ⟨a,model⟩ := sat
    have impossible := (CNF.eval_eq_true_iff ..).mp model [] (List.contains_iff_mem.mp yes)
    contradiction
  cases h : HullSplit.solve f with
  | none => rfl
  | some b =>
    have yes := (HullSplit.solve_exact h).mpr sat
    subst b
    have all : HullSplit.meet ((HullSplit.pieces f).map HullSplit.classify) = some true := by
      simpa only [HullSplit.solve,clear,Bool.false_eq_true,ite_false] using h
    unfold HullSplit.meet at all
    split at all
    · contradiction
    · split at all
      · rename_i each
        have hit := List.all_eq_true.mp each _ (List.mem_map_of_mem used)
        rw [pending] at hit
        contradiction
      · contradiction

def link (u v : Nat) : Clause Nat := [(u,true),(u,false),(v,true)]

theorem link_taut (u v : Nat) : Tautological (link u v) := ⟨u,by simp [link],by simp [link]⟩

theorem whole_piece_of_rows {f : CNF Nat} (sat : f.Satisfiable) {u : Nat} (used : u ∈ f.distinctVars)
    (connects : ∀ v ∈ f.distinctVars, v ≠ u → ∃ r ∈ f, (u,true) ∈ r ∧ (v,true) ∈ r) :
    (f.distinctVars,f) ∈ HullSplit.pieces f := by
  have zone : Component.zone f (Component.links f) u = f.distinctVars := by
    apply List.filter_eq_self.mpr
    intro v hv
    by_cases same : v = u
    · subst v
      exact (List.mem_filter.mp (Component.zone_seed used)).2
    obtain ⟨r,hr,left,right⟩ := connects v hv same
    have near := Component.zone_holds_row hr left right (Component.zone_seed used)
    exact (List.mem_filter.mp near).2
  have inZones : f.distinctVars ∈ Component.zones f := zone ▸ Component.zone_in_zones used
  have all : TwoTerminal.localRows f f.distinctVars = f := by
    apply List.filter_eq_self.mpr
    intro r hr
    have nonempty : r ≠ [] := by
      rintro rfl
      obtain ⟨a,model⟩ := sat
      exact Bool.false_ne_true ((CNF.eval_eq_true_iff ..).mp model _ hr)
    obtain ⟨l,hl⟩ := List.exists_mem_of_ne_nil r nonempty
    exact (TwoTerminal.touches_iff ..).mpr ⟨l,hl,CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨r,hr,l.2,hl⟩)⟩
  exact List.mem_map.mpr ⟨_,inZones,by rw [all]⟩

theorem whole_piece {f : CNF Nat} (sat : f.Satisfiable) {u : Nat} (used : u ∈ f.distinctVars)
    (connects : ∀ v ∈ f.distinctVars, link u v ∈ f) : (f.distinctVars,f) ∈ HullSplit.pieces f :=
  whole_piece_of_rows sat used (fun v hv _ => ⟨link u v,connects v hv,by simp [link],by simp [link]⟩)

theorem protected_whole_pending {f : CNF Nat} (sat : f.Satisfiable) {i j : Nat} (distinct : i ≠ j)
    (first : Protected i f) (second : Protected j f)
    (links : ∀ u ∈ f.distinctVars, ∀ v ∈ f.distinctVars, link u v ∈ f) : HullSplit.solve f = none := by
  have seed : 3*i ∈ f.distinctVars := CNF.mem_distinctVars.mpr
    (CNF.mem_vars.mpr ⟨_,first.pos,true,List.mem_cons_self⟩)
  exact solve_pending_of_piece sat (whole_piece sat seed (links _ seed)) (classify_pending sat first second distinct)

end CanonicalResidual.ProjectionWidth.RelativeBorder.Obstruction
