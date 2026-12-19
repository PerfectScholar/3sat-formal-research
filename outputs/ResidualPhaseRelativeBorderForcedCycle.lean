import ResidualPhaseRelativeBorderForcedBatchRun
import ResidualPhaseRelativeBorderGuardRun

/-! An all-ternary guard is forced by an odd cycle after denying the guard. -/
namespace CanonicalResidual.ProjectionWidth.RelativeBorder.ForcedBatch.OddCycle

open Cslib.Logic.PL Cslib.Complexity
open HullSplit (row repeated)
open Obstruction (mem_repeated row_group)
open GuardObstruction (guards labelCount link mem_guards guard_away fresh_guard Layout)
open TwoTerminal (localRows)

def cycle : CNF Nat := [[(0,true),(1,true)],[(0,false),(1,false)],
  [(1,true),(2,true)],[(1,false),(2,false)],[(2,true),(0,true)],[(2,false),(0,false)]]

theorem cycle_unsat : ¬ cycle.Satisfiable := by
  rintro ⟨a,model⟩
  cases a0 : a 0 <;> cases a1 : a 1 <;> cases a2 : a 2 <;>
    simp [cycle,CNF.eval_cons,CNF.eval_nil,Clause.eval_cons,Clause.eval_nil,Literal.eval,a0,a1,a2] at model

private theorem cycle_kind {c : Clause Nat} (used : c∈cycle) :
    ∃ u v : Nat, ∃ b : Bool, u<3 ∧ v<3 ∧ u≠v ∧ c=[(u,b),(v,b)] := by
  simp only [cycle,List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨0,1,true,by decide,by decide,by decide,rfl⟩
  · exact ⟨0,1,false,by decide,by decide,by decide,rfl⟩
  · exact ⟨1,2,true,by decide,by decide,by decide,rfl⟩
  · exact ⟨1,2,false,by decide,by decide,by decide,rfl⟩
  · exact ⟨2,0,true,by decide,by decide,by decide,rfl⟩
  · exact ⟨2,0,false,by decide,by decide,by decide,rfl⟩

def gates (n : Nat) : CNF Nat := (guards n).flatMap fun h => cycle.map ((h,true) :: ·)

def padded (n : Nat) : CNF Nat := (repeated n ++ gates n) ++ GuardObstruction.links n

theorem mem_gate {n : Nat} {r : Clause Nat} : r∈gates n ↔ ∃ h∈guards n, ∃ c∈cycle, r=(h,true)::c := by
  simp only [gates,List.mem_flatMap,List.mem_map]
  constructor <;> rintro ⟨h,hh,c,hc,eq⟩ <;> exact ⟨h,hh,c,hc,eq.symm⟩

theorem gate_in {n h : Nat} (on : h∈guards n) {c : Clause Nat} (used : c∈cycle) : (h,true)::c ∈ padded n :=
  List.mem_append_left _ (List.mem_append_right _ (mem_gate.mpr ⟨h,on,c,used,rfl⟩))

theorem link_in {n h u v : Nat} (on : h∈guards n) (hu : u < labelCount n) (hv : v < labelCount n)
    (uh : u ≠ h) (vh : v ≠ h) (vu : v ≠ u) : link h u v ∈ padded n :=
  List.mem_append_right _ (GuardObstruction.mem_links.mpr ⟨h,on,u,hu,v,hv,uh,vh,vu,rfl⟩)

private theorem small_name {n i : Nat} (small : i<n) {s : Bool} {l : Literal Nat} (used : l∈row i s) : l.1 < 3*n := by
  have eq := row_group used
  omega

private theorem no_guard {n v : Nat} (small : v < 3*n) : v∉guards n := fun h => (Nat.not_le_of_gt small) (mem_guards.mp h).1

theorem model_gate {n h : Nat} (on : h∈guards n) {inside : List Nat} (seen : h∈inside) {a : Nat → Bool}
    (valid : (localRows (padded n) inside).eval a=true) : a h=true := by
  apply Bool.eq_true_of_not_eq_false
  intro off
  apply cycle_unsat
  refine ⟨a,(CNF.eval_eq_true_iff ..).mpr ?_⟩
  intro c used
  have loaded : (h,true)::c ∈ localRows (padded n) inside := TwoTerminal.mem_local.mpr
    ⟨gate_in on used,(h,true),List.mem_cons_self,seen⟩
  have yes := (CNF.eval_eq_true_iff ..).mp valid _ loaded
  simpa [Clause.eval_cons,Literal.eval,off] using yes

def model (n : Nat) (sign : Bool) (v : Nat) : Bool :=
  if v∈guards n then true else (decide (v % 3 = 0) == sign)

theorem model_eval (n : Nat) (sign : Bool) : (padded n).eval (model n sign) = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r hr
  rcases List.mem_append.mp hr with previous | outer
  · rcases List.mem_append.mp previous with old | gate
    · obtain ⟨i,hi,b,rfl⟩ := mem_repeated.mp old
      have v0 : model n sign (3*i) = sign := by
        have off : 3*i ∉ guards n := no_guard (by omega)
        have mod : 3*i%3=0 := by omega
        cases sign <;> simp [model,off,mod]
      have v1 : model n sign (3*i+1) = !sign := by
        have off : 3*i+1 ∉ guards n := no_guard (by omega)
        have mod : (3*i+1)%3 = 1 := by omega
        cases sign <;> simp [model,off,mod]
      by_cases same : sign = b
      · exact (Clause.eval_eq_true_iff ..).mpr ⟨(3*i,b),List.mem_cons_self,v0.trans same⟩
      · have opposite : (!sign) = b := by cases sign <;> cases b <;> simp_all
        exact (Clause.eval_eq_true_iff ..).mpr ⟨(3*i+1,b),by simp [row],v1.trans opposite⟩
    · obtain ⟨h,hg,c,hc,rfl⟩ := mem_gate.mp gate
      exact (Clause.eval_eq_true_iff ..).mpr ⟨(h,true),List.mem_cons_self,by simp [model,hg]⟩
  · obtain ⟨h,hg,u,_,v,_,_,_,_,rfl⟩ := GuardObstruction.mem_links.mp outer
    exact (Clause.eval_eq_true_iff ..).mpr ⟨(h,true),List.mem_cons_self,by simp [model,hg]⟩

theorem padded_sat (n : Nat) : (padded n).Satisfiable := ⟨model n true,model_eval n true⟩

theorem padded_scope {n v : Nat} (live : v∈(padded n).distinctVars) : v < labelCount n := by
  obtain ⟨r,hr,b,lit⟩ := CNF.mem_vars.mp (CNF.mem_distinctVars.mp live)
  rcases List.mem_append.mp hr with core | outer
  · rcases List.mem_append.mp core with old | gate
    · obtain ⟨i,hi,s,rfl⟩ := mem_repeated.mp old
      have small := small_name hi lit
      unfold labelCount
      omega
    · obtain ⟨h,hg,c,hc,rfl⟩ := mem_gate.mp gate
      obtain ⟨x,y,s,hx,hy,_,rfl⟩ := cycle_kind hc
      have hBound := (mem_guards.mp hg).2
      simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at lit
      rcases lit with ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> unfold labelCount <;> omega
  · exact GuardObstruction.padded_scope (CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr
      ⟨r,List.mem_append_right _ outer,b,lit⟩))

theorem padded_active {n v : Nat} (small : v < labelCount n) : v∈(padded n).distinctVars := by
  let u := if v=0 then 1 else 0
  have diff : v≠u := by unfold u; split <;> omega
  have live : u < labelCount n := by unfold u labelCount; split <;> omega
  obtain ⟨h,hg,off⟩ := fresh_guard n [u,v] (by change 2≤5; decide)
  have uh : u≠h := fun eq => off (by simp [eq])
  have vh : v≠h := fun eq => off (by simp [eq])
  exact CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨_,link_in hg live small uh vh diff,true,by simp [link]⟩)

theorem rows_distinct {n : Nat} (enough : 1≤n) : ∀r∈padded n, r.length=3 ∧ (r.map Prod.fst).Nodup := by
  intro r hr
  rcases List.mem_append.mp hr with core | outer
  · rcases List.mem_append.mp core with old | gate
    · obtain ⟨i,_,b,rfl⟩ := mem_repeated.mp old
      simp [row]
    · obtain ⟨h,hg,c,hc,rfl⟩ := mem_gate.mp gate
      obtain ⟨x,y,b,hx,hy,xy,rfl⟩ := cycle_kind hc
      have lower := (mem_guards.mp hg).1
      have hX : h≠x := by omega
      have hY : h≠y := by omega
      simp [hX,hY,xy]
  · obtain ⟨h,_,u,_,v,_,uh,vh,vu,rfl⟩ := GuardObstruction.mem_links.mp outer
    simp [link,Ne.symm uh,Ne.symm vh,Ne.symm vu]

private theorem positive_guards {n : Nat} (enough : 1≤n) : ∀r∈padded n, ∀l∈r, l.1∈guards n → l.2=true := by
  intro r hr l hl on
  rcases List.mem_append.mp hr with core | outer
  · rcases List.mem_append.mp core with old | gate
    · obtain ⟨i,hi,s,rfl⟩ := mem_repeated.mp old
      exact (no_guard (small_name hi hl) on).elim
    · obtain ⟨h,hg,c,hc,rfl⟩ := mem_gate.mp gate
      obtain ⟨x,y,b,hx,hy,_,rfl⟩ := cycle_kind hc
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
      rcases hl with rfl | rfl | rfl
      · rfl
      · exact (no_guard (show x<3*n by omega) on).elim
      · exact (no_guard (show y<3*n by omega) on).elim
  · obtain ⟨h,_,u,_,v,_,_,_,_,rfl⟩ := GuardObstruction.mem_links.mp outer
    simp only [link,List.mem_cons,List.not_mem_nil,or_false] at hl
    rcases hl with rfl | rfl | rfl <;> rfl

theorem guarded_layout {n : Nat} (enough : 1≤n) : Layout n (padded n) := by
  refine ⟨padded_scope,padded_active,padded_sat n,?_,link_in,?_⟩
  swap
  · intro i h on seen a valid
    exact model_gate on seen valid
  intro i hi
  have used (b : Bool) : row i b ∈ padded n := List.mem_append_left _ (List.mem_append_left _ (mem_repeated.mpr ⟨i,hi,b,rfl⟩))
  refine ⟨used true,used false,fun _ on => guard_away on hi,positive_guards enough,?_⟩
  intro r hr
  rintro ⟨l,hl,group⟩
  rcases List.mem_append.mp hr with core | guardLink
  · rcases List.mem_append.mp core with old | gate
    · obtain ⟨j,_,b,rfl⟩ := mem_repeated.mp old
      have eq := (row_group hl).symm.trans group
      subst j
      cases b <;> simp
    · obtain ⟨h,hg,c,hc,rfl⟩ := mem_gate.mp gate
      exact Or.inr (Or.inr ⟨h,hg,List.mem_cons_self⟩)
  · obtain ⟨h,hg,u,_,v,_,_,_,_,rfl⟩ := GuardObstruction.mem_links.mp guardLink
    exact Or.inr (Or.inr ⟨h,hg,List.mem_cons_self⟩)

theorem rejects_guard {n h : Nat} (enough : 1≤n) (on : h∈guards n) :
    rejects (padded n) (h,true) = true := by
  have includes : cycle ⊆ HornHull.binaryPart ((padded n).restrict h false) := by
    intro c hc
    obtain ⟨u,v,b,hu,hv,_,rfl⟩ := cycle_kind hc
    have lower := (mem_guards.mp on).1
    have hU : u ≠ h := by omega
    have hV : v ≠ h := by omega
    apply List.mem_filter.mpr
    refine ⟨CNF.mem_restrict.mpr ⟨_,gate_in on hc,?_,?_⟩,rfl⟩
    · simp [Ne.symm hU,Ne.symm hV]
    · simp [hU,hV]
  have no : TwoSAT.solve (HornHull.binaryPart ((padded n).restrict h false)) = false := by
    apply Bool.eq_false_of_not_eq_true
    intro yes
    obtain ⟨_,a,model⟩ := (TwoSAT.solve_eq_true_iff_mem _).mp yes
    exact cycle_unsat ⟨a,(CNF.eval_eq_true_iff ..).mpr fun c hc =>
      (CNF.eval_eq_true_iff ..).mp model c (includes hc)⟩
  change (!TwoSAT.solve (HornHull.binaryPart ((padded n).restrict h false))) = true
  simp [no]

theorem forced_iff_guard {n : Nat} (enough : 1≤n) {l : Literal Nat} :
    l ∈ forced (padded n) ↔ l.1∈guards n ∧ l.2=true := by
  rcases l with ⟨v,b⟩
  constructor
  · intro hl
    have agree (s : Bool) : model n s v = b := rejects_sound (mem_forced.mp hl).2 (model_eval n s)
    by_cases on : v∈guards n
    · exact ⟨on,by simpa [model,on] using (agree true).symm⟩
    · have diff := (agree true).trans (agree false).symm
      cases mod : decide (v%3=0) <;> simp [model,on,mod] at diff
  · rintro ⟨on,rfl⟩
    have upper := (mem_guards.mp on).2
    exact mem_forced.mpr ⟨padded_active (by unfold labelCount; omega),rejects_guard enough on⟩

private theorem restrict_append (f g : CNF Nat) (pins : Clause Nat) :
    (f++g : CNF Nat).restrictList pins = f.restrictList pins ++ g.restrictList pins := by
  induction pins generalizing f g with
  | nil => rfl
  | cons l ls ih =>
    simp only [CNF.restrictList_cons]
    have one : (f++g : CNF Nat).restrict l.1 l.2 = f.restrict l.1 l.2 ++ g.restrict l.1 l.2 := by
      simp [CNF.restrict,List.filter_append,List.map_append]
    rw [one,ih]

private theorem restrict_repeated {n : Nat} {pins : Clause Nat}
    (all : ∀l∈pins, l.1∈guards n) : (repeated n).restrictList pins = repeated n := by
  induction pins with
  | nil => rfl
  | cons l ls ih =>
    have outside : l.1 ∉ (repeated n).vars := by
      rintro used
      obtain ⟨r,hr,b,seen⟩ := CNF.mem_vars.mp used
      obtain ⟨i,hi,s,rfl⟩ := mem_repeated.mp hr
      exact no_guard (small_name hi seen) (all l List.mem_cons_self)
    rw [CNF.restrictList_cons,CNF.restrict_eq_self_of_notMem_vars outside]
    exact ih (fun x hx => all x (List.mem_cons_of_mem _ hx))

private theorem restrict_covered {g : CNF Nat} {pins : Clause Nat}
    (positive : ∀l∈pins, l.2=true) (covers : ∀r∈g, ∃l∈pins, l∈r) : g.restrictList pins = [] := by
  induction pins generalizing g with
  | nil =>
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro r used
    obtain ⟨l,none,_⟩ := covers r used
    exact List.not_mem_nil none
  | cons p ps ih =>
    simp only [CNF.restrictList_cons]
    apply ih (fun l hl => positive l (List.mem_cons_of_mem _ hl))
    intro d hd
    obtain ⟨r,hr,avoids,rfl⟩ := CNF.mem_restrict.mp hd
    obtain ⟨q,hq,seen⟩ := covers r hr
    have qPos := positive q hq
    have pPos := positive p List.mem_cons_self
    refine ⟨q,?_,List.mem_filter.mpr ⟨seen,?_⟩⟩
    · rcases List.mem_cons.mp hq with rfl | later
      · exact (avoids seen).elim
      · exact later
    · have diff : q ≠ (p.1,!p.2) := by
        intro same
        have signs := congrArg Prod.snd same
        change q.2 = (!p.2) at signs
        simp [qPos,pPos] at signs
      simp [diff]

theorem projection_eq {n : Nat} (enough : 1≤n) : ForcedBatch.restrict (padded n) = repeated n := by
  change ((repeated n ++ gates n) ++ GuardObstruction.links n : CNF Nat).restrictList (forced (padded n)) = repeated n
  rw [List.append_assoc,restrict_append,restrict_repeated (fun l hl => ((forced_iff_guard enough).mp hl).1)]
  have gone : (gates n ++ GuardObstruction.links n : CNF Nat).restrictList (forced (padded n)) = [] := by
    apply restrict_covered (fun l hl => ((forced_iff_guard enough).mp hl).2)
    intro r hr
    rcases List.mem_append.mp hr with gate | outer
    · obtain ⟨h,hg,c,hc,rfl⟩ := mem_gate.mp gate
      exact ⟨(h,true),(forced_iff_guard enough).mpr ⟨hg,rfl⟩,List.mem_cons_self⟩
    · obtain ⟨h,hg,u,_,v,_,_,_,_,rfl⟩ := GuardObstruction.mem_links.mp outer
      exact ⟨(h,true),(forced_iff_guard enough).mpr ⟨hg,rfl⟩,List.mem_cons_self⟩
  rw [gone,List.append_nil]

theorem projection_accepted {n : Nat} (enough : 1≤n) :
    HullSplit.solve (ForcedBatch.restrict (padded n)) = some true := by
  rw [projection_eq enough]
  exact HullSplit.repeated_solved n

theorem batch_accepted {n : Nat} (enough : 1≤n) : ForcedBatch.solve (padded n) = some true := by
  simp [ForcedBatch.solve,projection_accepted enough]

private def touches (n : Nat) (r : Clause Nat) : Prop := ∃ l∈r, l.1∈guards n

private def negatives (r : Clause Nat) : Nat := (r.filter fun l => !l.2).length

private theorem negative_profile {n : Nat} {r : Clause Nat} (used : r∈padded n) :
    (touches n r → negatives r=0 ∨ negatives r=2) ∧
    (¬touches n r → negatives r=0 ∨ negatives r=3) := by
  rcases List.mem_append.mp used with core | outer
  · rcases List.mem_append.mp core with old | gate
    · obtain ⟨i,hi,b,rfl⟩ := mem_repeated.mp old
      have none : ¬ touches n (row i b) := by
        rintro ⟨l,hl,on⟩
        exact no_guard (small_name hi hl) on
      refine ⟨fun on => (none on).elim,fun _ => ?_⟩
      cases b <;> simp [negatives,row]
    · obtain ⟨h,hg,c,hc,rfl⟩ := mem_gate.mp gate
      obtain ⟨x,y,b,_,_,_,rfl⟩ := cycle_kind hc
      refine ⟨fun _ => ?_,fun off => (off ⟨(h,true),List.mem_cons_self,hg⟩).elim⟩
      cases b <;> simp [negatives]
  · obtain ⟨h,hg,u,_,v,_,_,_,_,rfl⟩ := GuardObstruction.mem_links.mp outer
    exact ⟨fun _ => .inl rfl,fun off => (off ⟨(h,true),List.mem_cons_self,hg⟩).elim⟩

private theorem touches_perm {n : Nat} {r d : Clause Nat} (same : r.Perm d) :
    touches n r ↔ touches n d := by
  unfold touches
  simp only [same.mem_iff]

private theorem touches_flip (n : Nat) (l : Literal Nat) (tail : Clause Nat) :
    touches n (l::tail) ↔ touches n (Unate.flip l::tail) := by
  simp only [touches,List.mem_cons]
  constructor <;> rintro ⟨x,(same | mem),hx⟩
  · exact ⟨Unate.flip l,.inl rfl,by simpa only [same,Unate.flip] using hx⟩
  · exact ⟨x,.inr mem,hx⟩
  · exact ⟨l,.inl rfl,by simpa only [same,Unate.flip] using hx⟩
  · exact ⟨x,.inr mem,hx⟩

private theorem flip_ne (l : Literal Nat) : Unate.flip l ≠ l := by
  rcases l with ⟨v,s⟩
  cases s <;> simp [Unate.flip]

theorem previous_ready {n : Nat} (enough : 1≤n) : Learn.Ready (padded n) := by
  intro r hr l hl
  apply Bool.eq_false_of_not_eq_true
  intro works
  obtain ⟨d,hd,sub⟩ := Learn.canDrop_iff.mp works
  let tail := PhaseSubclause.removeLiteral r l
  have rUnique := (rows_distinct enough r hr).2
  have rNodup := List.Nodup.of_map Prod.fst rUnique
  have tailNodup : tail.Nodup := rNodup.filter _
  have skips : l∉tail := by simp [tail,PhaseSubclause.removeLiteral]
  have skipsFlip : Unate.flip l∉tail := by
    intro seen
    have used := (List.mem_filter.mp seen).1
    exact flip_ne l (List.inj_on_of_nodup_map rUnique used hl rfl)
  have rPerm : r.Perm (l::tail) := by
    apply (List.perm_ext_iff_of_nodup rNodup (List.nodup_cons.mpr ⟨skips,tailNodup⟩)).mpr
    intro x
    by_cases same : x=l
    · subst x
      simp [hl]
    · simp [tail,PhaseSubclause.removeLiteral,same]
  have dNodup := List.Nodup.of_map Prod.fst (rows_distinct enough d hd).2
  have flippedNodup : (Unate.flip l::tail).Nodup := List.nodup_cons.mpr ⟨skipsFlip,tailNodup⟩
  have sizes : d.length = (Unate.flip l::tail).length := by
    rw [(rows_distinct enough d hd).1,← show (l::tail).length = (Unate.flip l::tail).length from rfl,
      ← rPerm.length_eq,(rows_distinct enough r hr).1]
  have eqSet : d.toFinset = (Unate.flip l::tail).toFinset := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      exact List.mem_toFinset.mpr (sub (List.mem_toFinset.mp hx))
    · rw [List.toFinset_card_of_nodup dNodup,List.toFinset_card_of_nodup flippedNodup,sizes]
  have dPerm : d.Perm (Unate.flip l::tail) := by
    apply (List.perm_ext_iff_of_nodup dNodup flippedNodup).mpr
    intro x
    rw [← List.mem_toFinset,eqSet,List.mem_toFinset]
  have sameGuards := (touches_perm rPerm).trans ((touches_flip n l tail).trans (touches_perm dPerm).symm)
  have a : negatives r = negatives (l::tail) := (rPerm.filter _).length_eq
  have b : negatives d = negatives (Unate.flip l::tail) := (dPerm.filter _).length_eq
  by_cases seen : touches n r
  · have rCount := (negative_profile hr).1 seen
    have dCount := (negative_profile hd).1 (sameGuards.mp seen)
    cases sign : l.2 <;> simp [negatives,Unate.flip,sign] at a b <;> unfold negatives at rCount dCount <;> omega
  · have rCount := (negative_profile hr).2 seen
    have dCount := (negative_profile hd).2 (fun yes => seen (sameGuards.mpr yes))
    cases sign : l.2 <;> simp [negatives,Unate.flip,sign] at a b <;> unfold negatives at rCount dCount <;> omega

theorem binary_empty {n : Nat} (enough : 1≤n) : HornHull.binaryPart (padded n) = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro r used
  obtain ⟨hr,small⟩ := List.mem_filter.mp used
  have wide := (rows_distinct enough r hr).1
  simp [HornHull.isBinary,wide] at small

private theorem consistent_row {n : Nat} (enough : 1≤n) {r : Clause Nat} (used : r∈padded n) :
    Unate.consistent r = true := by
  apply (Unate.consistent_spec r).mpr
  intro l hl flip
  exact flip_ne l (List.inj_on_of_nodup_map (rows_distinct enough r used).2 flip hl rfl)

theorem clean_fixed {n : Nat} (enough : 1≤n) : GuardObstruction.clean (padded n) = padded n := by
  have stripped : Obstruction.strip (padded n) = padded n :=
    List.filter_eq_self.mpr (fun _ used => consistent_row enough used)
  change HornHull.absorb (Obstruction.strip (padded n)) = padded n
  rw [stripped]
  apply List.filter_eq_self.mpr
  intro r hr
  let a (v : Nat) := r.contains (v,false)
  have no : r.eval a = false := by
    apply Bool.eq_false_of_not_eq_true
    intro yes
    obtain ⟨⟨v,s⟩,used,bit⟩ := (Clause.eval_eq_true_iff ..).mp yes
    cases s
    · have on : a v = true := List.contains_iff_mem.mpr used
      rw [on] at bit
      contradiction
    · exact ((Unate.consistent_spec r).mp (consistent_row enough hr) (v,true) used)
        (List.contains_iff_mem.mp bit)
  have relaxed : (HornHull.binaryPart (padded n)).eval a = true := by rw [binary_empty enough]; rfl
  exact (List.mem_filter.mp (Obstruction.absorb_keeps hr relaxed no)).2

theorem previous_declines {n : Nat} (enough : 5≤n) : Learn.solve (padded n) = none := by
  have basic : 1≤n := by omega
  have layout := guarded_layout basic
  have step : Learn.step (padded n) = padded n :=
    (Learn.step_fixed_iff _).mpr ⟨previous_ready basic,clean_fixed basic⟩
  have joint : Learn.jointStep (padded n) = padded n :=
    (Learn.joint_fixed_iff _).mpr ⟨step,GuardObstruction.layout_detect_pending layout enough⟩
  have run : Learn.jointRun (padded n) = padded n := Function.iterate_fixed joint _
  simp [Learn.solve,run,GuardObstruction.layout_pending layout enough,GuardObstruction.layout_pool_pending layout enough]

end CanonicalResidual.ProjectionWidth.RelativeBorder.ForcedBatch.OddCycle
