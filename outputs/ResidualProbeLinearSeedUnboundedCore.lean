import ResidualProbeLinearSeedScheduleNative
import ResidualChoiceFrontierMajorityValueSplitTerminalCutPortsPhaseProbeTree

/-! Three pins can force a genuinely new clause whose refutation needs every source row. -/
namespace CanonicalResidual.Probe.SupportClosure.LinearSeeds.UnboundedCore

open Cslib.Logic.PL DistinctSupports
open HornPair (LinearThree)

def step (i : Nat) (b : Bool) : Clause Nat := [(i,false),(i+1,false),(i+3,b)]

def terminal (n : Nat) (b : Bool) : Clause Nat := [(n,false),(n+4,false),(n+5,!b)]

def formula (n : Nat) (bits : Nat → Bool) : CNF Nat :=
  ((List.range (n+3)).map fun i => step i (bits i)) ++ [terminal n (bits (n+3))]

def base (n : Nat) : CNF Nat := formula n (fun _ => true)

def flipAt (k i : Nat) : Bool := decide (i ≠ k)

def truePins (k : Nat) : Clause Nat := (List.range k).map fun x => (x,true)

def pins : Clause Nat := truePins 3

theorem formula_length (n : Nat) (bits : Nat → Bool) : (formula n bits).length = n+4 := by
  simp [formula]

theorem step_mem {n i : Nat} (h : i < n+3) (bits : Nat → Bool) : step i (bits i) ∈ formula n bits :=
  List.mem_append_left _ (List.mem_map.mpr ⟨i,List.mem_range.mpr h,rfl⟩)

theorem terminal_mem (n : Nat) (bits : Nat → Bool) : terminal n (bits (n+3)) ∈ formula n bits := by
  simp [formula]

private theorem mem_formula {n : Nat} {bits : Nat → Bool} {r : Clause Nat} (h : r ∈ formula n bits) :
    (∃ i < n+3,r = step i (bits i)) ∨ r = terminal n (bits (n+3)) := by
  rcases List.mem_append.mp h with earlier | last
  · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp earlier
    exact .inl ⟨i,List.mem_range.mp hi,rfl⟩
  · exact .inr (List.mem_singleton.mp last)

private theorem shared_le_one {s t : Finset Nat}
    (unique : ∀ x ∈ s, ∀ y ∈ s, x ∈ t → y ∈ t → x < y → False) : (s ∩ t).card ≤ 1 := by
  apply Finset.card_le_one_iff.mpr
  intro x y hx hy
  obtain ⟨xs,xt⟩ := Finset.mem_inter.mp hx
  obtain ⟨ys,yt⟩ := Finset.mem_inter.mp hy
  rcases lt_trichotomy x y with h | h | h
  · exact (unique x xs y ys xt yt h).elim
  · exact h
  · exact (unique y ys x xs yt xt h).elim

private theorem step_overlap {i j : Nat} {a b : Bool} (apart : i ≠ j) :
    (support (step i a) ∩ support (step j b)).card ≤ 1 := by
  apply shared_le_one
  simp only [step,support_triple,Finset.mem_insert,Finset.mem_singleton]
  intro x xs y ys xt yt order
  rcases xs with h | h | h <;> rcases ys with h' | h' | h' <;>
    rcases xt with k | k | k <;> rcases yt with k' | k' | k' <;> omega

private theorem terminal_overlap {n i : Nat} {a b : Bool} (inside : i < n+3) :
    (support (step i a) ∩ support (terminal n b)).card ≤ 1 := by
  apply shared_le_one
  simp only [step,terminal,support_triple,Finset.mem_insert,Finset.mem_singleton]
  intro x xs y ys xt yt order
  rcases xs with h | h | h <;> rcases ys with h' | h' | h' <;>
    rcases xt with k | k | k <;> rcases yt with k' | k' | k' <;> omega

theorem formula_linear (n : Nat) (bits : Nat → Bool) : LinearThree (formula n bits) := by
  constructor
  · intro r used
    rcases mem_formula used with ⟨i,_,rfl⟩ | rfl
    · exact ⟨rfl,by simp only [step,support_triple]; apply Finset.card_triple_eq_three_iff.mpr; omega⟩
    · exact ⟨rfl,by simp only [terminal,support_triple]; apply Finset.card_triple_eq_three_iff.mpr; omega⟩
  · intro r hr s hs apart
    rcases mem_formula hr with ⟨i,hi,rfl⟩ | rfl <;> rcases mem_formula hs with ⟨j,hj,rfl⟩ | rfl
    · exact step_overlap (fun same => apart (by rw [same]))
    · exact terminal_overlap hi
    · rw [Finset.inter_comm]
      exact terminal_overlap hj
    · exact (apart rfl).elim

theorem formula_supports (n : Nat) (bits signs : Nat → Bool) :
    (formula n bits).map (List.map Prod.fst) = (formula n signs).map (List.map Prod.fst) := by
  simp [formula,List.map_map,step,terminal,Function.comp_def]

private theorem prefix_mem {k v : Nat} {b : Bool} : (v,b) ∈ truePins k ↔ v < k ∧ b = true := by
  simp [truePins,List.mem_map,Prod.mk.injEq,eq_comm (a := true)]

private theorem prefix_succ (k : Nat) : truePins (k+1) = truePins k ++ [(k,true)] := by
  simp [truePins,List.range_succ]

private theorem restrict_append (f : CNF Nat) (p q : Clause Nat) :
    f.restrictList (p ++ q) = (f.restrictList p).restrictList q := by
  simp only [CNF.restrictList,List.foldl_append]

private theorem row_after_positive_pins {f : CNF Nat} {r : Clause Nat} (hr : r ∈ f)
    (names : List Nat) (safe : ∀ x ∈ names,(x,true) ∉ r) :
    (r.filter fun l => !(names.contains l.1 && !l.2)) ∈ f.restrictList (names.map fun x => (x,true)) := by
  induction names generalizing f r with
  | nil => simpa using hr
  | cons x xs ih =>
    let residual := r.filter (fun l => decide (l ≠ (x,false)))
    have present : residual ∈ f.restrict x true := CNF.mem_restrict.mpr ⟨r,hr,safe x (by simp),rfl⟩
    have remain := ih present (fun y hy inRow => safe y (List.mem_cons_of_mem _ hy) (List.mem_filter.mp inRow).1)
    rw [List.map_cons,CNF.restrictList_cons]
    convert remain using 1
    simp only [residual,List.filter_filter]
    apply List.filter_congr
    rintro ⟨v,b⟩ _
    by_cases same : v = x <;> cases b <;> simp [same,Ne.symm]

private theorem unit_at_step {n i : Nat} (hi : i < n+3) :
    [(i+3,true)] ∈ (base n).restrictList (truePins (i+3)) := by
  have witness := row_after_positive_pins (step_mem hi (fun _ => true)) (List.range (i+3))
    (by intro x hx; simp only [List.mem_range] at hx; simp [step]; omega)
  simpa [truePins,base,step,decide_eq_true (show i < i+3 by omega),decide_eq_true (show i+1 < i+3 by omega)] using witness

private theorem empty_at_end (n : Nat) : [] ∈ (base n).restrictList (truePins (n+6)) := by
  have witness := row_after_positive_pins (terminal_mem n (fun _ => true)) (List.range (n+6))
    (by intro x _; simp [terminal])
  simpa [truePins,base,terminal,decide_eq_true (show n < n+6 by omega),
    decide_eq_true (show n+4 < n+6 by omega),decide_eq_true (show n+5 < n+6 by omega)] using witness

/-- A unit refutation with its number of propagation steps recorded. -/
inductive UnitPath : Nat → CNF Nat → Prop
  | empty {f} : [] ∈ f → UnitPath 0 f
  | unit {f k} (l : Literal Nat) : [l] ∈ f → UnitPath k (f.restrict l.1 l.2) → UnitPath (k+1) f

theorem UnitPath.toTrace {k : Nat} {f : CNF Nat} (h : UnitPath k f) : Probe.Trace 0 f := by
  induction h with
  | empty found => exact .empty found
  | unit l found _ ih => exact .unit l found ih

theorem UnitPath.mono {k : Nat} {f g : CNF Nat} (h : UnitPath k f) (sub : f ⊆ g) : UnitPath k g := by
  induction h generalizing g with
  | empty found => exact .empty (sub found)
  | unit l found _ ih => exact .unit l (sub found) (ih (Probe.restrict_mono sub _ _))

private theorem row_origin {f : CNF Nat} {p q : Clause Nat} (found : q ∈ f.restrictList p) :
    ∃ r ∈ f, ∀ g : CNF Nat,r ∈ g → q ∈ g.restrictList p := by
  induction p generalizing f with
  | nil => exact ⟨q,found,fun _ h => h⟩
  | cons l tail ih =>
    obtain ⟨mid,hm,replay⟩ := ih (f := f.restrict l.1 l.2) found
    obtain ⟨r,hr,off,same⟩ := CNF.mem_restrict.mp hm
    exact ⟨r,hr,fun g hg => replay (g.restrict l.1 l.2) (CNF.mem_restrict.mpr ⟨r,hg,off,same⟩)⟩

theorem UnitPath.sources {k : Nat} {g : CNF Nat} (h : UnitPath k g) (f : CNF Nat) (p : Clause Nat)
    (eq : g = f.restrictList p) : ∃ rows : CNF Nat, rows ⊆ f ∧ rows.length ≤ k+1 ∧ UnitPath k (rows.restrictList p) := by
  induction h generalizing f p with
  | empty found =>
    obtain ⟨r,hr,replay⟩ := row_origin (eq ▸ found)
    exact ⟨[r],fun _ h => (List.mem_singleton.mp h).symm ▸ hr,by simp,.empty (replay _ (by simp))⟩
  | @unit g k l found _ ih =>
    obtain ⟨r,hr,replay⟩ := row_origin (eq ▸ found)
    have next : g.restrict l.1 l.2 = f.restrictList (p ++ [l]) := by rw [eq,restrict_append]; rfl
    obtain ⟨rows,sub,size,path⟩ := ih f (p ++ [l]) next
    have extra : rows ⊆ r :: rows := fun _ h => List.mem_cons_of_mem _ h
    have after : UnitPath k (CNF.restrictList (r :: rows) (p ++ [l])) :=
      path.mono (restrictList_mono extra _)
    rw [restrict_append] at after
    refine ⟨r :: rows,?_,by simpa using size,.unit l (replay _ (by simp)) after⟩
    intro s hs
    rcases List.mem_cons.mp hs with rfl | hs
    · exact hr
    · exact sub hs

private theorem trace_at {n i : Nat} (hi : i ≤ n+3) :
    UnitPath (n+3-i) ((base n).restrictList (truePins (i+3))) := by
  induction fuel : (n+3-i) using Nat.strong_induction_on generalizing i with
  | ind k ih =>
    by_cases last : i = n+3
    · subst i
      rw [← fuel,Nat.sub_self]
      exact .empty (empty_at_end n)
    · have next : UnitPath (n+3-(i+1)) ((base n).restrictList (truePins ((i+1)+3))) :=
        ih (n+3-(i+1)) (by omega) (by omega) rfl
      have same : (i+1)+3 = (i+3)+1 := by omega
      rw [same,prefix_succ,restrict_append] at next
      rw [← fuel,show n+3-i = (n+3-(i+1))+1 by omega]
      apply UnitPath.unit (i+3,true) (unit_at_step (by omega))
      exact next

theorem base_unit_path (n : Nat) : UnitPath (n+3) ((base n).restrictList pins) :=
  trace_at (i := 0) (by omega)

theorem base_refutes (n : Nat) : Probe.scan 0 ((base n).restrictList pins) = true :=
  Probe.trace_scan 0 _ (base_unit_path n).toTrace

private theorem step_eval (a : Nat → Bool) (i : Nat) (b : Bool) : (step i b).eval a = true ↔
    a i = false ∨ a (i+1) = false ∨ a (i+3) = b := by
  simp [step,Clause.eval_cons,Literal.eval,Bool.or_eq_true]

private theorem terminal_eval (a : Nat → Bool) (n : Nat) (b : Bool) : (terminal n b).eval a = true ↔
    a n = false ∨ a (n+4) = false ∨ a (n+5) = !b := by
  simp [terminal,Clause.eval_cons,Literal.eval,Bool.or_eq_true]

/-- On removing step `k`, leave its output and the later names of its parity false. -/
def cutModel (k v : Nat) : Bool := decide (¬ (k+3 ≤ v ∧ v % 2 = (k+3) % 2))

private theorem cut_false {k v : Nat} : cutModel k v = false ↔ k+3 ≤ v ∧ v % 2 = (k+3) % 2 := by
  simp [cutModel]

private theorem cut_pins (k : Nat) : ∀ l ∈ pins, cutModel k l.1 = l.2 := by
  rintro ⟨v,b⟩ hp
  obtain ⟨short,rfl⟩ := prefix_mem.mp hp
  exact Bool.eq_true_of_not_eq_false (fun no => by have := cut_false.mp no; omega)

private theorem all_true_pins : ∀ l ∈ pins, (true : Bool) = l.2 := by
  rintro ⟨v,b⟩ hp
  exact (prefix_mem.mp hp).2.symm

private theorem cut_keeps_step {i k : Nat} (other : i ≠ k) : (step i true).eval (cutModel k) = true := by
  apply (step_eval ..).mpr
  by_cases on : cutModel k (i+3) = false
  · have expired := cut_false.mp on
    right; left
    exact cut_false.mpr ⟨by omega,by omega⟩
  · exact .inr (.inr (Bool.eq_true_of_not_eq_false on))

private theorem cut_keeps_terminal {n k : Nat} (hk : k < n+3) :
    (terminal n true).eval (cutModel k) = true := by
  apply (terminal_eval ..).mpr
  right
  by_cases high : (n+5) % 2 = (k+3) % 2
  · exact .inr (cut_false.mpr ⟨by omega,high⟩)
  · exact .inl (cut_false.mpr ⟨by omega,by omega⟩)

private theorem delete_step_sat {n k : Nat} (hk : k < n+3) {g : CNF Nat} (sub : g ⊆ base n)
    (missing : step k true ∉ g) : (g.restrictList pins).Satisfiable := by
  apply (CNF.satisfiable_restrictList_iff g (assign := pins) (by decide)).mpr
  refine ⟨cutModel k,cut_pins k,(CNF.eval_eq_true_iff ..).mpr ?_⟩
  intro r used
  rcases mem_formula (sub used) with ⟨i,_,rfl⟩ | rfl
  · exact cut_keeps_step (fun eq => missing (eq ▸ used))
  · exact cut_keeps_terminal hk

private theorem delete_terminal_sat {n : Nat} {g : CNF Nat} (sub : g ⊆ base n)
    (missing : terminal n true ∉ g) : (g.restrictList pins).Satisfiable := by
  apply (CNF.satisfiable_restrictList_iff g (assign := pins) (by decide)).mpr
  refine ⟨fun _ => true,all_true_pins,(CNF.eval_eq_true_iff ..).mpr ?_⟩
  intro r used
  rcases mem_formula (sub used) with ⟨i,_,rfl⟩ | rfl
  · exact (step_eval ..).mpr (.inr (.inr rfl))
  · exact (missing used).elim

theorem missing_row_satisfiable {n : Nat} {g : CNF Nat} (sub : g ⊆ base n) {r : Clause Nat}
    (present : r ∈ base n) (missing : r ∉ g) : (g.restrictList pins).Satisfiable := by
  rcases mem_formula present with ⟨i,hi,rfl⟩ | rfl
  · exact delete_step_sat hi sub missing
  · exact delete_terminal_sat sub missing

theorem refutation_needs_every_row {n : Nat} {g : CNF Nat} (sub : g ⊆ base n)
    (noModel : ¬ (g.restrictList pins).Satisfiable) : base n ⊆ g := by
  classical
  intro r used
  exact not_not.mp (fun missing => noModel (missing_row_satisfiable sub used missing))

theorem flipped_satisfiable {n k : Nat} (hk : k < n+4) :
    ((formula n (flipAt k)).restrictList pins).Satisfiable := by
  apply (CNF.satisfiable_restrictList_iff _ (assign := pins) (by decide)).mpr
  by_cases stepCase : k < n+3
  · refine ⟨cutModel k,cut_pins k,(CNF.eval_eq_true_iff ..).mpr ?_⟩
    intro r used
    rcases mem_formula used with ⟨i,_,rfl⟩ | rfl
    · by_cases same : i = k
      · subst i
        have off : cutModel k (k+3) = false := cut_false.mpr ⟨le_rfl,rfl⟩
        exact (step_eval ..).mpr (.inr (.inr (by simpa [flipAt] using off)))
      · simpa [flipAt,same] using cut_keeps_step same
    · have other : n+3 ≠ k := by omega
      simpa [flipAt,other] using cut_keeps_terminal stepCase
  · have last : k = n+3 := by omega
    subst k
    refine ⟨fun _ => true,all_true_pins,(CNF.eval_eq_true_iff ..).mpr ?_⟩
    intro r used
    rcases mem_formula used with ⟨i,hi,rfl⟩ | rfl
    · exact (step_eval ..).mpr (.inr (.inr (by simp [flipAt,ne_of_lt hi])))
    · exact (terminal_eval ..).mpr (.inr (.inr (by simp [flipAt])))

theorem flipped_no_refutation {n k : Nat} (hk : k < n+4) :
    Probe.scan 0 ((formula n (flipAt k)).restrictList pins) = false :=
  Bool.eq_false_iff.mpr (fun hit => Probe.scan_sound hit (flipped_satisfiable hk))

theorem formula_nodup (n : Nat) (bits : Nat → Bool) : (formula n bits).Nodup := by
  apply List.nodup_append.mpr
  refine ⟨List.nodup_range.map ?_,by simp,?_⟩
  · intro i j same
    exact congrArg (fun r : Clause Nat => (r.headD (0,false)).1) same
  · intro r hr s hs same
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hr
    have endRow : step i (bits i) = terminal n (bits (n+3)) := same.trans (List.mem_singleton.mp hs)
    have first := congrArg (fun r : Clause Nat => (r[0]?.map Prod.fst)) endRow
    have second := congrArg (fun r : Clause Nat => (r[1]?.map Prod.fst)) endRow
    simp [step,terminal] at first second
    omega

theorem refuting_subformula_size {n : Nat} {g : CNF Nat} (sub : g ⊆ base n)
    (noModel : ¬ (g.restrictList pins).Satisfiable) : n+4 ≤ g.length := by
  have all := refutation_needs_every_row sub noModel
  have subset : (base n).toFinset ⊆ g.toFinset := fun _ h => List.mem_toFinset.mpr (all (List.mem_toFinset.mp h))
  have low := (Finset.card_le_card subset).trans (List.toFinset_card_le g)
  unfold base at low
  rwa [List.toFinset_card_of_nodup (formula_nodup n _),formula_length] at low

theorem propagation_steps_lower {n k : Nat} (path : UnitPath k ((base n).restrictList pins)) : n+3 ≤ k := by
  obtain ⟨rows,sub,size,proof⟩ := path.sources (base n) pins rfl
  have mass := refuting_subformula_size sub proof.toTrace.unsat
  omega

theorem base_satisfiable (n : Nat) : (base n).Satisfiable := by
  refine ⟨fun _ => false,(CNF.eval_eq_true_iff ..).mpr ?_⟩
  intro r hr
  rcases mem_formula hr with ⟨i,_,rfl⟩ | rfl
  · exact (step_eval ..).mpr (.inl rfl)
  · exact (terminal_eval ..).mpr (.inl rfl)

def target : Clause Nat := [(0,false),(1,false),(2,false)]

private theorem seed_scheduled (n : Nat) : [0,1,2] ∈ schedule (base n) := by
  have first : step 0 true ∈ base n := step_mem (by omega) _
  have second : step 1 true ∈ base n := step_mem (by omega) _
  have nearbyTwo : 2 ∈ nearby (HornPair.adjacency (base n)) (step 0 true) := by
    exact nearby_iff.mpr ⟨1,by decide,step 1 true,second,by decide,by decide⟩
  have rawTriple := raw_iff.mpr ⟨step 0 true,first,0,by decide,1,by decide,2,nearbyTwo,rfl⟩
  exact List.mem_dedup.mpr (List.mem_map.mpr ⟨[0,1,2],List.mem_filter.mpr ⟨rawTriple,rfl⟩,rfl⟩)

theorem target_fresh (n : Nat) : target ∈ fresh (base n) := by
  have seed := seed_scheduled n
  have selected : pins ∈ assignments [0,1,2] := by decide
  have hit : Probe.scan 0 ((focus (base n,[0,1,2])).restrictList pins) = true :=
    (scan_focus_eq _ _ (assignments_seeded rfl _ selected)).trans (base_refutes n)
  have emit : target ∈ learn (base n) := List.mem_dedup.mpr (List.mem_flatMap.mpr
    ⟨[0,1,2],seed,List.mem_map.mpr ⟨pins,List.mem_filter.mpr ⟨selected,hit⟩,rfl⟩⟩)
  refine List.mem_filter.mpr ⟨emit,?_⟩
  have off : ((base n).any fun r => WidthThreeProjection.subsumes (r,target)) = false := by
    apply Bool.eq_false_iff.mpr
    intro contained
    obtain ⟨r,hr,inside⟩ := List.any_eq_true.mp contained
    have sub := WidthThreeProjection.subsumes_exact.mp inside
    rcases mem_formula hr with ⟨i,_,rfl⟩ | rfl
    · have bad := sub (show (i+3,true) ∈ step i true by simp [step])
      simp [target] at bad
    · have bad := sub (show (n+5,false) ∈ terminal n true by simp [terminal])
      simp [target] at bad
  simp only [off,Bool.not_false]

private theorem close_range (n : Nat) (bits : Nat → Bool) {v : Nat} (hv : v < n+6) :
    v ∈ close (formula n bits,[0,1,2]) := by
  let closedNames := close (formula n bits,[0,1,2])
  have closed : Closed (formula n bits) closedNames := close_closed (formula n bits,[0,1,2])
  have seeded (x : Nat) (hx : x < 3) : x ∈ closedNames := by
    apply close_keeps (formula n bits,[0,1,2])
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    omega
  induction v using Nat.strong_induction_on with
  | ind v ih =>
    by_cases small : v < 3
    · exact seeded v small
    · let i := v-3
      have idx : i < n+3 := by omega
      have x : i ∈ closedNames := ih i (by omega) (by omega)
      have y : i+1 ∈ closedNames := ih (i+1) (by omega) (by omega)
      by_contra absent
      have notThird : i+3 ∉ closedNames := by rwa [show i+3 = v by omega]
      have off : missing closedNames (step i (bits i)) = [i+3] := by
        simp [missing,step,x,y,notThird]
      have empty := closed _ (step_mem idx bits) (by simp [off])
      rw [off] at empty
      simp at empty

theorem focus_all (n : Nat) (bits : Nat → Bool) : focus (formula n bits,[0,1,2]) = formula n bits := by
  apply List.filter_eq_self.mpr
  intro r hr
  apply List.all_eq_true.mpr
  intro l hl
  apply List.contains_iff_mem.mpr
  apply close_range
  rcases mem_formula hr with ⟨i,hi,rfl⟩ | rfl
  · simp only [step,List.mem_cons,List.not_mem_nil,or_false] at hl
    rcases hl with rfl | rfl | rfl <;> dsimp <;> omega
  · simp only [terminal,List.mem_cons,List.not_mem_nil,or_false] at hl
    rcases hl with rfl | rfl | rfl <;> dsimp <;> omega

open CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Ports.Wide

/-- A query returns whether the distinguished literal in the given row was flipped. -/
def rowSigns {n : Nat} (flags : Fin (n+4) → Bool) (i : Nat) : Bool :=
  if h : i < n+4 then !(flags ⟨i,h⟩) else true

private theorem rowSigns_zero (n : Nat) : rowSigns (n := n) Probes.zero = fun _ => true := by
  funext i
  by_cases h : i < n+4 <;> simp [rowSigns,h,Probes.zero]

private theorem rowSigns_single {n : Nat} (j : Fin (n+4)) : rowSigns (n := n) (Probes.single j) = flipAt j.val := by
  funext i
  by_cases h : i < n+4
  · by_cases equal : i = j.val
    · simp [rowSigns,Probes.single,flipAt,equal]
    · have index : (⟨i,h⟩ : Fin (n+4)) ≠ j := fun same => equal (congrArg Fin.val same)
      simp [rowSigns,h,Probes.single,flipAt,equal,index]
  · have other : i ≠ j.val := fun same => h (same.symm ▸ j.isLt)
    simp [rowSigns,h,flipAt,other]

theorem sign_queries_lower {n : Nat} (tree : Probes.Tree (Fin (n+4)))
    (correct : ∀ flags, (flags = Probes.zero ∨ ∃ j, flags = Probes.single j) →
      (Probes.run flags tree = true ↔ ((formula n (rowSigns (n := n) flags)).restrictList pins).Satisfiable)) :
    n+4 ≤ (Probes.trace Probes.zero tree).length := by
  have baseAnswer : Probes.run Probes.zero tree = false := by
    apply Bool.eq_false_iff.mpr
    intro yes
    have model := (correct _ (.inl rfl)).mp yes
    rw [rowSigns_zero] at model
    exact Probe.scan_sound (base_refutes n) model
  have flipAnswer (j : Fin (n+4)) : Probes.run (Probes.single j) tree = true := by
    apply (correct _ (.inr ⟨j,rfl⟩)).mpr
    rw [rowSigns_single]
    exact flipped_satisfiable j.isLt
  simpa only [Fintype.card_fin] using Probes.query_lower tree baseAnswer flipAnswer

theorem sign_queries_tight (n : Nat) : ∃ tree : Probes.Tree (Fin (n+4)),
    Probes.run Probes.zero tree = false ∧ (∀ j,Probes.run (Probes.single j) tree = true) ∧
    (Probes.trace Probes.zero tree).length = n+4 := by
  let indices := (Finset.univ : Finset (Fin (n+4))).toList
  refine ⟨Probes.scan indices,?_,?_,?_⟩
  · apply Bool.eq_false_iff.mpr
    intro hit
    obtain ⟨j,_,on⟩ := (Probes.scan_exact ..).mp hit
    simp [Probes.zero] at on
  · intro j
    exact (Probes.scan_exact ..).mpr ⟨j,by simp [indices],by simp [Probes.single]⟩
  · rw [Probes.scan_zero_trace]
    simp [indices]

end CanonicalResidual.Probe.SupportClosure.LinearSeeds.UnboundedCore
