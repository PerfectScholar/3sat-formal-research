import ResidualBinaryTorsoTwoCutNative

/-! Accumulate the four-valued table without querying a component for a phase
that already has an exact rejection. -/
namespace CanonicalResidual.BinaryTorsoPath.TwoCut.Early

open Cslib.Logic.PL Cslib.Complexity
open TwoTerminal (bits)
open CanonicalResidual.ProjectionWidth.HullSplit (meet)
open CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.Separator (either)

def both (a b : Option Bool) : Option Bool :=
  if a == some false || b == some false then some false
  else if a == some true && b == some true then some true else none

def lane (state : Option Bool) (ask : Unit → Option Bool) : Option Bool :=
  if state == some false then some false else both state (ask ())

def advance {A : Type} (ask : A → Bits → Option Bool) (p : Profile) (arm : A) : Profile :=
  tabulate fun b => lane (valueAt b p) (fun _ => ask arm b)

def start (test : Bits → Bool) : Profile := tabulate fun b => some (test b)

def fold {A : Type} (test : Bits → Bool) (ask : A → Bits → Option Bool) (xs : List A) : Profile :=
  xs.foldl (advance ask) (start test)

def phase (p : Pins) (f : CNF Nat) (b : Bits) : Option Bool :=
  Articulation.Contraction.Sweep.solve (withBits (f,p) b)

def prepare (q : Query) : CNF Nat × List (CNF Nat) := (guard q,arms q)

def finish (p : Pins) (prepared : CNF Nat × List (CNF Nat)) : Profile :=
  fold (fun b => prepared.1.eval (assignment p b)) (phase p) prepared.2

def inspect (q : Query) : Profile := finish q.2 (prepare q)

def tryPins (q : Query) : Option Bool :=
  if q.2.1 == q.2.2 then none else
    let p := inspect q
    either (bits.map fun b => valueAt b p)

def attempt (f : CNF Nat) : Option Bool :=
  (candidates f).findSome? (fun p => tryPins (f,p))

theorem both_false_left (b : Option Bool) : both (some false) b = some false := rfl

theorem both_false_right (b : Option Bool) : both b (some false) = some false := by
  cases b with
  | none => rfl
  | some b => cases b <;> rfl

theorem both_true_left (b : Option Bool) : both (some true) b = b := by
  cases b with
  | none => rfl
  | some b => cases b <;> rfl

theorem both_assoc (a b c : Option Bool) : both (both a b) c = both a (both b c) := by
  rcases a with _ | (_ | _) <;> rcases b with _ | (_ | _) <;>
    rcases c with _ | (_ | _) <;> rfl

theorem lane_exact (a : Option Bool) (ask : Unit → Option Bool) :
    lane a ask = both a (ask ()) := by
  unfold lane
  split
  · rename_i h
    have eq : a = some false := beq_iff_eq.mp h
    rw [eq,both_false_left]
  · rfl

private theorem not_all_true {r : List (Option Bool)} (no : r.contains (some false) = true) :
    r.all (· == some true) ≠ true := by
  intro yes
  have wrong := beq_iff_eq.mp (List.all_eq_true.mp yes _ (List.contains_iff_mem.mp no))
  cases wrong

theorem meet_cons (x : Option Bool) (r : List (Option Bool)) : meet (x :: r) = both x (meet r) := by
  cases no : r.contains (some false)
  · have absent : some false ∉ r := fun h => Bool.noConfusion (no.symm.trans (List.contains_iff_mem.mpr h))
    cases yes : r.all (· == some true) <;>
      rcases x with _ | (_ | _) <;> simp [meet,both,absent,yes]
  · have member := List.contains_iff_mem.mp no
    rcases x with _ | (_ | _) <;> simp [meet,both,member]

theorem fold_both (state : Option Bool) (xs : List (Option Bool)) :
    xs.foldl both state = both state (meet xs) := by
  induction xs generalizing state with
  | nil => cases state with
    | none => rfl
    | some b => cases b <;> rfl
  | cons x xs ih =>
    rw [List.foldl_cons,ih,both_assoc,meet_cons]

theorem advance_at {A : Type} (ask : A → Bits → Option Bool) (p : Profile) (x : A) (b : Bits) :
    valueAt b (advance ask p x) = both (valueAt b p) (ask x b) := by
  simp [advance,lane_exact]

private theorem fold_at {A : Type} (ask : A → Bits → Option Bool) (xs : List A)
    (state : Profile) (b : Bits) :
    valueAt b (xs.foldl (advance ask) state) = (xs.map (fun x => ask x b)).foldl both (valueAt b state) := by
  induction xs generalizing state with
  | nil => rfl
  | cons x xs ih => rw [List.foldl_cons,List.map_cons,List.foldl_cons,ih,advance_at]

theorem fold_exact {A : Type} (test : Bits → Bool) (ask : A → Bits → Option Bool) (xs : List A) (b : Bits) :
    valueAt b (fold test ask xs) =
      if test b then meet (xs.map fun x => ask x b) else some false := by
  rw [fold,fold_at,fold_both,start,value_tabulate]
  cases test b <;> simp [both_true_left,both_false_left]

theorem inspect_eq (q : Query) : inspect q = TwoCut.inspect q := by
  have point (b : Bits) : valueAt b (inspect q) = valueAt b (TwoCut.inspect q) := by
    rw [inspect,finish,fold_exact,TwoCut.inspect,TwoCut.finish,value_tabulate]
    simp only [checkAt,prepare,TwoCut.prepare,List.map_map,Function.comp_def,phase,localProfile,value_tabulate]
    rfl
  have eq (p r : Profile) (h : ∀ b, valueAt b p = valueAt b r) : p = r := by
    refine Prod.ext (Prod.ext (h (false,false)) (h (false,true)))
      (Prod.ext (h (true,false)) (h (true,true)))
  exact eq _ _ point

theorem tryPins_eq (q : Query) : tryPins q = TwoCut.tryPins q := by
  simp [tryPins,TwoCut.tryPins,inspect_eq]

theorem attempt_eq (f : CNF Nat) : attempt f = TwoCut.attempt f := by
  simp [attempt,TwoCut.attempt,tryPins_eq]

theorem attempt_exact {f : CNF Nat} {b : Bool} (h : attempt f = some b) : b = true ↔ f.Satisfiable :=
  TwoCut.attempt_exact ((attempt_eq f).symm.trans h)

def active (p : Profile) : Nat :=
  (bits.filter fun b => valueAt b p != some false).length

def laneCalls {A : Type} (ask : A → Option Bool) (xs : List A) : Nat :=
  match xs with
  | [] => 0
  | x :: rest => 1 + if ask x == some false then 0 else laneCalls ask rest

def count {A : Type} (test : Bits → Bool) (ask : A → Bits → Option Bool) (xs : List A) : Profile × Nat :=
  xs.foldl (fun s arm => (advance ask s.1 arm,s.2 + active s.1)) (start test,0)

theorem count_fst {A : Type} (test : Bits → Bool) (ask : A → Bits → Option Bool) (xs : List A) :
    (count test ask xs).1 = fold test ask xs := by
  have project (s : Profile × Nat) :
      (xs.foldl (fun s arm => (advance ask s.1 arm,s.2 + active s.1)) s).1 =
        xs.foldl (advance ask) s.1 := by
    induction xs generalizing s with
    | nil => rfl
    | cons x xs ih => rw [List.foldl_cons,List.foldl_cons,ih]
  exact project _

theorem active_le (p : Profile) : active p ≤ 4 :=
  (List.length_filter_le ..).trans (by decide)

theorem count_upper {A : Type} (test : Bits → Bool) (ask : A → Bits → Option Bool) (xs : List A) :
    (count test ask xs).2 ≤ 4*xs.length := by
  have bound (s : Profile × Nat) :
      (xs.foldl (fun s arm => (advance ask s.1 arm,s.2 + active s.1)) s).2 ≤ s.2 + 4*xs.length := by
    induction xs generalizing s with
    | nil => simp
    | cons x xs ih =>
      rw [List.foldl_cons]
      have prev := ih (advance ask s.1 x,s.2 + active s.1)
      have one := active_le s.1
      simp only [List.length_cons] at *
      omega
  simpa only [count,Nat.zero_add] using bound (start test,0)

theorem laneCalls_le {A : Type} (ask : A → Option Bool) (xs : List A) :
    laneCalls ask xs ≤ xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [laneCalls,List.length_cons]
    split <;> omega

theorem active_sum (p : Profile) :
    active p = (bits.map (fun b => if valueAt b p = some false then 0 else 1)).sum := by
  have calcLength (bs : List Bits) :
      (bs.filter fun b => valueAt b p != some false).length =
        (bs.map (fun b => if valueAt b p = some false then 0 else 1)).sum := by
    induction bs with
    | nil => rfl
    | cons b bs ih =>
      by_cases h : valueAt b p = some false <;>
        simp [h,ih,Nat.add_comm]
  exact calcLength bits

private theorem both_false_iff (a b : Option Bool) :
    both a b = some false ↔ a = some false ∨ b = some false := by
  rcases a with _ | (_ | _) <;> rcases b with _ | (_ | _) <;> decide

private theorem sum_add {A : Type} (xs : List A) (g h : A → Nat) :
    (xs.map g).sum + (xs.map h).sum = (xs.map (fun x => g x + h x)).sum := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    simp only [List.map_cons,List.sum_cons]
    omega

theorem count_exact {A : Type} (test : Bits → Bool) (ask : A → Bits → Option Bool) (xs : List A) :
    (count test ask xs).2 =
      (bits.map fun b => if test b then laneCalls (fun x => ask x b) xs else 0).sum := by
  let tick := fun (s : Profile × Nat) arm => (advance ask s.1 arm,s.2 + active s.1)
  have sumStep (xs : List A) (s : Profile × Nat) :
      (xs.foldl tick s).2 = s.2 +
        (bits.map fun b => if valueAt b s.1 = some false then 0 else laneCalls (fun x => ask x b) xs).sum := by
    induction xs generalizing s with
    | nil => simp [laneCalls,TwoTerminal.bits]
    | cons x xs ih =>
      rw [List.foldl_cons,ih]
      dsimp only [tick]
      rw [active_sum,Nat.add_assoc,sum_add]
      apply congrArg (fun n : Nat => s.2 + n)
      apply congrArg List.sum
      apply List.map_congr_left
      intro b _
      rw [advance_at]
      by_cases h : valueAt b s.1 = some false
      · simp [h,both_false_left]
      · by_cases r : ask x b = some false
        · simp [h,r,laneCalls,both_false_right]
        · have next : both (valueAt b s.1) (ask x b) ≠ some false :=
            fun h' => ((both_false_iff ..).mp h').elim h r
          simp [h,r,laneCalls,next]
  have eq := sumStep xs (start test,0)
  rw [count,eq]
  simp only [Nat.zero_add]
  congr 1
  apply List.map_congr_left
  intro b _
  cases t : test b <;> simp [start,value_tabulate,t]

def inspectCount (q : Query) : Profile × Nat :=
  let raw := prepare q
  count (fun b => raw.1.eval (assignment q.2 b)) (phase q.2) raw.2

theorem inspectCount_exact (q : Query) : (inspectCount q).1 = TwoCut.inspect q :=
  (count_fst ..).trans (inspect_eq q)

theorem inspectCount_bound (q : Query) : (inspectCount q).2 ≤ 4*(arms q).length :=
  count_upper ..

end CanonicalResidual.BinaryTorsoPath.TwoCut.Early
