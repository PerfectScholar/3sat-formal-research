import ResidualLinearTwoPinPathSummary

namespace CanonicalResidual.LinearTwoPinMinimum.PathSummary

open Cslib.Logic.PL
open BinaryTorsoPath (admits)

abbrev Link := Nat × Pair

def points (start : Nat) (links : List Link) : List Nat := start :: links.map Prod.fst

def finish (start : Nat) (links : List Link) : Nat := links.foldl (fun _ link => link.1) start

def row (left right : Nat) (blocked : Pair) : Clause Nat := [(left,!blocked.1),(right,!blocked.2)]

def formula (start : Nat) : List Link → CNF Nat
  | [] => []
  | link :: rest => row start link.1 link.2 :: formula link.1 rest

def blocked (links : List Link) : Option Pair :=
  match links with
  | [] => none
  | first :: rest => compress first.2 (rest.map Prod.snd)

def Related (links : List Link) (a b : Bool) : Prop :=
  if links.isEmpty then a = b else Permits (blocked links) a b

theorem row_exact (start stop : Nat) (p : Pair) (a : Nat → Bool) :
    (row start stop p).eval a = true ↔ Permits (some p) (a start) (a stop) := by
  obtain ⟨p,q⟩ := p
  simp only [row,Clause.eval_cons,Literal.eval]
  change ((a start == !p) || ((a stop == !q) || false)) = true ↔ Permits (some (p,q)) (a start) (a stop)
  generalize a start = x
  generalize a stop = y
  cases p <;> cases q <;> cases x <;> cases y <;> decide

theorem related_cons (link : Link) (rest : List Link) (a b : Bool) :
    Related (link :: rest) a b ↔ ∃ x, Permits (some link.2) a x ∧ Related rest x b := by
  cases rest with
  | nil => simp [Related,blocked,compress]
  | cons next tail =>
      simp only [Related,List.isEmpty_cons,Bool.false_eq_true,ite_false,blocked,List.map_cons,compress_cons]
      exact prepend_exact _ _ _ _

theorem finish_mem (start : Nat) (links : List Link) : finish start links ∈ points start links := by
  induction links generalizing start with
  | nil => exact List.mem_cons_self
  | cons link rest ih => exact List.mem_cons_of_mem start (ih link.1)

theorem formula_vars {start : Nat} {links : List Link} : (formula start links).vars ⊆ points start links := by
  induction links generalizing start with
  | nil => exact fun _ used => (List.not_mem_nil used).elim
  | cons link rest ih =>
    intro v used
    obtain ⟨r,hr,sign,lit⟩ := CNF.mem_vars.mp used
    change r ∈ row start link.1 link.2 :: formula link.1 rest at hr
    rcases List.mem_cons.mp hr with same | after
    · subst r
      simp only [row,List.mem_cons,List.not_mem_nil,or_false] at lit
      rcases lit with e | e
      · exact List.mem_cons.mpr (.inl (congrArg Prod.fst e))
      · exact List.mem_cons_of_mem _ (List.mem_cons.mpr (.inl (congrArg Prod.fst e)))
    · exact List.mem_cons_of_mem _ (ih (CNF.mem_vars.mpr ⟨r,after,sign,lit⟩))

theorem path_exact {start : Nat} {links : List Link} (fresh : (points start links).Nodup) (a b : Bool) :
    Related links a b ↔ admits (formula start links) start (finish start links) a b := by
  induction links generalizing start a with
  | nil =>
    change a = b ↔ admits [] start start a b
    exact ⟨fun eq => ⟨fun _ => a,rfl,rfl,eq⟩,fun ⟨_,_,ha,hb⟩ => ha.symm.trans hb⟩
  | cons link rest ih =>
    change (start :: points link.1 rest).Nodup at fresh
    obtain ⟨absent,distinct⟩ := List.nodup_cons.mp fresh
    have apart : link.1 ≠ start := fun eq => absent (eq ▸ List.mem_cons_self)
    have lastApart : finish link.1 rest ≠ start := fun eq => absent (eq ▸ finish_mem link.1 rest)
    rw [related_cons]
    constructor
    · rintro ⟨x,one,others⟩
      obtain ⟨w,passed,hx,hb⟩ := (ih distinct x).mp others
      let model := Function.update w start a
      have retain : (formula link.1 rest).eval model = (formula link.1 rest).eval w := by
        apply CNF.eval_congr
        intro v used
        have away : v ≠ start := fun eq => absent (eq ▸ formula_vars used)
        simp [model,Function.update_of_ne away]
      have head : (row start link.1 link.2).eval model = true := (row_exact ..).mpr (by
        simpa [model,Function.update_of_ne apart,hx] using one)
      refine ⟨model,?_,by simp [model],?_⟩
      · rw [formula,CNF.eval_cons,head,retain,passed]
        rfl
      · change model (finish link.1 rest) = b
        simpa [model,Function.update_of_ne lastApart] using hb
    · rintro ⟨w,passed,ha,hb⟩
      have all : (row start link.1 link.2).eval w = true ∧ (formula link.1 rest).eval w = true := by
        simpa only [formula,CNF.eval_cons,Bool.and_eq_true] using passed
      refine ⟨w link.1,?_,(ih distinct (w link.1)).mpr ⟨w,all.2,rfl,hb⟩⟩
      simpa only [ha] using (row_exact ..).mp all.1

def ClosedArcs (start : Nat) (left right : List Link) : Prop :=
  left ≠ [] ∧ right ≠ [] ∧ (points start left).Nodup ∧ (points start right).Nodup ∧
    finish start right = finish start left ∧
    ∀ v ∈ points start left, v ∈ points start right → v = start ∨ v = finish start left

def cycle (start : Nat) (left right : List Link) : CNF Nat := formula start left ++ formula start right

theorem cycle_exact {start : Nat} {left right : List Link} (ok : ClosedArcs start left right) (a b : Bool) :
    Both (blocked left) (blocked right) a b ↔ admits (cycle start left right) start (finish start left) a b := by
  obtain ⟨noLeft,noRight,uniqueLeft,uniqueRight,same,inter⟩ := ok
  have leftPath := path_exact uniqueLeft a b
  have rightPath := path_exact uniqueRight a b
  have leftShape : Related left a b = Permits (blocked left) a b := by cases left <;> simp_all [Related]
  have rightShape : Related right a b = Permits (blocked right) a b := by cases right <;> simp_all [Related]
  rw [leftShape] at leftPath
  rw [rightShape,same] at rightPath
  constructor
  · rintro ⟨l,r⟩
    obtain ⟨x,xModel,xStart,xEnd⟩ := leftPath.mp l
    obtain ⟨y,yModel,yStart,yEnd⟩ := rightPath.mp r
    let w (v : Nat) := if v ∈ points start left then x v else y v
    have preserveLeft (v : Nat) (used : v ∈ (formula start left).vars) : w v = x v := by
      simp [w,formula_vars used]
    have preserveRight (v : Nat) (used : v ∈ (formula start right).vars) : w v = y v := by
      by_cases h : v ∈ points start left
      · rcases inter v h (formula_vars used) with rfl | rfl
        · simp [w,h,xStart,yStart]
        · simp [w,h,xEnd,yEnd]
      · simp [w,h]
    refine ⟨w,?_,?_,?_⟩
    · simp only [cycle,CNF.eval_append,CNF.eval_congr preserveLeft,CNF.eval_congr preserveRight,xModel,yModel]
      rfl
    · simpa [w,points] using xStart
    · simpa [w,finish_mem] using xEnd
  · rintro ⟨w,model,ha,hb⟩
    have both : (formula start left).eval w = true ∧ (formula start right).eval w = true := by
      simpa only [cycle,CNF.eval_append,Bool.and_eq_true] using model
    exact ⟨leftPath.mpr ⟨w,both.1,ha,hb⟩,rightPath.mpr ⟨w,both.2,ha,hb⟩⟩

theorem cycle_alias_iff {start : Nat} {left right : List Link} (ok : ClosedArcs start left right) (flip : Bool) :
    (∀ a, (cycle start left right).eval a = true →
      a start = SignedPropagationSubstitution.signedValue (a (finish start left)) flip) ↔
    Excludes (blocked left) (blocked right) (false,!flip) (true,flip) := by
  rw [← both_alias_iff]
  constructor
  · intro relation x y allowed
    obtain ⟨a,model,hx,hy⟩ := (cycle_exact ok x y).mp allowed
    simpa only [hx,hy] using relation a model
  · intro relation a model
    exact relation _ _ ((cycle_exact ok _ _).mpr ⟨a,model,rfl,rfl⟩)

theorem cycle_force_iff {start : Nat} {left right : List Link} (ok : ClosedArcs start left right) (bit : Bool) :
    (∀ a, (cycle start left right).eval a = true → a start = bit) ↔
    Excludes (blocked left) (blocked right) (!bit,false) (!bit,true) := by
  rw [← both_force_left_iff]
  constructor
  · intro forced x y allowed
    obtain ⟨a,model,hx,_⟩ := (cycle_exact ok x y).mp allowed
    exact hx.symm.trans (forced a model)
  · intro forced a model
    exact forced _ _ ((cycle_exact ok _ _).mpr ⟨a,model,rfl,rfl⟩)

end CanonicalResidual.LinearTwoPinMinimum.PathSummary
