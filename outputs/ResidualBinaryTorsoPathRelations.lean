import ResidualBinaryTorsoPairSearch
import ResidualTwoTerminalProjection

/-! Compose exact two-port relations on a chain of signed CNF bags. -/
namespace CanonicalResidual.BinaryTorsoPath

open Cslib.Logic.PL Cslib.Complexity

abbrev Cell := (Nat × Nat × Nat) × CNF Nat
abbrev Table := (Bool × Bool) × (Bool × Bool)
abbrev Plan := Nat × Nat × List Cell

def left (g : Cell) := g.1.1
def mid (g : Cell) := g.1.2.1
def right (g : Cell) := g.1.2.2
def rows (g : Cell) := g.2

def names (first : Nat) (gs : List Cell) : List Nat :=
  first :: gs.flatMap (fun g => [mid g, right g])

def formula (gs : List Cell) : CNF Nat := gs.flatMap rows

def fits (g : Cell) : Bool :=
  (rows g).all fun r => r.all fun l => (l.1 == left g) || (l.1 == mid g) || (l.1 == right g)

def aligned (first last : Nat) (gs : List Cell) : Prop :=
  gs.map left ++ [last] = first :: gs.map right

def Valid (first last : Nat) (gs : List Cell) : Prop :=
  (names first gs).Nodup ∧ aligned first last gs ∧ ∀ g ∈ gs, fits g = true

def assign (g : Cell) (x m y : Bool) (v : Nat) : Bool :=
  if v == left g then x else if v == right g then y else m

def get (t : Table) (x y : Bool) : Bool :=
  let p := if x then t.2 else t.1
  if y then p.2 else p.1

def tabulate (f : Bool → Bool → Bool) : Table :=
  ((f false false,f false true),(f true false,f true true))

def identity : Table := ((true,false),(false,true))

def localTable (g : Cell) : Table :=
  tabulate fun x y => (rows g).eval (assign g x false y) || (rows g).eval (assign g x true y)

def join (a b : Table) : Table :=
  tabulate fun x z => (get a x false && get b false z) || (get a x true && get b true z)

def summary (gs : List Cell) : Table := gs.foldr (fun g t => join (localTable g) t) identity

def nonempty (t : Table) : Bool := t.1.1 || t.1.2 || t.2.1 || t.2.2

def admits (f : CNF Nat) (first last : Nat) (x y : Bool) : Prop :=
  ∃ a : Nat → Bool, f.eval a = true ∧ a first = x ∧ a last = y

theorem localTable_cost_count (g : Cell) :
    localTable g = tabulate (fun x y =>
      (rows g).eval (assign g x false y) || (rows g).eval (assign g x true y)) := rfl

@[simp] theorem table_get (f : Bool → Bool → Bool) (x y : Bool) :
    get (tabulate f) x y = f x y := by cases x <;> cases y <;> rfl

theorem join_exact (a b : Table) (x z : Bool) :
    get (join a b) x z = true ↔ ∃ y : Bool, get a x y = true ∧ get b y z = true := by
  simp only [join,table_get,Bool.or_eq_true,Bool.and_eq_true]
  constructor
  · rintro (h | h)
    · exact ⟨false,h⟩
    · exact ⟨true,h⟩
  · rintro ⟨(_ | _),h⟩
    · exact .inl h
    · exact .inr h

theorem fits_exact {g : Cell} (fit : fits g = true) {v : Nat} (used : v ∈ (rows g).vars) :
    v = left g ∨ v = mid g ∨ v = right g := by
  obtain ⟨r,hr,b,hb⟩ := CNF.mem_vars.mp used
  have good := List.all_eq_true.mp (List.all_eq_true.mp fit r hr) (v,b) hb
  simpa [Bool.or_eq_true,or_assoc] using good

theorem local_exact {g : Cell} (fit : fits g = true)
    (lm : left g ≠ mid g) (lr : left g ≠ right g) (mr : mid g ≠ right g) (x y : Bool) :
    get (localTable g) x y = true ↔ admits (rows g) (left g) (right g) x y := by
  simp only [localTable,table_get,Bool.or_eq_true]
  have assignLeft (m : Bool) : assign g x m y (left g) = x := by simp [assign]
  have assignRight (m : Bool) : assign g x m y (right g) = y := by simp [assign,Ne.symm lr]
  have assignMid (m : Bool) : assign g x m y (mid g) = m := by simp [assign,Ne.symm lm,mr]
  constructor
  · intro h
    obtain ⟨m,hm⟩ : ∃ m : Bool, (rows g).eval (assign g x m y) = true :=
      h.elim (fun h => ⟨false,h⟩) (fun h => ⟨true,h⟩)
    exact ⟨assign g x m y,hm,assignLeft m,assignRight m⟩
  · rintro ⟨a,model,hx,hy⟩
    have agree (v : Nat) (hv : v ∈ (rows g).vars) : assign g x (a (mid g)) y v = a v := by
      rcases fits_exact fit hv with h | h | h
      · simpa only [h,assignLeft] using hx.symm
      · simp only [h,assignMid]
      · simpa only [h,assignRight] using hy.symm
    have hs := (CNF.eval_congr agree).trans model
    cases h : a (mid g)
    · exact .inl (h ▸ hs)
    · exact .inr (h ▸ hs)

theorem valid_cons {first last : Nat} {g : Cell} {gs : List Cell}
    (ok : Valid first last (g :: gs)) :
    left g = first ∧ fits g = true ∧ Valid (right g) last gs ∧
      first ∉ mid g :: names (right g) gs ∧ mid g ∉ names (right g) gs := by
  rcases ok with ⟨distinct,order,fit⟩
  change (first :: mid g :: names (right g) gs).Nodup at distinct
  obtain ⟨hf,hm,ht⟩ := List.nodup_cons.mp distinct |>.imp_right List.nodup_cons.mp
  have alignedParts : left g = first ∧ aligned (right g) last gs := by
    simpa only [aligned,List.map_cons,List.cons_append,List.cons.injEq] using order
  exact ⟨alignedParts.1,fit _ List.mem_cons_self,
    ⟨ht,alignedParts.2,fun g hg => fit g (List.mem_cons_of_mem _ hg)⟩,hf,hm⟩

theorem end_mem {first last : Nat} {gs : List Cell} (align : aligned first last gs) :
    last ∈ names first gs := by
  induction gs generalizing first with
  | nil =>
    have equal : last = first := by simpa [aligned] using align
    simp [names,equal]
  | cons g gs ih =>
    have tail : aligned (right g) last gs :=
      (List.cons.inj (show left g :: (gs.map left ++ [last]) =
        first :: right g :: gs.map right from align)).2
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (ih tail))

theorem vars_mem {first last : Nat} {gs : List Cell} (ok : Valid first last gs)
    {v : Nat} (hv : v ∈ (formula gs).vars) : v ∈ names first gs := by
  induction gs generalizing first with
  | nil =>
    obtain ⟨r,hr,_,_⟩ := CNF.mem_vars.mp hv
    exact (List.not_mem_nil (a := r) hr).elim
  | cons g gs ih =>
    rcases valid_cons ok with ⟨hl,fit,tail,_,_⟩
    obtain ⟨r,hr,b,hb⟩ := CNF.mem_vars.mp hv
    change r ∈ rows g ++ formula gs at hr
    change v ∈ first :: mid g :: names (right g) gs
    rcases List.mem_append.mp hr with h | h
    · rcases fits_exact fit (CNF.mem_vars.mpr ⟨r,h,b,hb⟩) with e | e | e
      · exact List.mem_cons.mpr (.inl (e.trans hl))
      · exact List.mem_cons_of_mem _ (List.mem_cons.mpr (.inl e))
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons.mpr (.inl e)))
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (ih tail (CNF.mem_vars.mpr ⟨r,h,b,hb⟩)))

theorem summary_exact {first last : Nat} {gs : List Cell} (ok : Valid first last gs) (x y : Bool) :
    get (summary gs) x y = true ↔ admits (formula gs) first last x y := by
  induction gs generalizing first x with
  | nil =>
    have e : last = first := by simpa [aligned] using ok.2.1
    subst first
    cases x <;> cases y <;> simp [summary,identity,get,admits,formula]
    · exact ⟨fun _ => false,rfl⟩
    · exact ⟨fun _ => true,rfl⟩
  | cons g gs ih =>
    rcases valid_cons ok with ⟨hl,fit,tail,awayFirst,awayMid⟩
    have noFirst : first ∉ names (right g) gs := fun h => awayFirst (List.mem_cons_of_mem _ h)
    have rightMem : right g ∈ names (right g) gs := List.mem_cons_self
    have lm : left g ≠ mid g := fun e => awayFirst (List.mem_cons.mpr (.inl (hl.symm.trans e)))
    have lr : left g ≠ right g := fun e => noFirst (hl.symm.trans e ▸ rightMem)
    have mr : mid g ≠ right g := fun e => awayMid (e ▸ rightMem)
    change get (join (localTable g) (summary gs)) x y = true ↔
      admits (rows g ++ formula gs) first last x y
    rw [join_exact]
    constructor
    · rintro ⟨p,hhead,htail⟩
      obtain ⟨a,ma,ax,ap⟩ := (local_exact fit lm lr mr _ _).mp hhead
      obtain ⟨b,mb,bp,byLast⟩ := (ih tail p).mp htail
      let w (v : Nat) := if v ∈ names (right g) gs then b v else a v
      have keepHead (v : Nat) (hv : v ∈ (rows g).vars) : w v = a v := by
        rcases fits_exact fit hv with e | e | e
        · simp [w,e,hl,noFirst]
        · simp [w,e,awayMid]
        · simp [w,e,rightMem,bp,ap]
      have keepTail (v : Nat) (hv : v ∈ (formula gs).vars) : w v = b v := by
        simp [w,vars_mem tail hv]
      refine ⟨w,?_,?_,?_⟩
      · rw [CNF.eval_append,Bool.and_eq_true,CNF.eval_congr keepHead,CNF.eval_congr keepTail]
        exact ⟨ma,mb⟩
      · simpa [w,noFirst,hl] using ax
      · simpa [w,end_mem tail.2.1] using byLast
    · rintro ⟨a,model,hx,hy⟩
      rw [CNF.eval_append,Bool.and_eq_true] at model
      refine ⟨a (right g),(local_exact fit lm lr mr _ _).mpr ⟨a,model.1,hl.symm ▸ hx,rfl⟩,
        (ih tail _).mpr ⟨a,model.2,rfl,hy⟩⟩

theorem nonempty_exact (t : Table) :
    nonempty t = true ↔ ∃ x y : Bool, get t x y = true := by
  simp only [nonempty,Bool.or_eq_true,or_assoc]
  constructor
  · rintro (h | h | h | h)
    · exact ⟨false,false,h⟩
    · exact ⟨false,true,h⟩
    · exact ⟨true,false,h⟩
    · exact ⟨true,true,h⟩
  · rintro ⟨(_ | _),(_ | _),h⟩
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr h))

theorem summary_decides {first last : Nat} {gs : List Cell} (ok : Valid first last gs) :
    nonempty (summary gs) = true ↔ (formula gs).Satisfiable := by
  rw [nonempty_exact]
  constructor
  · rintro ⟨x,y,h⟩
    obtain ⟨a,ma,_,_⟩ := (summary_exact ok x y).mp h
    exact ⟨a,ma⟩
  · rintro ⟨a,ma⟩
    exact ⟨a first,a last,(summary_exact ok _ _).mpr ⟨a,ma,rfl,rfl⟩⟩

end CanonicalResidual.BinaryTorsoPath
