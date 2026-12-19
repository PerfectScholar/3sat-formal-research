
import ResidualCyclicWindowRelativeBinaryArmParityBridgePair

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.Pair

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin
open AffineAbsorption (State)
open AffineClauseVolume (Satisfiable)
open AffineRows (Eqn)
open TwoTerminal (Names mem_local)
open PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors

set_option maxHeartbeats 3400000
set_option maxRecDepth 15000

abbrev Table (α : Type) := α × α × α × α
abbrev Menu := Table Bool
abbrev Replies := Table (Option Bool)

def words : List Word := [(false,false),(false,true),(true,false),(true,true)]

def read {α : Type} (t : Table α) (w : Word) : α :=
  if w.1 then (if w.2 then t.2.2.2 else t.2.2.1)
  else (if w.2 then t.2.1 else t.1)

def tabulate {α : Type} (f : Word → α) : Table α :=
  (f (false,false),f (false,true),f (true,false),f (true,true))

@[simp] theorem read_tabulate {α : Type} (f : Word → α) (w : Word) :
    read (tabulate f) w = f w := by
  rcases w with ⟨_|_,_|_⟩ <;> rfl

private theorem table_ext {α : Type} {p q : Table α} (same : ∀ w, read p w = read q w) : p = q :=
  Prod.ext (same (false,false)) (Prod.ext (same (false,true))
    (Prod.ext (same (true,false)) (same (true,true))))

private theorem word_seen (w : Word) : w ∈ words := by
  rcases w with ⟨_|_,_|_⟩ <;> decide

def zeroWord : Word := (false,false)
def add (a b : Word) : Word := (a.1+b.1,a.2+b.2)

private theorem add_zero_left : ∀ w, add zeroWord w = w := by decide
private theorem add_zero_right : ∀ w, add w zeroWord = w := by decide
private theorem add_assoc : ∀ x y z, add (add x y) z = add x (add y z) := by decide
private theorem cancel : ∀ a b t, add t a = b ↔ add a b = t := by decide

private theorem total_cons (b : Word) (bs : List Word) :
    total (b::bs) = add b (total bs) := rfl

def init : Menu := tabulate fun w => decide (w = zeroWord)

def convolve (a b : Menu) : Menu :=
  tabulate fun w => words.any fun x => read a x && read b (add w x)

theorem convolve_exact (a b : Menu) (w : Word) :
    read (convolve a b) w = true ↔
      ∃ x y : Word, read a x = true ∧ read b y = true ∧ add x y = w := by
  simp only [convolve,read_tabulate,List.any_eq_true,Bool.and_eq_true]
  constructor
  · rintro ⟨x,_,ha,hb⟩
    exact ⟨x,add w x,ha,hb,(cancel ..).mp rfl⟩
  · rintro ⟨x,y,ha,hb,h⟩
    exact ⟨x,word_seen x,ha,((cancel ..).mpr h).symm ▸ hb⟩

private theorem join_left (m : Menu) : convolve init m = m := by
  apply table_ext
  intro w
  apply Bool.eq_iff_iff.mpr
  rw [convolve_exact]
  constructor
  · rintro ⟨x,y,zero,hit,eq⟩
    have start : x = zeroWord := by simpa [init] using zero
    subst x
    rw [add_zero_left] at eq
    exact eq ▸ hit
  · intro hit
    exact ⟨zeroWord,w,by simp [init],hit,add_zero_left w⟩

private theorem join_right (m : Menu) : convolve m init = m := by
  apply table_ext
  intro w
  apply Bool.eq_iff_iff.mpr
  rcases w with ⟨_|_,_|_⟩ <;> simp [convolve_exact,init,add_zero_right]

private theorem join_assoc (p q r : Menu) : convolve (convolve p q) r = convolve p (convolve q r) := by
  apply table_ext
  intro w
  apply Bool.eq_iff_iff.mpr
  simp only [convolve_exact]
  constructor
  · rintro ⟨_,z,⟨x,y,hx,hy,rfl⟩,hz,ends⟩
    exact ⟨x,add y z,hx,⟨y,z,hy,hz,rfl⟩,by rwa [← add_assoc]⟩
  · rintro ⟨x,_,hx,⟨y,z,hy,hz,rfl⟩,ends⟩
    exact ⟨add x y,z,⟨x,y,hx,hy,rfl⟩,hz,by rwa [add_assoc]⟩

def aggregate (ms : List Menu) : Menu := ms.foldl convolve init

private theorem fold_init (a : Menu) (ms : List Menu) :
    ms.foldl convolve a = convolve a (aggregate ms) := by
  induction ms generalizing a with
  | nil => exact (join_right a).symm
  | cons x xs ih =>
    unfold aggregate
    simp only [List.foldl_cons,join_left]
    rw [ih (convolve a x),ih x,join_assoc]

private theorem aggregate_cons (m : Menu) (ms : List Menu) :
    aggregate (m::ms) = convolve m (aggregate ms) := by
  change ms.foldl convolve (convolve init m) = _
  rw [join_left,fold_init]

theorem aggregate_exact (gs : List Names) (menu : Names → Menu) (want : Word) (distinct : gs.Nodup) :
    read (aggregate (gs.map menu)) want = true ↔
      ∃ bits : Names → Word, (∀ g ∈ gs, read (menu g) (bits g) = true) ∧
        total (gs.map bits) = want := by
  induction gs generalizing want with
  | nil =>
    rcases want with ⟨_|_,_|_⟩ <;> simp [aggregate,init,total,zeroWord,Bool.zero_eq_false]
  | cons g gs ih =>
    obtain ⟨unseen,tail⟩ := List.nodup_cons.mp distinct
    rw [List.map_cons,aggregate_cons,convolve_exact]
    constructor
    · rintro ⟨l,r,cl,cr,last⟩
      obtain ⟨bits,each,tally⟩ := (ih r tail).mp cr
      let joined (h : Names) := if h = g then l else bits h
      have same : gs.map joined = gs.map bits := by
        apply List.map_congr_left
        intro h hh
        have off : h ≠ g := fun e => unseen (e ▸ hh)
        simp [joined,off]
      refine ⟨joined,fun h hh => ?_,?_⟩
      · rcases List.mem_cons.mp hh with rfl | listed
        · simpa [joined] using cl
        · have off : h ≠ g := fun e => unseen (e ▸ listed)
          simpa [joined,off] using each h listed
      · rw [List.map_cons,total_cons,same,tally]
        simpa [joined] using last
    · rintro ⟨bits,each,tally⟩
      refine ⟨bits g,total (gs.map bits),each _ List.mem_cons_self,?_,tally⟩
      exact (ih _ tail).mpr ⟨bits,fun h hh => each h (List.mem_cons_of_mem _ hh),rfl⟩

def lower (r : Replies) : Menu := tabulate fun w => read r w == some true

def upper (r : Replies) : Menu := tabulate fun w => read r w != some false

def verdict (want : Word) (xs : List Replies) : Option Bool :=
  if read (aggregate (xs.map lower)) want then some true
  else if read (aggregate (xs.map upper)) want then none else some false

def localReply (cap : Nat) (q : State) (p : Axes) (g : Names) : Replies :=
  tabulate fun w => Component.solvePieces cap (ask (Joint.packet q g) p g w)

def touches (p : Axes) (g : Names) : Bool :=
  !(mask p.1 g).isEmpty || !(mask p.2 g).isEmpty

def supportCount (p : Axes) (groups : List Names) : Nat :=
  (groups.filter (touches p)).length

def runAxes (cap : Nat) (q : State) (p : Axes) : Option Bool :=
  let gs := Joint.groups q
  if 2 ≤ supportCount p gs then
    if constantOK q then verdict (target p) (gs.map (localReply cap q p)) else some false
  else none

def tryRows (cap : Nat) (s : State) (es : Rows) : Option Bool :=
  let q := strip s es
  (pack (basis q es)).bind (runAxes cap q)

private theorem piece_short {s : State} {es : Rows} (width : ∀ r ∈ s.2, r.length ≤ 2)
    (p : Axes) (g : Names) (w : Word) :
    ∀ r ∈ (ask (Joint.packet (strip s es) g) p g w).2, r.length ≤ 2 := by
  intro r hr
  have used : r ∈ (strip s es).2 := (mem_local.mp hr).1
  rcases List.mem_append.mp used with original | marked
  · exact width r original
  · obtain ⟨v,_,rfl⟩ := List.mem_map.mp marked
    exact le_rfl

private theorem local_lower {cap : Nat} {s : State} {es : Rows} {p : Axes} {w : Word}
    (g : Names) (width : ∀ r ∈ s.2, r.length ≤ 2)
    (yes : read (lower (localReply cap (strip s es) p g)) w = true) :
    Satisfiable (ask (Joint.packet (strip s es) g) p g w) := by
  simp only [lower,localReply,read_tabulate,beq_iff_eq] at yes
  exact (Component.solvePieces_exact (piece_short width p g w) yes).mp rfl

private theorem local_upper {cap : Nat} {s : State} {es : Rows} {p : Axes} {w : Word}
    (g : Names) (width : ∀ r ∈ s.2, r.length ≤ 2)
    (model : Satisfiable (ask (Joint.packet (strip s es) g) p g w)) :
    read (upper (localReply cap (strip s es) p g)) w = true := by
  have no : Component.solvePieces cap (ask (Joint.packet (strip s es) g) p g w) ≠ some false := by
    intro hit
    exact Bool.noConfusion ((Component.solvePieces_exact (piece_short width p g w) hit).mpr model)
  simpa [upper,localReply] using no

theorem runAxes_exact {cap : Nat} {s : State} {es : Rows} {p : Axes} {b : Bool}
    (used : es ⊆ s.1) (width : ∀ r ∈ s.2, r.length ≤ 2)
    (built : pack (basis (strip s es) es) = some p)
    (hit : runAxes cap (strip s es) p = some b) : b = true ↔ Satisfiable s := by
  let q := strip s es
  let gs := Joint.groups q
  let f := localReply cap q p
  have exactPlan := plan_exact used built
  by_cases split : 2 ≤ supportCount p gs
  · by_cases clean : constantOK q = true
    · have out : verdict (target p) (gs.map f) = some b := by
        simpa [runAxes,split,clean,q,gs,f] using hit
      simp only [verdict,List.map_map,Function.comp_def] at out
      split at out
      · rename_i yes
        have h : b = true := (Option.some.inj out).symm
        subst b
        obtain ⟨bits,accepted,tally⟩ :=
          (aggregate_exact gs (fun g => lower (f g)) (target p) (groups_nodup q)).mp yes
        exact iff_of_true rfl (exactPlan.mpr ⟨(constant_exact q).mp clean, bits,
          fun g hg => local_lower g width (accepted g hg),tally⟩)
      · split at out
        · simp at out
        · rename_i denied
          have h : b = false := (Option.some.inj out).symm
          subst b
          refine iff_of_false Bool.false_ne_true ?_
          intro model
          obtain ⟨_,bits,available,tally⟩ := exactPlan.mp model
          exact denied ((aggregate_exact gs (fun g => upper (f g)) (target p) (groups_nodup q)).mpr
            ⟨bits,fun g hg => local_upper g width (available g hg),tally⟩)
    · have h : false = b := by simpa [runAxes,split,clean,q,gs] using hit
      subst b
      exact iff_of_false Bool.false_ne_true fun model => clean ((constant_exact q).mpr (exactPlan.mp model).1)
  · simp [runAxes,split,q,gs] at hit

theorem tryRows_exact {cap : Nat} {s : State} {es : Rows} {b : Bool}
    (used : es ⊆ s.1) (width : ∀ r ∈ s.2, r.length ≤ 2)
    (hit : tryRows cap s es = some b) : b = true ↔ Satisfiable s := by
  cases built : pack (basis (strip s es) es) with
  | none => simp [tryRows,built] at hit
  | some p => exact runAxes_exact used width built (by simpa [tryRows,built] using hit)

def candidates (g : Rows) : List Rows :=
  g.zipIdx.flatMap fun (e,i) => (g.drop (i+1)).map fun f => [e,f]

theorem candidates_sub {g es : Rows} (picked : es ∈ candidates g) : es ⊆ g := by
  obtain ⟨⟨e,i⟩,seen,whereAt⟩ := List.mem_flatMap.mp picked
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp whereAt
  intro x hx
  rcases List.mem_pair.mp hx with rfl | rfl
  · exact List.fst_mem_of_mem_zipIdx seen
  · exact List.mem_of_mem_drop hf

def sparse (s : State) : State :=
  let q := Joint.normalized s
  (AffineRelativeBasis.select [] q.1,q.2)

theorem sparse_exact (s : State) : Satisfiable (sparse s) ↔ Satisfiable s := by
  refine (Iff.trans ?_ (Joint.normalized_sat s))
  apply exists_congr
  exact fun a => (AffineRelativeBasis.select_exact [] _ a (by simp [AffineSystem.Holds])).and Iff.rfl

def solveResidual (cap : Nat) (s : State) : Option Bool :=
  let q := sparse s
  (candidates (rowOrder q.1)).findSome? (tryRows cap q)

theorem solveResidual_exact {cap : Nat} {s : State} {b : Bool}
    (width : ∀ r ∈ s.2,r.length ≤ 2) (hit : solveResidual cap s = some b) :
    b = true ↔ Satisfiable s := by
  obtain ⟨es,listed,out⟩ := List.exists_of_findSome?_eq_some hit
  have used : es ⊆ (sparse s).1 := fun e he =>
    (mem_rowOrder ..).mp (candidates_sub listed he)
  exact (tryRows_exact used width out).trans (sparse_exact s)

def branch (cap n : Nat) (phase : Bool) (rows : Rows) : Option Bool :=
  solveResidual cap (reduced n phase rows)

def attempt (cap : Nat) (s : State) : Option Bool :=
  if recognized s then
    let n := Boundary.header s
    let first := branch cap n false s.1
    if first == some true then some true else merge (first,branch cap n true s.1)
  else none

theorem attempt_eq_merge (cap : Nat) (s : State) :
    attempt cap s = if recognized s then
      merge (branch cap (Boundary.header s) false s.1,branch cap (Boundary.header s) true s.1)
    else none := by
  by_cases yes : recognized s = true
  · cases found : branch cap (Boundary.header s) false s.1 with
    | none => simp [attempt,yes,found]
    | some b => cases b <;> simp [attempt,yes,found,merge]
  · simp [attempt,yes]

private theorem merge_sound {l r : Option Bool} {L R : Prop} {b : Bool}
    (hl : ∀ x, l = some x → (x = true ↔ L))
    (hr : ∀ x, r = some x → (x = true ↔ R))
    (got : merge (l,r) = some b) : b = true ↔ L ∨ R := by
  rcases l with _ | (_|_) <;> rcases r with _ | (_|_) <;> simp_all [merge]

theorem attempt_exact {cap : Nat} {s : State} {b : Bool} (hit : attempt cap s = some b) :
    b = true ↔ Satisfiable s := by
  by_cases yes : recognized s = true
  · have choice : merge (branch cap (Boundary.header s) false s.1,
        branch cap (Boundary.header s) true s.1) = some b := by
      simpa only [attempt_eq_merge,ite_eq_left yes] using hit
    have each (t x : Bool) (got : branch cap (Boundary.header s) t s.1 = some x) :
        x = true ↔ Satisfiable (reduced (Boundary.header s) t s.1) :=
      solveResidual_exact (s := reduced (Boundary.header s) t s.1) (formula_width _ _) got
    exact (merge_sound (each false) (each true) choice).trans
      (orientations_exact ((recognized_exact s).mp yes)).symm
  · simp [attempt_eq_merge,yes] at hit

def solveMixed (cap : Nat) (s : State) : Option Bool :=
  (Bridge.attempt cap s).orElse fun _ => (attempt cap s).orElse fun _ => Component.solveMixed cap s

theorem solveMixed_exact {cap : Nat} {s : State} {b : Bool} (hit : solveMixed cap s = some b) :
    b = true ↔ Satisfiable s :=
  BinaryTorsoPath.Mixed.orElse_sound (fun _ => Bridge.attempt_exact)
    (fun _ => BinaryTorsoPath.Mixed.orElse_sound (fun _ => attempt_exact) (fun _ => Component.solveMixed_exact)) hit

def tryCNF (cap : Nat) (f : CNF Nat) : Option Bool := solveMixed cap (TwoEdgePaths.image f)

theorem tryCNF_exact {cap : Nat} {f : CNF Nat} {b : Bool} (hit : tryCNF cap f = some b) :
    b = true ↔ f ∈ ThreeSAT :=
  (solveMixed_exact hit).trans (TwoEdgePaths.image_exact f)

#print axioms convolve_exact
#print axioms aggregate_exact
#print axioms runAxes_exact
#print axioms tryRows_exact
#print axioms candidates_sub
#print axioms sparse_exact
#print axioms solveResidual_exact
#print axioms attempt_exact
#print axioms solveMixed_exact
#print axioms tryCNF_exact

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.Pair
