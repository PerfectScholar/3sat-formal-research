import ResidualAffinePhaseMaskJointFactors
import ResidualAffineRelativeBasis

/-! Across a clause-closed cut, exchange parities of a minimum relative basis. -/
namespace CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.Separator

open Cslib.Logic.PL Cslib.Complexity
open AffineRows (Eqn Equations)
open Cofactor (Assignment)
open TwoTerminal (Names mem_local mem_outside)
open AffineClauseVolume (Satisfiable)

def leftBoard (F : Equations) (cut : Names) : Equations :=
  AffineRows.project F (outsideNames F cut)

def rightBoard (F : Equations) (cut : Names) : Equations :=
  AffineRows.project F cut

def background (F : Equations) (cut : Names) : Equations :=
  leftBoard F cut ++ rightBoard F cut

def bridge (F : Equations) (cut : Names) : Equations :=
  AffineRelativeBasis.select (background F cut) F

theorem leftBoard_support {F : Equations} {cut : Names} {e : Eqn}
    (used : e ∈ leftBoard F cut) {v : Nat} (present : v ∈ e.vars) : v ∈ cut := by
  by_contra away
  have named := ((AffineRows.project_board F (outsideNames F cut)) e used).subset present
  have hidden : v ∈ outsideNames F cut := by simpa [outsideNames,away] using named
  exact AffineRows.project_omits F _ hidden e used present

theorem rightBoard_support {F : Equations} {cut : Names} {e : Eqn}
    (used : e ∈ rightBoard F cut) {v : Nat} (present : v ∈ e.vars) : v ∉ cut :=
  fun hit => AffineRows.project_omits F cut hit e used present

theorem background_of_full {F : Equations} {a : Assignment} (full : F.Holds a) (cut : Names) :
    (background F cut).Holds a := by
  apply (AffineRelativeBasis.holds_append ..).mpr
  exact ⟨(AffineRows.project_exact ..).mpr ⟨a,fun _ _ => rfl,full⟩,
    (AffineRows.project_exact ..).mpr ⟨a,fun _ _ => rfl,full⟩⟩

theorem bridge_exact (F : Equations) (cut : Names) :
    AffineRelativeBasis.Presents (background F cut) F (bridge F cut) :=
  AffineRelativeBasis.select_exact _ _

theorem bridge_minimal {F alternative : Equations} (cut : Names) (live : XORSAT.Satisfiable F)
    (exactness : AffineRelativeBasis.Presents (background F cut) F alternative) :
    (bridge F cut).length ≤ alternative.length := by
  obtain ⟨a,ha⟩ := live
  exact AffineRelativeBasis.select_minimal _ _ _ ⟨a,(AffineRelativeBasis.holds_append ..).mpr
    ⟨ha,background_of_full ha cut⟩⟩ exactness

def leftVars (cut : Names) (e : Eqn) : Names := e.vars.filter cut.contains

def rightVars (cut : Names) (e : Eqn) : Names := e.vars.filter fun v => !cut.contains v

def signature (cut : Names) (rows : Equations) (a : Assignment) : List Bool :=
  rows.map fun e => ((leftVars cut e).map a).sum

def leftPins (cut : Names) (rows : Equations) (word : List Bool) : Equations :=
  (rows.zip word).map fun (e,bit) => ⟨leftVars cut e,bit⟩

def rightPins (cut : Names) (rows : Equations) (word : List Bool) : Equations :=
  (rows.zip word).map fun (e,bit) => ⟨rightVars cut e,e.rhs + bit⟩

private theorem parity_merge (cut : Names) (vs : Names) (a b : Assignment) :
    (vs.map (merge cut b a)).sum =
      ((vs.filter cut.contains).map a).sum + ((vs.filter fun v => !cut.contains v).map b).sum := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    by_cases inside : v ∈ cut
    · simp [inside,merge,ih,add_assoc]
    · simp [inside,merge,ih]
      ac_rfl

private theorem xor_eq (x y rhs : Bool) : x + y = rhs ↔ y = rhs + x := by
  cases x <;> cases y <;> cases rhs <;> decide

private theorem holds_cons (e : Eqn) (rows : Equations) (a : Assignment) :
    AffineSystem.Holds (e :: rows) a ↔ e.Holds a ∧ rows.Holds a := by
  simp only [AffineSystem.Holds,List.forall_mem_cons]

theorem leftPins_exact (cut : Names) (rows : Equations) (word : List Bool) (a : Assignment)
    (width : word.length = rows.length) :
    (leftPins cut rows word).Holds a ↔ signature cut rows a = word := by
  induction rows generalizing word with
  | nil =>
    obtain rfl : word = [] := List.length_eq_zero_iff.mp width
    simp [leftPins,signature,AffineSystem.Holds]
  | cons e rows ih =>
    cases word with
    | nil => simp at width
    | cons bit word =>
      simp only [List.length_cons,Nat.succ_inj] at width
      change AffineSystem.Holds (⟨leftVars cut e,bit⟩ :: leftPins cut rows word) a ↔
        ((leftVars cut e).map a).sum :: signature cut rows a = bit :: word
      simp only [holds_cons,AffineEquation.Holds,List.cons.injEq,ih word width]

theorem rightPins_exact (cut : Names) (rows : Equations) (a b : Assignment) :
    (rightPins cut rows (signature cut rows a)).Holds b ↔ rows.Holds (merge cut b a) := by
  induction rows with
  | nil => simp [rightPins,signature,AffineSystem.Holds]
  | cons e rows ih =>
    change AffineSystem.Holds
      (⟨rightVars cut e,e.rhs + ((leftVars cut e).map a).sum⟩ ::
        rightPins cut rows (signature cut rows a)) b ↔
      AffineSystem.Holds (e :: rows) (merge cut b a)
    rw [holds_cons,holds_cons,ih]
    change (((rightVars cut e).map b).sum = e.rhs + ((leftVars cut e).map a).sum ∧
      AffineSystem.Holds rows (merge cut b a)) ↔ ((e.vars.map (merge cut b a)).sum = e.rhs ∧
        AffineSystem.Holds rows (merge cut b a))
    rw [parity_merge,xor_eq]
    rfl

private theorem merge_same (cut : Names) (a : Assignment) : merge cut a a = a := by
  funext v
  simp [merge]

private theorem board_merge (F : Equations) (cut : Names) (a b : Assignment)
    (left : (leftBoard F cut).Holds a) (right : (rightBoard F cut).Holds b) :
    (background F cut).Holds (merge cut b a) := by
  apply (AffineRelativeBasis.holds_append ..).mpr
  constructor <;> intro e used
  · have same : e.vars.map (merge cut b a) = e.vars.map a :=
      List.map_congr_left (fun _ hv => by simp [merge,leftBoard_support used hv])
    simpa only [AffineEquation.Holds,same] using left e used
  · have same : e.vars.map (merge cut b a) = e.vars.map b :=
      List.map_congr_left (fun _ hv => by simp [merge,rightBoard_support used hv])
    simpa only [AffineEquation.Holds,same] using right e used

private theorem signatures_eq (cut : Names) (rows : Equations) (a b c : Assignment)
    (first : (rightPins cut rows (signature cut rows a)).Holds c)
    (second : (rightPins cut rows (signature cut rows b)).Holds c) :
    signature cut rows a = signature cut rows b := by
  induction rows with
  | nil => rfl
  | cons e rows ih =>
    change AffineSystem.Holds (⟨rightVars cut e,e.rhs + ((leftVars cut e).map a).sum⟩ ::
      rightPins cut rows (signature cut rows a)) c at first
    change AffineSystem.Holds (⟨rightVars cut e,e.rhs + ((leftVars cut e).map b).sum⟩ ::
      rightPins cut rows (signature cut rows b)) c at second
    rw [holds_cons] at first second
    have eq : e.rhs + ((leftVars cut e).map a).sum = e.rhs + ((leftVars cut e).map b).sum :=
      first.1.symm.trans second.1
    exact congrArg₂ List.cons (add_left_cancel eq) (ih first.2 second.2)

theorem merge_iff_signature {F : Equations} {a b : Assignment} (cut : Names)
    (ha : F.Holds a) (hb : F.Holds b) :
    F.Holds (merge cut b a) ↔ signature cut (bridge F cut) a = signature cut (bridge F cut) b := by
  let rows := bridge F cut
  have bg := board_merge F cut a b ((AffineRelativeBasis.holds_append ..).mp (background_of_full ha cut)).1
    ((AffineRelativeBasis.holds_append ..).mp (background_of_full hb cut)).2
  have rightb : (rightPins cut rows (signature cut rows b)).Holds b :=
    (rightPins_exact ..).mpr (by rw [merge_same]; exact (bridge_exact F cut b (background_of_full hb cut)).mpr hb)
  rw [← bridge_exact F cut _ bg,← rightPins_exact]
  constructor
  · intro righta
    exact signatures_eq cut rows a b b righta rightb
  · intro same
    rw [same]
    exact rightb

def Closed (f : CNF Nat) (cut : Names) : Prop :=
  ∀ r ∈ TwoTerminal.localRows f cut, ∀ l ∈ r, l.1 ∈ cut

def leftPhase (q : Query) (cut : Names) (rows : Equations) (word : List Bool) : Query :=
  (leftBoard q.1 cut ++ leftPins cut rows word,TwoTerminal.localRows q.2 cut)

def rightPhase (q : Query) (cut : Names) (rows : Equations) (word : List Bool) : Query :=
  (rightBoard q.1 cut ++ rightPins cut rows word,TwoTerminal.outsideRows q.2 cut)

theorem factor_sat (q : Query) (cut : Names) (closed : Closed q.2 cut) :
    let rows := bridge q.1 cut
    Satisfiable q ↔ ∃ word : List Bool, word.length = rows.length ∧
      Satisfiable (leftPhase q cut rows word) ∧ Satisfiable (rightPhase q cut rows word) := by
  let rows := bridge q.1 cut
  change Satisfiable q ↔ ∃ word : List Bool, word.length = rows.length ∧
    Satisfiable (leftPhase q cut rows word) ∧ Satisfiable (rightPhase q cut rows word)
  constructor
  · rintro ⟨a,board,formula⟩
    let word := signature cut rows a
    have width : word.length = rows.length := List.length_map ..
    have bg := (AffineRelativeBasis.holds_append ..).mp (background_of_full board cut)
    have left := (leftPins_exact cut rows word a width).mpr rfl
    have right : (rightPins cut rows word).Holds a := (rightPins_exact ..).mpr
      (by rw [merge_same]; exact (bridge_exact q.1 cut a (background_of_full board cut)).mpr board)
    exact ⟨word,width,⟨a,(AffineRelativeBasis.holds_append ..).mpr ⟨bg.1,left⟩,
      (CNF.eval_eq_true_iff ..).mpr fun r hr => (CNF.eval_eq_true_iff ..).mp formula r (mem_local.mp hr).1⟩,
      ⟨a,(AffineRelativeBasis.holds_append ..).mpr ⟨bg.2,right⟩,
      (CNF.eval_eq_true_iff ..).mpr fun r hr => (CNF.eval_eq_true_iff ..).mp formula r (mem_outside.mp hr).1⟩⟩
  · rintro ⟨word,width,⟨a,la,lf⟩,⟨b,ra,rf⟩⟩
    have left := (AffineRelativeBasis.holds_append ..).mp la
    have right := (AffineRelativeBasis.holds_append ..).mp ra
    have same := (leftPins_exact cut rows word a width).mp left.2
    have actual : rows.Holds (merge cut b a) := (rightPins_exact ..).mp (same ▸ right.2)
    have full := (bridge_exact q.1 cut _ (board_merge q.1 cut a b left.1 right.1)).mp actual
    refine ⟨merge cut b a,full,(CNF.eval_eq_true_iff ..).mpr ?_⟩
    intro r hr
    by_cases inside : r ∈ TwoTerminal.localRows q.2 cut
    · have agree : r.eval (merge cut b a) = r.eval a :=
        Clause.eval_congr fun l hl => by simp [merge,closed r inside l hl]
      exact agree.trans ((CNF.eval_eq_true_iff ..).mp lf r inside)
    · have away (l : Literal Nat) (hl : l ∈ r) : l.1 ∉ cut :=
        fun h => inside (mem_local.mpr ⟨hr,l,hl,h⟩)
      have agree : r.eval (merge cut b a) = r.eval b :=
        Clause.eval_congr fun l hl => by simp [merge,away l hl]
      exact agree.trans ((CNF.eval_eq_true_iff ..).mp rf r (mem_outside.mpr ⟨hr,away⟩))

end CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.Separator
