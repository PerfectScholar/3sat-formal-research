import ResidualAffinePositiveWitnessDefectsNative
import ResidualHornOrientationNative
import ResidualAffineAbsorption

/-! Discover an orientation on the shared affine/Horn interface and test its
sparse defects without expanding an explicit list of positive witnesses. -/
namespace CanonicalResidual.PhaseJoin.AffineObservationRank.PositiveDefects.OrientedHorn

open Cslib.Logic.PL Cslib.Complexity
open AffineRows (Eqn Equations)
open Cofactor (Assignment)
open Cofactor.HornBlock (localClause assemble)
open Cofactor.HornBlock.Orientation (checks_exact checks_width)
open Conditioned.Shared.Absorbed.PrivateGroupProjection (image image_exact)
open CanonicalResidual.PinSummary.MomentBall (selections selections_exact)

set_option maxHeartbeats 1800000
set_option maxRecDepth 15000

abbrev Mixed := Equations × CNF Nat
abbrev State := Equations × Cofactor.HornBlock.Query

def Holds (q : Mixed) (a : Assignment) : Prop := q.1.Holds a ∧ q.2.eval a = true

def prepare (q : Mixed) : Mixed :=
  (AffineRelativeBasis.select [] (image q.1 q.2.distinctVars),q.2)

theorem prepare_exact (q : Mixed) : (∃ a, Holds (prepare q) a) ↔ ∃ a, Holds q a := by
  have board (a : Assignment) : (prepare q).1.Holds a ↔
      ∃ b : Assignment, q.1.Holds b ∧ ∀ v ∈ q.2.distinctVars,b v = a v :=
    (AffineRelativeBasis.select_exact [] _ a (by simp [AffineSystem.Holds])).trans (image_exact ..)
  constructor
  · rintro ⟨a,ha,yes⟩
    obtain ⟨b,hb,agree⟩ := (board a).mp ha
    refine ⟨b,hb,?_⟩
    rw [CNF.eval_congr (τ := a) (fun v hv => agree v (CNF.mem_distinctVars.mpr hv))]
    exact yes
  · rintro ⟨a,ha,yes⟩
    exact ⟨a,(board a).mpr ⟨a,ha,fun _ _ => rfl⟩,yes⟩

def privateNames (q : Mixed) : Names :=
  q.2.distinctVars.filter fun v => !(XORSAT.labels q.1).contains v

theorem private_exact {q : Mixed} {v : Nat} :
    v ∈ privateNames q ↔ v ∈ q.2.distinctVars ∧ v ∉ XORSAT.labels q.1 := by
  simp [privateNames]

def forced (q : Mixed) : CNF Nat :=
  (q.2.flatten.filter fun l => !(privateNames q).contains l.1).map fun l => [l]

def orientation (q : Mixed) : CNF Nat :=
  Cofactor.HornBlock.Orientation.checks (q.2.map (localClause (privateNames q))) ++ forced q

def Admits (q : Mixed) (mask : Assignment) : Prop :=
  (∀ c ∈ q.2, (localClause (privateNames q) (PolarityChange.row mask c)).IsHorn) ∧
  ∀ c ∈ q.2, ∀ l ∈ c, l.1 ∉ privateNames q → (PolarityChange.lit mask l).2 = false

private theorem local_rename (mask : Assignment) (hidden : Names) (c : Clause Nat) :
    PolarityChange.row mask (localClause hidden c) =
      localClause hidden (PolarityChange.row mask c) := by
  simp only [PolarityChange.row,localClause,List.filter_map,PolarityChange.lit,Function.comp_def]

private theorem negative_iff (mask : Assignment) (l : Literal Nat) :
    l.eval mask = true ↔ (PolarityChange.lit mask l).2 = false := by
  obtain ⟨v,p⟩ := l
  cases p <;> cases h : mask v <;> simp [PolarityChange.lit,SignedPropagationSubstitution.signedValue,h]

theorem orientation_exact (q : Mixed) (mask : Assignment) :
    (orientation q).eval mask = true ↔ Admits q mask := by
  rw [orientation,CNF.eval_append,Bool.and_eq_true,checks_exact]
  apply and_congr
  · simp only [CNF.IsHorn,PolarityChange.formula,List.forall_mem_map,local_rename]
  · simp only [forced,CNF.eval_eq_true_iff,List.forall_mem_map,Clause.eval_cons,Clause.eval_nil,
      Bool.or_false,negative_iff,List.mem_filter,Bool.not_eq_true',
      List.mem_flatten]
    constructor
    · intro each c hc l hl outside
      exact each l ⟨⟨c,hc,hl⟩,Bool.eq_false_iff.mpr (fun hit => outside (List.contains_iff_mem.mp hit))⟩
    · intro each l h
      obtain ⟨c,hc,hl⟩ := h.1
      exact each c hc l hl (fun hit => Bool.noConfusion (h.2.symm.trans (List.contains_iff_mem.mpr hit)))

theorem orientation_width (q : Mixed) : ∀ c ∈ orientation q,c.length ≤ 2 := by
  intro c hc
  rcases List.mem_append.mp hc with pairs | pins
  · exact checks_width _ c pairs
  · obtain ⟨l,hl,rfl⟩ := List.mem_map.mp pins
    simp

theorem orientation_available (q : Mixed) :
    TwoSAT.solve (orientation q) = true ↔ ∃ mask, Admits q mask := by
  rw [TwoSAT.solve_eq_true_iff,and_iff_right (orientation_width q)]
  exact exists_congr fun m => orientation_exact q m

def shift (mask : Assignment) (e : Eqn) : Eqn :=
  ⟨e.vars, e.rhs + (e.vars.map fun v => !mask v).sum⟩

private theorem shift_sum (mask a : Assignment) (vs : Names) :
    (vs.map (fun v => PolarityChange.assignment mask a v)).sum =
      (vs.map (fun v => !a v)).sum + (vs.map (fun v => !mask v)).sum := by
  induction vs with
  | nil => exact (add_zero _).symm
  | cons v vs ih =>
    have bit : PolarityChange.assignment mask a v = (!a v) + (!mask v) := by
      cases h : a v <;> cases j : mask v <;> simp [PolarityChange.assignment,
        SignedPropagationSubstitution.signedValue,h,j] <;> decide
    simp only [List.map_cons,List.sum_cons,ih,bit]
    abel

theorem shift_exact (mask a : Assignment) (e : Eqn) :
    (shift mask e).Holds (fun v => !a v) ↔ e.Holds (PolarityChange.assignment mask a) := by
  change ((e.vars.map fun v => !a v).sum : Bool) = e.rhs + _ ↔ _ = e.rhs
  rw [shift_sum]
  generalize (e.vars.map fun v => !a v).sum = x
  generalize (e.vars.map fun v => !mask v).sum = y
  cases x <;> cases y <;> cases e.rhs <;> decide

def paint (q : Mixed) (mask : Assignment) : State :=
  (q.1.map (shift mask),(PolarityChange.formula mask q.2,privateNames q))

def Accepted (s : State) : Prop :=
  Cofactor.HornBlock.ready s.2 = true ∧
  (∀ c ∈ s.2.1, ∀ l ∈ c,l.1 ∉ s.2.2 → l.2 = false) ∧
  ∀ v ∈ XORSAT.labels s.1, v ∉ s.2.2

def OnState (s : State) (a : Assignment) : Prop :=
  s.1.Holds (fun v => !a v) ∧ s.2.1.eval a = true

theorem paint_accepted {q : Mixed} {mask : Assignment} (good : Admits q mask) :
    Accepted (paint q mask) := by
  refine ⟨Cofactor.HornBlock.ready_iff.mpr ?_,?_,?_⟩
  · simp only [paint,PolarityChange.formula,List.forall_mem_map]
    exact good.1
  · simp only [paint,PolarityChange.formula,PolarityChange.row,List.forall_mem_map]
    exact good.2
  · intro v seen hidden
    obtain ⟨e,he,hv⟩ := XORSAT.mem_labels.mp seen
    obtain ⟨original,ho,rfl⟩ := List.mem_map.mp he
    exact (private_exact.mp hidden).2 (XORSAT.mem_labels.mpr ⟨original,ho,hv⟩)

theorem paint_exact (q : Mixed) (mask : Assignment) :
    (∃ a, OnState (paint q mask) a) ↔ ∃ a, Holds q a := by
  have one (a : Assignment) : OnState (paint q mask) a ↔ Holds q (PolarityChange.assignment mask a) := by
    simp only [OnState,paint,Holds,PolarityChange.formula_eval,AffineSystem.Holds,List.forall_mem_map,
      shift_exact]
  exact ⟨fun ⟨a,ha⟩ => ⟨_,(one a).mp ha⟩,fun ⟨a,ha⟩ => ⟨_,(one _).mpr
    (by rwa [PolarityChange.assignment_inverse])⟩⟩

def candidate (s : State) (ds : Names) : Bool :=
  AffineRows.test s.1 (assignment ds) &&
    HornSAT.solve (Cofactor.HornBlock.residual s.2 (TernaryTable.assignment ds))

private theorem candidate_sound {s : State} {ds : Names}
    (safe : Accepted s) (yes : candidate s ds = true) : ∃ a, OnState s a := by
  have h := Bool.and_eq_true_iff.mp yes
  obtain ⟨b,model⟩ := ((HornSAT.solve_eq_true_iff _).mp h.2).2
  refine ⟨assemble s.2.2 (TernaryTable.assignment ds) b,?_,(Cofactor.HornBlock.residual_exact ..).mp model⟩
  intro e he
  have same : e.vars.map (fun v => !(assemble s.2.2 (TernaryTable.assignment ds) b v)) =
      e.vars.map (assignment ds) := List.map_congr_left fun v hv => by
    have outside := safe.2.2 v (XORSAT.mem_labels.mpr ⟨e,he,hv⟩)
    simp [assemble,outside,assignment,TernaryTable.assignment]
  change ((e.vars.map _).sum : Bool) = e.rhs
  rw [same]
  exact (AffineRows.test_exact ..).mp h.1 e he

private theorem candidate_complete {s : State} {a : Assignment}
    (safe : Accepted s) (model : OnState s a) : ∃ ds : Names,
      ds ⊆ XORSAT.labels s.1 ∧ ds.length ≤ s.1.length ∧ candidate s ds = true := by
  have empty : satisfied (s.1,([] : Menus)) (fun v => !a v) := ⟨model.1,by simp⟩
  obtain ⟨ds,scope,count,off,board,_⟩ := bounded_defects empty
  let sample := TernaryTable.assignment ds
  have keepModel : s.2.1.eval (assemble s.2.2 sample a) = true := by
    apply (CNF.eval_eq_true_iff ..).mpr
    intro c hc
    obtain ⟨l,hl,hit⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp model.2 c hc)
    refine (Clause.eval_eq_true_iff ..).mpr ⟨l,hl,?_⟩
    by_cases hidden : l.1 ∈ s.2.2
    · simpa [Literal.eval,assemble,hidden] using hit
    · have negative := safe.2.1 c hc l hl hidden
      have old : a l.1 = false := by simpa [Literal.eval,negative] using hit
      have absent : l.1 ∉ ds := fun h => by simpa [old] using off l.1 h
      simp [assemble,hidden,negative,sample,TernaryTable.assignment,absent]
  refine ⟨ds,scope,count,Bool.and_eq_true_iff.mpr ⟨(AffineRows.test_exact ..).mpr board,?_⟩⟩
  exact (HornSAT.solve_eq_true_iff _).mpr
    ⟨Cofactor.HornBlock.residual_horn safe.1 _,a,(Cofactor.HornBlock.residual_exact ..).mpr keepModel⟩

def search (cap : Nat) (s : State) : Bool :=
  (selections cap (XORSAT.labels s.1)).any (candidate s)

theorem search_exact {cap : Nat} {s : State} (safe : Accepted s) (within : s.1.length ≤ cap) :
    search cap s = true ↔ ∃ a, OnState s a := by
  rw [search,List.any_eq_true]
  constructor
  · rintro ⟨ds,_,yes⟩
    exact candidate_sound safe yes
  · rintro ⟨a,ha⟩
    obtain ⟨ds,scope,count,yes⟩ := candidate_complete safe ha
    exact ⟨ds,(selections_exact ..).mpr ⟨count.trans within,scope⟩,yes⟩

def process (cap : Nat) (q : Mixed) : Option Bool :=
  if q.1.length ≤ cap then
    let test := orientation q
    if TwoSAT.solve test then some (search cap (paint q (TwoSAT.assignment test))) else none
  else none

theorem process_exact {cap : Nat} {q : Mixed} {b : Bool} (hit : process cap q = some b) :
    b = true ↔ ∃ a, Holds q a := by
  by_cases within : q.1.length ≤ cap
  · let test := orientation q
    by_cases yes : TwoSAT.solve test = true
    · have vote : TwoSAT.solve (orientation q) = true := yes
      have sat := ((TwoSAT.solve_eq_true_iff _).mp vote).2
      have good := (orientation_exact q _).mp
        (TwoSAT.eval_assignment_of_satisfiable (orientation_width q) sat)
      have value : search cap (paint q (TwoSAT.assignment test)) = b := by
        simpa [process,within,test,vote] using hit
      rw [← value]
      exact (search_exact (paint_accepted good) (by simpa [paint] using within)).trans (paint_exact ..)
    · have vote : TwoSAT.solve (orientation q) ≠ true := yes
      simp [process,within,vote] at hit
  · simp [process,within] at hit

def runMixed (cap : Nat) (q : Mixed) : Option Bool :=
  if XORSAT.solve q.1 then process cap (prepare q) else some false

theorem runMixed_exact {cap : Nat} {q : Mixed} {b : Bool} (hit : runMixed cap q = some b) :
    b = true ↔ ∃ a,Holds q a := by
  by_cases yes : XORSAT.solve q.1 = true
  · exact (process_exact (by simpa [runMixed,yes] using hit)).trans (prepare_exact q)
  · have value : b = false := by simpa [runMixed,yes,eq_comm] using hit
    subst b
    simp only [Bool.false_eq_true,false_iff]
    rintro ⟨a,ha,_⟩
    exact yes ((XORSAT.solve_eq_true_iff _).mpr ⟨a,ha⟩)

/-- Keep the certificate source separate from the clauses retained for search. -/
def extractFrom (f seed : CNF Nat) : Mixed :=
  let F := AffineCertificate.extract seed
  (F,AffineAbsorption.retain (F,f))

theorem extractFrom_exact {f seed : CNF Nat} (subset : seed ⊆ f) (a : Assignment) :
    Holds (extractFrom f seed) a ↔ f.eval a = true := by
  let F := AffineCertificate.extract seed
  constructor
  · intro h
    exact (AffineAbsorption.retain_exact (F,f) a h.1).mp h.2
  · intro model
    have seedModel : seed.eval a = true := (CNF.eval_eq_true_iff ..).mpr (fun c hc =>
      (CNF.eval_eq_true_iff ..).mp model c (subset hc))
    have board := AffineCertificate.extract_holds seedModel
    exact ⟨board,(AffineAbsorption.retain_exact (F,f) a board).mpr model⟩

def longRows (f : CNF Nat) : CNF Nat := f.filter fun c => c.length == 3

def extract (f : CNF Nat) : Mixed := extractFrom f (longRows f)

theorem extract_exact (f : CNF Nat) (a : Assignment) : Holds (extract f) a ↔ f.eval a = true :=
  extractFrom_exact (f := f) (seed := longRows f) List.filter_sublist.subset a

def runCNF (cap : Nat) (f : CNF Nat) : Option Bool :=
  let first := runMixed cap (extract f)
  if first.isSome then first else runMixed cap (extractFrom f f)

theorem runCNF_exact {cap : Nat} {f : CNF Nat} {b : Bool} (hit : runCNF cap f = some b) :
    b = true ↔ f.Satisfiable := by
  by_cases narrow : (runMixed cap (extract f)).isSome = true
  · have value : runMixed cap (extract f) = some b := by simpa [runCNF,narrow] using hit
    exact (runMixed_exact value).trans (exists_congr (extract_exact f))
  · have value : runMixed cap (extractFrom f f) = some b := by simpa [runCNF,narrow] using hit
    exact (runMixed_exact value).trans (exists_congr (extractFrom_exact (List.Sublist.refl f).subset))

theorem runMixed_total {cap : Nat} {q : Mixed}
    (within : (prepare q).1.length ≤ cap) (orient : ∃ m, Admits (prepare q) m) :
    ∃ b, runMixed cap q = some b := by
  by_cases live : XORSAT.solve q.1 = true
  · have signed := (orientation_available _).mpr orient
    exact ⟨search cap (paint (prepare q) (TwoSAT.assignment (orientation (prepare q)))),
      by simp [runMixed,process,live,within,signed]⟩
  · exact ⟨false,by simp [runMixed,live]⟩

end CanonicalResidual.PhaseJoin.AffineObservationRank.PositiveDefects.OrientedHorn
