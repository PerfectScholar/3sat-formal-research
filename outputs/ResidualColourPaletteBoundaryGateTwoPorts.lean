import ResidualColourPaletteBoundaryGateLeaves
import ResidualClosedComponentWords
import ResidualBinaryFrameSharedProjectionNative

namespace CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.TwoPorts

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.PhaseJoin.Cofactor.HornBlock
open CanonicalResidual.PinSummary.ExteriorScope
open CanonicalResidual.BinaryFrameMonomials.SharedProjection (clauseCheck clauseCheck_exact)
open CanonicalResidual.CNFPinHall (pinRows pinRows_exact)
open CanonicalResidual.ClosedComponentSqueeze (assignments assignments_of_fits assignments_count)
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge (mem_bitWords)
open CanonicalResidual.SameScopeTrim (value)
open BoundaryStates (Fits)
open Interface (Names Word pins deny)

set_option maxRecDepth 6500
set_option maxHeartbeats 1500000

abbrev Bank := Leaves.Bank
abbrev State := Bank × CNF Nat
abbrev Query := CNF Nat × Names
abbrev Tagged := CNF Nat × Clause Nat × Names

def prepareReport (q : Query) : Tagged :=
  (Orientation.oriented q.1,
    q.2.map (fun x => (x,TwoSAT.assignment (Orientation.checks q.1) x)),q.2)

def signedPins (q : Tagged) (w : Word) : Clause Nat :=
  q.2.1.map fun l => (l.1,SignedPropagationSubstitution.signedValue (value q.2.2 w l.1) l.2)

def rejected (q : Tagged) (w : Word) : Bool :=
  !HornSAT.solve (q.1 ++ pinRows (signedPins q w))

def table (q : Tagged) : CNF Nat :=
  ((assignments 2 q.2.2).filter (rejected q)).map fun w => deny (pins q.2.2 w)

def report (q : Query) : Option (CNF Nat) :=
  if q.2.length ≤ 2 then
    if TwoSAT.solve (Orientation.checks q.1) then some (table (prepareReport q)) else none
  else none

def banks (b : Bank) : Bank := b.filter (fun f => !narrow f)

def start (b : Bank) : State := (banks b,(b.filter narrow).flatten)

def active (s : State) : Names := CNF.distinctVars s.1.flatten

def scope (s : State) : Names := s.2.distinctVars.filter (active s).contains

def ports (f rest : CNF Nat) : Names := f.distinctVars.filter rest.distinctVars.contains

def compact (catalog : CNF Nat) (s : State) : State :=
  let live := scope s
  let oracle := GuardImplicationTable.build s.2
  (s.1,catalog.filter fun c =>
    (c.all fun l => live.contains l.1) && (!Horn.complement c && clauseCheck oracle c))

def formula (s : State) : CNF Nat := s.1.flatten ++ s.2

def attempt (catalog : CNF Nat) (s : State) (f : CNF Nat) : Option State :=
  let rest := s.1.erase f
  (report (f,ports f (rest.flatten ++ s.2))).map fun f' => compact catalog (rest,s.2 ++ f')

def step (catalog : CNF Nat) (s : State) : State :=
  (s.1.findSome? (attempt catalog s)).getD s

def catalog (b : Bank) : CNF Nat := BinaryCoreSummary.catalog (CNF.distinctVars b.flatten)

def peel (b : Bank) : State :=
  let rows := catalog b
  ((step rows)^[b.length]) (compact rows (start b))

def terminal (s : State) : Option Bool :=
  if TwoSAT.solve s.2 then Leaves.terminal (formula s) else some false

def solveBank (b : Bank) : Option Bool := terminal (peel b)

def run (q : Input) : Option Bool := (Leaves.compile q).bind solveBank

private theorem codes_fits (ns : Names) (w : Word) (a : Nat → Bool) :
    Fits a (pins ns w) ↔ Interface.Agrees ns a (value ns w) := by
  simp [Fits,pins,Interface.Agrees]

private theorem codes_cover (ns : Names) (fits : ns.length ≤ 2) (a : Nat → Bool) :
    ns.map a ∈ assignments 2 ns ∧ Fits a (pins ns (ns.map a)) := by
  refine ⟨by rw [assignments_of_fits fits,mem_bitWords,List.length_map],(codes_fits ..).mpr ?_⟩
  intro x hx
  simp [value,List.idxOf_lt_length_iff.mpr hx]

private theorem denial_exact (c : Clause Nat) (a : Nat → Bool) :
    (deny c).eval a = true ↔ ¬ Fits a c := by
  classical
  have opposite (l : Literal Nat) : a (flip l).1 = (flip l).2 ↔ a l.1 ≠ l.2 := by
    rcases l with ⟨x,s⟩
    cases h : a x <;> cases s <;> simp [flip,h]
  rw [Clause.eval_eq_true_iff]
  constructor
  · rintro ⟨l,hl,h⟩ fit
    obtain ⟨code,seen,rfl⟩ := List.mem_map.mp hl
    exact (opposite code).mp h (fit _ seen)
  · intro no
    by_contra impossible
    apply no
    intro l hl
    by_contra miss
    exact impossible ⟨flip l,List.mem_map_of_mem hl,(opposite l).mpr miss⟩

private theorem rejected_exact {q : Query} (good : TwoSAT.solve (Orientation.checks q.1) = true) (w : Word) :
    rejected (prepareReport q) w = true ↔
      ¬ (∃ a, q.1.eval a = true ∧ Fits a (pins q.2 w)) := by
  let m := TwoSAT.assignment (Orientation.checks q.1)
  let f := q.1 ++ pinRows (pins q.2 w)
  have signed : signedPins (prepareReport q) w = (pins q.2 w).map (PolarityChange.lit m) := by
    simp [signedPins,prepareReport,pins,PolarityChange.lit,List.map_map,Function.comp_def,m]
  have expand : (prepareReport q).1 ++ pinRows (signedPins (prepareReport q) w) =
      PolarityChange.formula m f := by
    rw [signed]
    simp [prepareReport,Orientation.oriented,PolarityChange.formula,PolarityChange.row,
      f,m,pinRows,List.map_map,Function.comp_def]
  have shape : (PolarityChange.formula m f).IsHorn := by
    rw [← expand]
    intro c hc
    rcases List.mem_append.mp hc with old | unit
    · exact Orientation.oriented_horn good _ old
    · obtain ⟨_,_,rfl⟩ := List.mem_map.mp unit
      exact List.length_filter_le _ _
  rw [rejected,expand,Bool.not_eq_true',Bool.eq_false_iff]
  change (¬ HornSAT.solve (PolarityChange.formula m f) = true) ↔ _
  rw [HornSAT.solve_eq_true_iff,and_iff_right shape,PolarityChange.formula_sat]
  simp only [f,CNF.Satisfiable,CNF.eval_append,Bool.and_eq_true,pinRows_exact]

theorem report_exact {q : Query} {g : CNF Nat} (hit : report q = some g) (a : Nat → Bool) :
    g.eval a = true ↔ ∃ d,q.1.eval d = true ∧ Interface.Agrees q.2 d a := by
  unfold report at hit
  split at hit
  next width =>
    split at hit
    next shape =>
      cases hit
      constructor
      · intro all
        let w := q.2.map a
        obtain ⟨seen,agree⟩ := codes_cover q.2 width a
        have possible : rejected (prepareReport q) w ≠ true := by
          intro bad
          have row : deny (pins q.2 w) ∈ table (prepareReport q) :=
            List.mem_map_of_mem (List.mem_filter.mpr ⟨seen,bad⟩)
          exact (denial_exact ..).mp ((CNF.eval_eq_true_iff ..).mp all _ row) agree
        have model : ∃ d,q.1.eval d = true ∧ Fits d (pins q.2 w) := by
          classical
          by_contra no
          exact possible ((rejected_exact shape w).mpr no)
        obtain ⟨d,raw,match_⟩ := model
        refine ⟨d,raw,?_⟩
        intro x hx
        exact ((codes_fits ..).mp match_ x hx).trans (((codes_fits ..).mp agree x hx).symm)
      · rintro ⟨d,raw,agree⟩
        apply (CNF.eval_eq_true_iff ..).mpr
        intro c hc
        obtain ⟨w,seen,rfl⟩ := List.mem_map.mp hc
        have bad := (List.mem_filter.mp seen).2
        apply (denial_exact ..).mpr
        intro impossible
        apply (rejected_exact shape w).mp bad
        exact ⟨d,raw,(codes_fits ..).mpr (fun x hx =>
          (agree x hx).trans ((codes_fits ..).mp impossible x hx))⟩
    next _ => cases hit
  next _ => cases hit

theorem report_shape {q : Query} {g : CNF Nat} (hit : report q = some g) :
    g.length ≤ 4 ∧ ∀ c ∈ g,c.length ≤ 2 ∧ ∀ l ∈ c,l.1 ∈ q.2 := by
  unfold report at hit
  split at hit
  next width =>
    split at hit
    · cases hit
      constructor
      · unfold table
        change (((assignments 2 q.2).filter _).map _).length ≤ 4
        rw [List.length_map]
        exact (List.length_filter_le ..).trans (by rw [assignments_count width]; exact Nat.pow_le_pow_right (by decide) width)
      · intro c hc
        obtain ⟨w,_,rfl⟩ := List.mem_map.mp hc
        refine ⟨by simp only [deny,pins,List.length_map]; exact width,?_⟩
        intro l hl
        obtain ⟨k,u,rfl⟩ := List.mem_map.mp hl
        obtain ⟨x,hx,rfl⟩ := List.mem_map.mp u
        exact hx
    · cases hit
  next _ => cases hit

private theorem ports_mem {f g : CNF Nat} {x : Nat} : x ∈ ports f g ↔ x ∈ f.vars ∧ x ∈ g.vars := by
  simp [ports,List.mem_filter,CNF.mem_distinctVars]

private theorem scope_mem {s : State} {x : Nat} :
    x ∈ scope s ↔ x ∈ s.2.vars ∧ x ∈ CNF.vars s.1.flatten := by
  simp [scope,active,List.mem_filter,CNF.mem_distinctVars]

private theorem notNeeded {c : Clause Nat} (h : Horn.complement c = true) (a : Nat → Bool) : c.eval a = true := by
  obtain ⟨⟨x,s⟩,hl,hr⟩ := List.any_eq_true.mp h
  apply (Clause.eval_eq_true_iff ..).mpr
  by_cases yes : a x = s
  · exact ⟨(x,s),hl,yes⟩
  · exact ⟨flip (x,s),List.contains_iff_mem.mp hr,by cases hx : a x <;> cases s <;> simp_all [flip]⟩

private theorem compact_mem {ns : Names} {s : State} {c : Clause Nat}
    (within : scope s ⊆ ns) (thin : narrow s.2 = true) :
    c ∈ (compact (BinaryCoreSummary.catalog ns) s).2 ↔
      c ∈ GuardPrivate.summary s.2 (scope s) ∧ Horn.complement c = false := by
  have width {c : Clause Nat} (h : c ∈ BinaryCoreSummary.catalog ns) : c.length ≤ 2 :=
    ((BinaryCoreSummary.catalog_spec ..).mp h).1
  constructor
  · intro hc
    obtain ⟨wide,valid⟩ := List.mem_filter.mp hc
    obtain ⟨incl,other⟩ := Bool.and_eq_true_iff.mp valid
    obtain ⟨notTaut,check⟩ := Bool.and_eq_true_iff.mp other
    have good := (clauseCheck_exact ((narrow_iff _).mp thin) c (width wide)).mp check
    have names (l : Literal Nat) (hl : l ∈ c) : l.1 ∈ scope s :=
      List.contains_iff_mem.mp (List.all_eq_true.mp incl l hl)
    refine ⟨List.mem_filter.mpr ⟨(BinaryCoreSummary.catalog_spec ..).mpr ⟨width wide,names⟩,
      (GuardPrivate.rejects_exact ((narrow_iff _).mp thin) c).mpr good⟩,?_⟩
    simpa using notTaut
  · rintro ⟨hc,noTaut⟩
    obtain ⟨raw,valid⟩ := List.mem_filter.mp hc
    obtain ⟨short,inside⟩ := (BinaryCoreSummary.catalog_spec ..).mp raw
    have alpha := (BinaryCoreSummary.catalog_spec ns c).mpr ⟨short,fun _ hl => within (inside _ hl)⟩
    have good := (GuardPrivate.rejects_exact ((narrow_iff _).mp thin) c).mp valid
    refine List.mem_filter.mpr ⟨alpha,Bool.and_eq_true_iff.mpr ⟨?_,?_⟩⟩
    · exact List.all_eq_true.mpr (fun l hl => List.contains_iff_mem.mpr (inside l hl))
    · exact Bool.and_eq_true_iff.mpr ⟨by simp [noTaut],
        (clauseCheck_exact ((narrow_iff _).mp thin) c short).mpr good⟩

theorem compact_width (ns : Names) (s : State) :
    narrow (compact (BinaryCoreSummary.catalog ns) s).2 = true := by
  apply (narrow_iff _).mpr
  exact fun c hc => ((BinaryCoreSummary.catalog_spec ..).mp (List.mem_filter.mp hc).1).1

theorem compact_sublist (rows : CNF Nat) (s : State) : (compact rows s).2.Sublist rows :=
  List.filter_sublist

private theorem vars_mono {a b : Bank} (sub : a ⊆ b) :
    CNF.vars a.flatten ⊆ CNF.vars b.flatten := by
  intro v hv
  obtain ⟨c,hc,z,hz⟩ := CNF.mem_vars.mp hv
  obtain ⟨f,hf,hr⟩ := List.mem_flatten.mp hc
  exact CNF.mem_vars.mpr ⟨c,List.mem_flatten.mpr ⟨f,sub hf,hr⟩,z,hz⟩

private theorem active_mono {a b : State} (sub : a.1 ⊆ b.1) : active a ⊆ active b :=
  fun _ h => CNF.mem_distinctVars.mpr (vars_mono sub (CNF.mem_distinctVars.mp h))

theorem compact_exact {ns : Names} {s : State} (known : active s ⊆ ns) (thin : narrow s.2 = true) :
    (formula (compact (BinaryCoreSummary.catalog ns) s)).Satisfiable ↔ (formula s).Satisfiable := by
  have sub : scope s ⊆ ns := fun x h => known (CNF.mem_distinctVars.mpr (scope_mem.mp h).2)
  have reads (a : Nat → Bool) :
      CNF.eval a (compact (BinaryCoreSummary.catalog ns) s).2 = true ↔
        GuardedCoreProjection.Projects s.2 (scope s) a := by
    rw [← GuardPrivate.summary_exact ((narrow_iff _).mp thin) (fun _ h => (scope_mem.mp h).1),
      CNF.eval_eq_true_iff,CNF.eval_eq_true_iff]
    constructor
    · intro fit c hc
      by_cases taut : Horn.complement c = true
      · exact notNeeded taut a
      · exact fit c ((compact_mem sub thin).mpr ⟨hc,Bool.eq_false_iff.mpr taut⟩)
    · exact fun pass c hc => pass c ((compact_mem sub thin).mp hc).1
  constructor
  · rintro ⟨a,h⟩
    obtain ⟨aFit,projected⟩ := Bool.and_eq_true_iff.mp (by simpa only [formula,CNF.eval_append] using h)
    obtain ⟨d,dFit,same⟩ := (reads a).mp projected
    let merged (x : Nat) := if x ∈ CNF.vars s.1.flatten then a x else d x
    have publicFit : CNF.eval merged s.1.flatten = true :=
      (CNF.eval_congr (fun x hx => show merged x = a x from ite_eq_left hx)).trans aFit
    have privateFit : s.2.eval merged = true := by
      refine (CNF.eval_congr (τ := d) (fun x hx => ?_)).trans dFit
      by_cases readsName : x ∈ CNF.vars s.1.flatten
      · exact (ite_eq_left readsName).trans (same x (scope_mem.mpr ⟨hx,readsName⟩)).symm
      · exact ite_eq_right readsName
    exact ⟨merged,by simp only [formula,CNF.eval_append,Bool.and_eq_true]; exact ⟨publicFit,privateFit⟩⟩
  · rintro ⟨a,h⟩
    obtain ⟨fit,body⟩ := Bool.and_eq_true_iff.mp (by simpa only [formula,CNF.eval_append] using h)
    refine ⟨a,?_⟩
    simp only [formula,CNF.eval_append,Bool.and_eq_true]
    exact ⟨fit,(reads a).mpr ⟨a,body,fun _ _ => rfl⟩⟩

private theorem append_width {a b : CNF Nat} (ha : narrow a = true) (hb : ∀ c ∈ b,c.length ≤ 2) :
    narrow (a ++ b) = true := by
  apply (narrow_iff _).mpr
  intro c hc
  exact (List.mem_append.mp hc).elim ((narrow_iff _).mp ha c) (hb c)

private theorem replace_exact {s : State} {f g : CNF Nat} (seen : f ∈ s.1)
    (hit : report (f,ports f ((s.1.erase f).flatten ++ s.2)) = some g) :
    (formula (s.1.erase f,s.2 ++ g)).Satisfiable ↔ (formula s).Satisfiable := by
  let rest := s.1.erase f
  let outside : CNF Nat := rest.flatten ++ s.2
  have order := (List.perm_cons_erase seen).flatten
  change s.1.flatten.Perm (f ++ rest.flatten) at order
  have eraseEval (a : Nat → Bool) : (formula s).eval a = true ↔ f.eval a = true ∧ outside.eval a = true := by
    have moved : CNF.eval a s.1.flatten = CNF.eval a (f ++ rest.flatten) :=
      Bool.eq_iff_iff.mpr (by simp only [CNF.eval_eq_true_iff,order.mem_iff])
    rw [formula,CNF.eval_append,Bool.and_eq_true,moved,CNF.eval_append,Bool.and_eq_true]
    simp only [outside,CNF.eval_append,Bool.and_eq_true]
    tauto
  have replacedEval (a : Nat → Bool) :
      (formula (rest,s.2 ++ g)).eval a = true ↔ outside.eval a = true ∧ g.eval a = true := by
    simp only [formula,outside,CNF.eval_append,Bool.and_eq_true]
    tauto
  constructor
  · rintro ⟨a,h⟩
    obtain ⟨restModel,message⟩ := (replacedEval a).mp h
    obtain ⟨d,leafModel,agrees⟩ := (report_exact hit a).mp message
    let model (x : Nat) := if x ∈ f.vars then d x else a x
    have leaf : f.eval model = true :=
      (CNF.eval_congr (fun x hx => show model x = d x from ite_eq_left hx)).trans leafModel
    have outsideFit : outside.eval model = true := by
      refine (CNF.eval_congr (τ := a) (fun x hx => ?_)).trans restModel
      by_cases own : x ∈ f.vars
      · exact (ite_eq_left own).trans (agrees x (ports_mem.mpr ⟨own,hx⟩))
      · exact ite_eq_right own
    exact ⟨model,(eraseEval model).mpr ⟨leaf,outsideFit⟩⟩
  · rintro ⟨a,h⟩
    obtain ⟨leaf,restModel⟩ := (eraseEval a).mp h
    exact ⟨a,(replacedEval a).mpr ⟨restModel,(report_exact hit a).mpr ⟨a,leaf,fun _ _ => rfl⟩⟩⟩

theorem attempt_shape {rows : CNF Nat} {s t : State} {f : CNF Nat}
    (hit : attempt rows s f = some t) :
    t.1 = s.1.erase f ∧ t.2.Sublist rows := by
  obtain ⟨g,_,rfl⟩ := Option.map_eq_some_iff.mp hit
  exact ⟨rfl,compact_sublist ..⟩

theorem attempt_exact {ns : Names} {s t : State} {f : CNF Nat} (seen : f ∈ s.1)
    (known : active s ⊆ ns) (thin : narrow s.2 = true)
    (hit : attempt (BinaryCoreSummary.catalog ns) s f = some t) :
    (formula t).Satisfiable ↔ (formula s).Satisfiable := by
  obtain ⟨g,projected,rfl⟩ := Option.map_eq_some_iff.mp hit
  have retained : active (s.1.erase f,s.2 ++ g) ⊆ ns :=
    fun _ h => known (active_mono List.erase_subset h)
  exact (compact_exact retained (append_width thin (fun c hc => (report_shape projected).2 c hc |>.1))).trans
    (replace_exact seen projected)

theorem step_spec {ns : Names} (s : State) (known : active s ⊆ ns) (thin : narrow s.2 = true) :
    let t := step (BinaryCoreSummary.catalog ns) s
    t.1.Sublist s.1 ∧ narrow t.2 = true ∧ ((formula t).Satisfiable ↔ (formula s).Satisfiable) := by
  unfold step
  cases h : s.1.findSome? (attempt (BinaryCoreSummary.catalog ns) s) with
  | none => exact ⟨List.Sublist.refl _,thin,Iff.rfl⟩
  | some t =>
    obtain ⟨f,hf,attempted⟩ := List.exists_of_findSome?_eq_some h
    have bankEq := (attempt_shape attempted).1
    obtain ⟨g,_,eq⟩ := Option.map_eq_some_iff.mp attempted
    exact ⟨bankEq ▸ List.erase_sublist,eq ▸ compact_width ..,attempt_exact hf known thin attempted⟩

theorem step_progress {rows : CNF Nat} {s t : State}
    (picked : s.1.findSome? (attempt rows s) = some t) :
    t.1.length < s.1.length := by
  obtain ⟨f,hf,used⟩ := List.exists_of_findSome?_eq_some picked
  rw [(attempt_shape used).1,List.length_erase_of_mem hf]
  exact Nat.sub_lt (List.length_pos_of_mem hf) (by decide)

private theorem start_width (b : Bank) : narrow (start b).2 = true := by
  apply (narrow_iff _).mpr
  intro c hc
  obtain ⟨f,hf,row⟩ := List.mem_flatten.mp hc
  exact (narrow_iff _).mp (List.mem_filter.mp hf).2 c row

private theorem start_exact (b : Bank) (a : Nat → Bool) : (formula (start b)).eval a = CNF.eval a b.flatten := by
  apply Bool.eq_iff_iff.mpr
  simp only [formula,CNF.eval_append,Bool.and_eq_true,CNF.eval_eq_true_iff]
  constructor
  · rintro ⟨wide,short⟩ c hc
    obtain ⟨f,hf,row⟩ := List.mem_flatten.mp hc
    by_cases small : narrow f = true
    · exact short c (List.mem_flatten.mpr ⟨f,List.mem_filter.mpr ⟨hf,small⟩,row⟩)
    · exact wide c (List.mem_flatten.mpr ⟨f,List.mem_filter.mpr ⟨hf,by simp [Bool.eq_false_iff.mpr small]⟩,row⟩)
  · intro original
    exact ⟨fun c hc => by
      obtain ⟨f,hf,row⟩ := List.mem_flatten.mp hc
      exact original c (List.mem_flatten.mpr ⟨f,(List.mem_filter.mp hf).1,row⟩),
      fun c hc => by
      obtain ⟨f,hf,row⟩ := List.mem_flatten.mp hc
      exact original c (List.mem_flatten.mpr ⟨f,(List.mem_filter.mp hf).1,row⟩)⟩

private theorem repeat_spec (ns : Names) (n : Nat) (s : State)
    (known : active s ⊆ ns) (thin : narrow s.2 = true) :
    let t := ((step (BinaryCoreSummary.catalog ns))^[n]) s
    narrow t.2 = true ∧ ((formula t).Satisfiable ↔ (formula s).Satisfiable) := by
  induction n generalizing s with
  | zero => exact ⟨thin,Iff.rfl⟩
  | succ n ih =>
    change narrow (((step (BinaryCoreSummary.catalog ns))^[n+1]) s).2 = true ∧ _
    rw [Function.iterate_succ_apply]
    obtain ⟨sub,width,eq⟩ := step_spec s known thin
    have still : active (step (BinaryCoreSummary.catalog ns) s) ⊆ ns :=
      fun _ hx => known (active_mono sub.subset hx)
    obtain ⟨endWidth,endEq⟩ := ih _ still width
    exact ⟨endWidth,endEq.trans eq⟩

theorem peel_exact (b : Bank) :
    narrow (peel b).2 = true ∧ ((formula (peel b)).Satisfiable ↔ CNF.Satisfiable b.flatten) := by
  let ns := CNF.distinctVars b.flatten
  let init := compact (BinaryCoreSummary.catalog ns) (start b)
  have known : active (start b) ⊆ ns :=
    fun _ hx => CNF.mem_distinctVars.mpr (vars_mono List.filter_sublist.subset (CNF.mem_distinctVars.mp hx))
  obtain ⟨width,meaning⟩ := repeat_spec ns b.length init known (compact_width ns (start b))
  refine ⟨width,meaning.trans ((compact_exact known (start_width b)).trans ?_)⟩
  simp only [CNF.Satisfiable,start_exact]

theorem peel_catalogue (b : Bank) : (peel b).2.Sublist (catalog b) := by
  have keep (rows : CNF Nat) (n : Nat) (s : State) (small : s.2.Sublist rows) :
      (((step rows)^[n]) s).2.Sublist rows := by
    induction n with
    | zero => exact small
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      let t := ((step rows)^[n]) s
      change (step rows t).2.Sublist rows
      unfold step
      cases h : t.1.findSome? (attempt rows t) with
      | none => exact ih
      | some done =>
        obtain ⟨f,_,hit⟩ := List.exists_of_findSome?_eq_some h
        exact (attempt_shape hit).2
  exact keep (catalog b) b.length (compact (catalog b) (start b)) (compact_sublist ..)

private theorem finish_iff {s : State} (thin : narrow s.2 = true) {b : Bool}
    (done : terminal s = some b) : b = true ↔ (formula s).Satisfiable := by
  unfold terminal at done
  split at done
  · have result : b = true ↔ (formula s).Satisfiable := by
      unfold Leaves.terminal at done
      split at done
      · rename_i shape
        rw [← Option.some.inj done,TwoSAT.solve_eq_true_iff_mem,mem_TwoSAT,and_iff_right ((narrow_iff _).mp shape)]
      · exact ((Orientation.decideHorn_spec (formula s) b).mp done).2
    exact result
  · rename_i no
    cases done
    have noBinary : ¬ s.2.Satisfiable := by
      intro model
      exact no ((TwoSAT.solve_eq_true_iff_mem s.2).mpr ⟨(narrow_iff _).mp thin,model⟩)
    exact ⟨Bool.noConfusion,fun ⟨a,fit⟩ => False.elim (noBinary ⟨a,by
      rw [formula,CNF.eval_append,Bool.and_eq_true] at fit
      exact fit.2⟩)⟩

theorem solve_bank_exact {b : Bank} {out : Bool} (done : solveBank b = some out) :
    out = true ↔ CNF.Satisfiable b.flatten :=
  (finish_iff (peel_exact b).1 done).trans (peel_exact b).2

theorem run_exact {q : Input} {out : Bool} (done : run q = some out) :
    out = true ↔ Feasible q := by
  obtain ⟨b,made,hit⟩ := Option.bind_eq_some_iff.mp done
  exact (solve_bank_exact hit).trans (Leaves.compile_exact made)

def Separate (b : Bank) : Prop :=
  b.Pairwise (fun f g => ∀ x ∈ f.vars,x ∉ g.vars)

private theorem separate_of_sublist {a b : Bank} (sub : a.Sublist b) (disjoint : Separate b) :
    Separate a := List.Pairwise.sublist sub disjoint

private theorem away {b : Bank} (disjoint : Separate b) {f : CNF Nat} (seen : f ∈ b)
    {x : Nat} (inside : x ∈ f.vars) : x ∉ CNF.vars (b.erase f).flatten := by
  have spread : Separate (f :: b.erase f) := ((List.perm_cons_erase seen).pairwise_iff
    (fun h v hv hu => h v hu hv)).mp disjoint
  intro outside
  obtain ⟨c,hc,s,hl⟩ := CNF.mem_vars.mp outside
  obtain ⟨g,hg,hr⟩ := List.mem_flatten.mp hc
  exact (List.pairwise_cons.mp spread).1 g hg x inside (CNF.mem_vars.mpr ⟨c,hr,s,hl⟩)

private theorem member_append_vars {x : Nat} {f g : CNF Nat} :
    x ∈ CNF.vars (f ++ g) ↔ x ∈ f.vars ∨ x ∈ g.vars := by
  constructor
  · rintro h
    obtain ⟨c,hc,b,hl⟩ := CNF.mem_vars.mp h
    exact (List.mem_append.mp hc).elim
      (fun old => .inl (CNF.mem_vars.mpr ⟨c,old,b,hl⟩))
      (fun old => .inr (CNF.mem_vars.mpr ⟨c,old,b,hl⟩))
  · rintro (left | right)
    · obtain ⟨c,hc,b,hl⟩ := CNF.mem_vars.mp left
      exact CNF.mem_vars.mpr ⟨c,List.mem_append_left _ hc,b,hl⟩
    · obtain ⟨c,hc,b,hl⟩ := CNF.mem_vars.mp right
      exact CNF.mem_vars.mpr ⟨c,List.mem_append_right _ hc,b,hl⟩

theorem compact_no_new_name (rows : CNF Nat) (s : State) : (compact rows s).2.vars ⊆ s.2.vars := by
  intro x hx
  obtain ⟨c,hc,b,hl⟩ := CNF.mem_vars.mp hx
  have incl := (Bool.and_eq_true_iff.mp (List.mem_filter.mp hc).2).1
  exact (scope_mem.mp (List.contains_iff_mem.mp (List.all_eq_true.mp incl (x,b) hl))).1

private theorem attempt_no_new_name {s t : State} {rows f : CNF Nat} (disjoint : Separate s.1)
    (seen : f ∈ s.1) (found : attempt rows s f = some t) : t.2.vars ⊆ s.2.vars := by
  obtain ⟨msg,hit,rfl⟩ := Option.map_eq_some_iff.mp found
  intro x hx
  rcases member_append_vars.mp (compact_no_new_name _ _ hx) with old | extra
  · exact old
  · obtain ⟨c,hc,b,hl⟩ := CNF.mem_vars.mp extra
    obtain ⟨inside,outside⟩ := ports_mem.mp (((report_shape hit).2 c hc).2 (x,b) hl)
    exact (member_append_vars.mp outside).resolve_left (away disjoint seen inside)

private theorem exists_report {s : State} {f : CNF Nat} {rows : CNF Nat}
    (small : (ports f ((s.1.erase f).flatten ++ s.2)).length ≤ 2) (horn : Orientation.Renamable f) :
    (attempt rows s f).isSome = true := by
  obtain ⟨mask,valid⟩ := horn
  have ok := (Orientation.solve_checks f).mpr ⟨mask,valid⟩
  simp [attempt,report,small,ok]

theorem separate_total {b : Bank} (disjoint : Separate (banks b))
    (width : ∀ f ∈ banks b,(ports f (start b).2).length ≤ 2)
    (horn : ∀ f ∈ banks b,Orientation.Renamable f) :
    (solveBank b).isSome = true := by
  let rows := catalog b
  let base := start b
  let first := compact rows base
  have exhaust (n : Nat) (s : State) (sub : s.1.Sublist (banks b))
      (names : s.2.vars ⊆ base.2.vars) (count : s.1.length ≤ n) :
      (((step rows)^[n]) s).1 = [] := by
    induction n generalizing s with
    | zero => exact List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero count)
    | succ n ih =>
      rw [Function.iterate_succ_apply]
      cases chosen : s.1.findSome? (attempt rows s) with
      | none =>
        have empty : s.1 = [] := by
          by_contra no
          obtain ⟨f,hf⟩ := List.exists_mem_of_ne_nil _ no
          have inside : ports f ((s.1.erase f).flatten ++ s.2) ⊆ ports f base.2 := by
            intro x hx
            obtain ⟨atF,atRight⟩ := ports_mem.mp hx
            have whereNow := (member_append_vars.mp atRight).resolve_left
              (away (separate_of_sublist sub disjoint) hf atF)
            exact ports_mem.mpr ⟨atF,names whereNow⟩
          have unique : (ports f ((s.1.erase f).flatten ++ s.2)).Nodup :=
            (CNF.nodup_distinctVars f).filter _
          have small := (unique.length_le_of_subset inside).trans (width f (sub.subset hf))
          have hit := exists_report (s := s) (rows := rows) small (horn f (sub.subset hf))
          rw [(List.findSome?_eq_none_iff.mp chosen) f hf] at hit
          cases hit
        have same : step rows s = s := by simp [step,chosen]
        rw [same]
        exact ih _ sub names (by simp [empty])
      | some t =>
        have eq : step rows s = t := by simp [step,chosen]
        rw [eq]
        obtain ⟨f,hf,found⟩ := List.exists_of_findSome?_eq_some chosen
        have bankEq := (attempt_shape found).1
        have short := step_progress chosen
        exact ih _ (bankEq ▸ List.erase_sublist.trans sub)
          (fun _ h => names (attempt_no_new_name (separate_of_sublist sub disjoint) hf found h)) (by omega)
  have empty : (peel b).1 = [] :=
    exhaust b.length first (List.Sublist.refl _) (compact_no_new_name ..) (List.length_filter_le ..)
  have narrowStore := (peel_exact b).1
  unfold solveBank terminal
  by_cases ok : TwoSAT.solve (peel b).2 = true
  · have fEq : formula (peel b) = (peel b).2 := by simp [formula,empty]
    simp only [ite_eq_left ok,Leaves.terminal,fEq,ite_eq_left narrowStore,Option.isSome_some]
  · simp only [ite_eq_right ok,Option.isSome_some]

end CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.TwoPorts
