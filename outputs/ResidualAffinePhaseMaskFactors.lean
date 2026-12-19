import ResidualAffinePhaseTransferExactNative
import ResidualClosedComponentSqueeze
import ResidualScopeGuardFactorDecision

/-! Find components of the ordinary clauses first. An affine board permits
cutting one of these components precisely when restricting a homogeneous move
to that component still gives a homogeneous move. Test the cuts in one batch. -/
namespace CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment AgreesOutside)
open AffineRows (Eqn Equations)
open AffineClauseVolume (Satisfiable)
open TwoTerminal (Names localRows outsideRows mem_local mem_outside)

abbrev Blocks := List Names
abbrev Jobs := List (Names × Eqn)

def restricted (B : Names) (e : Eqn) : Eqn := ⟨e.vars.filter B.contains,false⟩

def clip (B : Names) (d : Assignment) : Assignment := fun v => if v ∈ B then d v else false

def merge (B : Names) (a b : Assignment) : Assignment := fun v => if v ∈ B then b v else a v

def Independent (F : Equations) (B : Names) : Prop :=
  ∀ d : Assignment, (Orbit.kernel F).Holds d → (Orbit.kernel F).Holds (clip B d)

def CanMerge (F : Equations) (B : Names) : Prop :=
  ∀ a b : Assignment, F.Holds a → F.Holds b → F.Holds (merge B a b)

private theorem sum_clip (B vs : Names) (d : Assignment) :
    ((vs.map (clip B d)).sum : Bool) = ((vs.filter B.contains).map d).sum := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    by_cases hv : v ∈ B <;> simp [clip,hv,ih,Bool.zero_eq_false]

theorem restrictions_exact (F : Equations) (B : Names) : Independent F B ↔
    ∀ e ∈ F, ∀ d : Assignment, (Orbit.kernel F).Holds d → (restricted B e).Holds d := by
  constructor
  · intro yes e he d hd
    have row := yes d hd ⟨e.vars,false⟩ (List.mem_map_of_mem he)
    change ((e.vars.map (clip B d)).sum : Bool) = false at row
    rw [sum_clip] at row
    exact row
  · intro all d hd e used
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp used
    change ((r.vars.map (clip B d)).sum : Bool) = false
    rw [sum_clip]
    exact all r hr d hd

private theorem undo (a d : Assignment) : FlipNormalization.xor a (FlipNormalization.xor a d) = d := by
  funext v
  change (a v ^^ (a v ^^ d v)) = d v
  cases a v <;> cases d v <;> rfl

private theorem xor_merge (B : Names) (a b : Assignment) :
    FlipNormalization.xor a (merge B a b) = clip B (FlipNormalization.xor a b) := by
  funext v
  by_cases h : v ∈ B <;> simp [merge,clip,FlipNormalization.xor,h]

theorem independent_merge {F : Equations} {B : Names} (h : Independent F B) : CanMerge F B := by
  intro a b ha hb
  have hd := (Hardness.kernel_xor_exact ha b).mpr hb
  apply (Hardness.kernel_xor_exact ha (merge B a b)).mp
  rw [xor_merge]
  exact h _ hd

theorem independent_iff_merge {F : Equations} {B : Names} (live : XORSAT.Satisfiable F) :
    Independent F B ↔ CanMerge F B := by
  refine ⟨independent_merge,?_⟩
  rintro possible d hd
  obtain ⟨a,ha⟩ := live
  let b := FlipNormalization.xor a d
  have inversion : FlipNormalization.xor a b = d := undo a d
  have hb : F.Holds b := (Hardness.kernel_xor_exact ha b).mp (inversion.symm ▸ hd)
  have step := (Hardness.kernel_xor_exact ha (merge B a b)).mpr (possible a b ha hb)
  rwa [xor_merge,inversion] at step

def jobs (F : Equations) (bs : Blocks) : Jobs :=
  bs.flatMap fun B => F.map fun e => (B,restricted B e)

theorem jobs_count (F : Equations) (bs : Blocks) : (jobs F bs).length = bs.length * F.length := by
  induction bs with
  | nil => simp [jobs]
  | cons B bs ih =>
    simp only [jobs,List.flatMap_cons,List.length_append,List.length_map,List.length_cons,Nat.succ_mul] at ih ⊢
    rw [ih,Nat.add_comm]

def failed (ps : Jobs) (answers : List Bool) : Blocks :=
  (ps.zipIdx.filter fun item => !(answers[item.2]?.getD false)).map fun item => item.1.1

def passes (F : Equations) (bs : Blocks) : Blocks :=
  let requests := jobs F bs
  let result := AffineSharedElimination.run (Orbit.kernel F,requests.map Prod.snd)
  let bad := failed requests result.2
  bs.filter fun B => !bad.contains B

private theorem answer_at {F : Equations} {ps : Jobs} {j : Nat} {p : Names × Eqn}
    (here : ps[j]? = some p) :
    ((AffineSharedElimination.run (Orbit.kernel F,ps.map Prod.snd)).2[j]?.getD false) = true ↔
      ∀ a : Assignment, (Orbit.kernel F).Holds a → p.2.Holds a := by
  have loc : (ps.map Prod.snd)[j]? = some p.2 := by rw [List.getElem?_map,here]; rfl
  have opt (b : Option Bool) : b.getD false = true ↔ b = some true := by
    rcases b with _ | (b | b) <;> decide
  rw [opt,AffineSharedElimination.run_replies]
  simp only [loc,Option.some.injEq]
  exact ⟨fun ⟨e,eq,h⟩ => eq.symm ▸ h,fun h => ⟨_,rfl,h⟩⟩

theorem passes_exact {F : Equations} {bs : Blocks} {B : Names} :
    B ∈ passes F bs ↔ B ∈ bs ∧ Independent F B := by
  unfold passes
  simp only [List.mem_filter,Bool.not_eq_true',Bool.eq_false_iff,restrictions_exact]
  apply and_congr_right
  intro seen
  let requests := jobs F bs
  let responses := (AffineSharedElimination.run (Orbit.kernel F,requests.map Prod.snd)).2
  change ¬ (failed requests responses).contains B = true ↔ _
  constructor
  · intro clean e he
    have added : (B,restricted B e) ∈ requests :=
      List.mem_flatMap.mpr ⟨B,seen,List.mem_map_of_mem he⟩
    obtain ⟨i,loc⟩ := List.mem_iff_getElem?.mp added
    apply (answer_at loc).mp
    by_contra no
    have inList : ((B,restricted B e),i) ∈ requests.zipIdx := List.mem_zipIdx_iff_getElem?.mpr loc
    apply clean ∘ List.contains_iff_mem.mpr
    exact List.mem_map.mpr ⟨((B,restricted B e),i),List.mem_filter.mpr
      ⟨inList,by simpa only [Bool.not_eq_true',Bool.eq_false_iff] using no⟩,rfl⟩
  · intro all rejected
    obtain ⟨⟨⟨b,e⟩,i⟩,inFailed,hB⟩ := List.mem_map.mp (List.contains_iff_mem.mp rejected)
    obtain ⟨onList,no⟩ := List.mem_filter.mp inFailed
    have loc := List.mem_zipIdx_iff_getElem?.mp onList
    obtain ⟨c,_,inside⟩ := List.mem_flatMap.mp (List.mem_of_getElem? loc)
    obtain ⟨r,hr,same⟩ := List.mem_map.mp inside
    have idB : c = B := (congrArg Prod.fst same).trans hB
    have claim : ∀ a : Assignment, (Orbit.kernel F).Holds a → e.Holds a := by
      have eq : restricted B r = e := by simpa only [← idB] using congrArg Prod.snd same
      exact eq ▸ all r hr
    have yes := (answer_at loc).mpr claim
    change !(responses[i]?.getD false) = true at no
    rw [show responses[i]?.getD false = true from yes] at no
    contradiction

def projectAway (q : Query) (hidden : Names) : Query := (AffineRows.project q.1 hidden,q.2)

theorem projectAway_sat (q : Query) (hidden : Names) (disjoint : ∀ v ∈ q.2.vars, v ∉ hidden) :
    Satisfiable (projectAway q hidden) ↔ Satisfiable q := by
  constructor
  · rintro ⟨a,board,formula⟩
    obtain ⟨b,agree,full⟩ := (AffineRows.project_exact q.1 hidden a).mp board
    have same : q.2.eval b = q.2.eval a := CNF.eval_congr (fun v hv => agree v (disjoint v hv))
    exact ⟨b,full,same.trans formula⟩
  · rintro ⟨a,board,model⟩
    exact ⟨a,(AffineRows.project_exact q.1 hidden a).mpr ⟨a,fun _ _ => rfl,board⟩,model⟩

def outsideNames (F : Equations) (B : Names) : Names := (XORSAT.labels F).filter fun v => !B.contains v

def observed (q : Query) : Query := projectAway q (outsideNames q.1 q.2.distinctVars)

theorem observed_sat (q : Query) : Satisfiable (observed q) ↔ Satisfiable q := by
  apply projectAway_sat
  intro v hv
  have named : v ∈ q.2.distinctVars := CNF.mem_distinctVars.mpr hv
  simp [outsideNames,named]

def piece (q : Query) (B : Names) : Query := projectAway (q.1,TwoTerminal.localRows q.2 B) (outsideNames q.1 B)

def rest (q : Query) (bs : Blocks) : Query := projectAway (q.1,outsideRows q.2 bs.flatten) bs.flatten

theorem piece_sat (q : Query) {B : Names} (h : B ∈ ClosedComponentSqueeze.components q.2) :
    Satisfiable (piece q B) ↔ Satisfiable (q.1,TwoTerminal.localRows q.2 B) := by
  apply projectAway_sat
  intro v hv
  obtain ⟨r,hr,b,used⟩ := CNF.mem_vars.mp hv
  have hit : v ∈ B := ClosedComponentSqueeze.components_closed h hr used
  simp [outsideNames,hit]

theorem rest_sat (q : Query) (bs : Blocks) :
    Satisfiable (rest q bs) ↔ Satisfiable (q.1,outsideRows q.2 bs.flatten) := by
  apply projectAway_sat
  intro v hv
  obtain ⟨r,hr,b,used⟩ := CNF.mem_vars.mp hv
  exact (mem_outside.mp hr).2 (v,b) used

theorem overlapping_components {f : CNF Nat} {B C : Names}
    (hb : B ∈ ClosedComponentSqueeze.components f) (hc : C ∈ ClosedComponentSqueeze.components f)
    {v : Nat} (inB : v ∈ B) (inC : v ∈ C) : B = C := by
  let q := ClosedComponentSqueeze.allNames f
  open TwoTerminal.SignedIncidence.Components in
  exact Cofactor.Blocks.overlap_equal (catalogue_ready q) (discover_mem.mp hb) (discover_mem.mp hc) inB inC

private def glue (bs : Blocks) (w : Names → Assignment) (a : Assignment) : Assignment :=
  bs.foldr (fun B t => merge B t (w B)) a

private theorem glue_board {F : Equations} {bs : Blocks} {w : Names → Assignment} {a : Assignment}
    (base : F.Holds a) (pieces : ∀ B ∈ bs, F.Holds (w B)) (cuts : ∀ B ∈ bs, Independent F B) :
    F.Holds (glue bs w a) := by
  induction bs with
  | nil => exact base
  | cons B bs ih =>
    exact independent_merge (cuts B List.mem_cons_self) _ _
      (ih (fun C hc => pieces C (List.mem_cons_of_mem _ hc)) (fun C hc => cuts C (List.mem_cons_of_mem _ hc)))
      (pieces B List.mem_cons_self)

private theorem glue_on {f : CNF Nat} {bs : Blocks} (parts : bs ⊆ ClosedComponentSqueeze.components f)
    {B : Names} (hb : B ∈ bs) {v : Nat} (hv : v ∈ B) (w : Names → Assignment) (a : Assignment) :
    glue bs w a v = w B v := by
  induction bs with
  | nil => exact (List.not_mem_nil hb).elim
  | cons C bs ih =>
    have listed : C ∈ ClosedComponentSqueeze.components f := parts List.mem_cons_self
    by_cases shared : v ∈ C
    · have eq := overlapping_components listed (parts hb) shared hv
      simp [glue,merge,hv,eq]
    · have ht := (List.mem_cons.mp hb).resolve_left (fun eq => shared (eq ▸ hv))
      simpa only [glue,List.foldr_cons,merge,shared,ite_false] using
        ih (fun _ h => parts (List.mem_cons_of_mem _ h)) ht

private theorem glue_off {bs : Blocks} {v : Nat} (outside : v ∉ bs.flatten) (w : Names → Assignment) (a : Assignment) :
    glue bs w a v = a v := by
  induction bs with
  | nil => rfl
  | cons B bs ih =>
    have head : v ∉ B := fun hit => outside (List.mem_flatten.mpr ⟨B,List.mem_cons_self,hit⟩)
    have tail : v ∉ bs.flatten := fun hit => outside (List.mem_append_right _ hit)
    simpa only [glue,List.foldr_cons,merge,head,ite_false] using ih tail

theorem factor_sat (q : Query) (bs : Blocks) (parts : bs ⊆ ClosedComponentSqueeze.components q.2)
    (cuts : ∀ B ∈ bs, Independent q.1 B) : Satisfiable q ↔
    Satisfiable (rest q bs) ∧ ∀ B ∈ bs, Satisfiable (piece q B) := by
  constructor
  · rintro ⟨a,board,clauses⟩
    refine ⟨(rest_sat q bs).mpr ⟨a,board,?_⟩,fun B used => (piece_sat q (parts used)).mpr ⟨a,board,?_⟩⟩
    · exact (CNF.eval_eq_true_iff ..).mpr fun r hr => (CNF.eval_eq_true_iff ..).mp clauses r (mem_outside.mp hr).1
    · exact (CNF.eval_eq_true_iff ..).mpr fun r hr => (CNF.eval_eq_true_iff ..).mp clauses r (mem_local.mp hr).1
  · rintro ⟨tail,pieces⟩
    obtain ⟨base,ba,localFormula⟩ := (rest_sat q bs).mp tail
    classical
    have models (B : Names) (listed : B ∈ bs) : Satisfiable (q.1,TwoTerminal.localRows q.2 B) :=
      (piece_sat q (parts listed)).mp (pieces B listed)
    let w (B : Names) : Assignment := if h : B ∈ bs then Classical.choose (models B h) else base
    have property (B : Names) (inList : B ∈ bs) : q.1.Holds (w B) ∧ (TwoTerminal.localRows q.2 B).eval (w B) = true := by
      simpa only [w,dite_eq_left inList] using Classical.choose_spec (models B inList)
    refine ⟨glue bs w base,glue_board ba (fun B hb => (property B hb).1) cuts,?_⟩
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r hr
    by_cases shared : ∃ B ∈ bs, r ∈ TwoTerminal.localRows q.2 B
    · obtain ⟨B,hB,localRow⟩ := shared
      have same : r.eval (glue bs w base) = r.eval (w B) := Clause.eval_congr fun l hl =>
        glue_on parts hB (ClosedComponentSqueeze.components_closed (parts hB) localRow hl) w base
      exact same.trans ((CNF.eval_eq_true_iff ..).mp (property B hB).2 r localRow)
    · have away : ∀ l ∈ r, l.1 ∉ bs.flatten := by
        intro l hl hit
        obtain ⟨B,hB,there⟩ := List.mem_flatten.mp hit
        exact shared ⟨B,hB,mem_local.mpr ⟨hr,l,hl,there⟩⟩
      have same : r.eval (glue bs w base) = r.eval base := Clause.eval_congr fun l hl => glue_off (away l hl) w base
      exact same.trans ((CNF.eval_eq_true_iff ..).mp localFormula r (mem_outside.mpr ⟨hr,away⟩))

def packets (q : Query) : List Query :=
  let q' := observed q
  let bs := passes q'.1 (ClosedComponentSqueeze.components q'.2)
  rest q' bs :: bs.map (piece q')

theorem packets_sat (q : Query) : Satisfiable q ↔ ∀ p ∈ packets q, Satisfiable p := by
  rw [← observed_sat q]
  let g := observed q
  let bs := passes g.1 (ClosedComponentSqueeze.components g.2)
  have selected (B : Names) (used : B ∈ bs) := passes_exact.mp used
  exact (factor_sat g bs (fun B used => (selected B used).1) (fun B used => (selected B used).2)).trans
    (by simp only [packets,List.forall_mem_cons,List.forall_mem_map,g,bs])

theorem packets_clause {q p : Query} (hp : p ∈ packets q) {r : Row} (hr : r ∈ p.2) : r ∈ q.2 := by
  simp only [packets,List.mem_cons] at hp
  rcases hp with rfl | inParts
  · exact (mem_outside.mp hr).1
  · obtain ⟨b,_,rfl⟩ := List.mem_map.mp inParts
    exact (mem_local.mp hr).1

local notation "collect" => CanonicalResidual.PinSummary.ExteriorScope.GuardFactor.collect

def packetSolve (q : Query) : Option Bool :=
  collect ((packets q).map AffineClauseVolume.BoundedOverlap.solve)

theorem packetSolve_exact {q : Query} {b : Bool} (hit : packetSolve q = some b) :
    b = true ↔ Satisfiable q := by
  unfold packetSolve CanonicalResidual.PinSummary.ExteriorScope.GuardFactor.collect at hit
  let rs := (packets q).map AffineClauseVolume.BoundedOverlap.solve
  by_cases no : rs.any (· == some false) = true
  · have bit : false = b := by simpa [rs,no] using hit
    obtain ⟨o,listed,bad⟩ := List.any_eq_true.mp no
    obtain ⟨p,used,rfl⟩ := List.mem_map.mp listed
    have absent : ¬ Satisfiable q := fun sat => Bool.false_ne_true
      ((AffineClauseVolume.BoundedOverlap.solve_exact (beq_iff_eq.mp bad)).mpr ((packets_sat q).mp sat p used))
    simp [← bit,absent]
  · by_cases yes : rs.all (· == some true) = true
    · have bit : true = b := by simpa [rs,no,yes] using hit
      have present : Satisfiable q := (packets_sat q).mpr fun p used =>
        (AffineClauseVolume.BoundedOverlap.solve_exact
          (beq_iff_eq.mp (List.all_eq_true.mp yes _ (List.mem_map_of_mem used)))).mp rfl
      simp [← bit,present]
    · simp [rs,no,yes] at hit

theorem short_packet_ready (p : Query) (number : p.2.length ≤ 2) (width : ∀ r ∈ p.2, r.length ≤ 3) :
    (AffineClauseVolume.BoundedOverlap.solve p).isSome = true := by
  have shallow : AffineClauseVolume.BoundedOverlap.shallow p = true := by
    apply (AffineClauseVolume.BoundedOverlap.shallow_exact _).mpr
    obtain ⟨F,cs⟩ := p
    rcases cs with _ | ⟨r,_ | ⟨s,_ | ⟨t,tail⟩⟩⟩
    · simp [AffineClauseVolume.BoundedOverlap.AtMostTwo]
    · simp [AffineClauseVolume.BoundedOverlap.AtMostTwo]
    · simp [AffineClauseVolume.BoundedOverlap.AtMostTwo]
    · simp at number
  have fits : AffineClauseVolume.fits p = true := List.all_eq_true.mpr fun r hr => decide_eq_true (width r hr)
  cases live : XORSAT.solve p.1 <;> simp [AffineClauseVolume.BoundedOverlap.solve,live,fits,shallow]

theorem packetSolve_ready (q : Query) (small : ∀ p ∈ packets q, p.2.length ≤ 2)
    (width : ∀ r ∈ q.2, r.length ≤ 3) : (packetSolve q).isSome = true := by
  unfold packetSolve CanonicalResidual.PinSummary.ExteriorScope.GuardFactor.collect
  let rs := (packets q).map AffineClauseVolume.BoundedOverlap.solve
  by_cases no : rs.any (· == some false) = true
  · simp [rs,no]
  · have yes : rs.all (· == some true) = true := by
      apply List.all_eq_true.mpr
      intro o listed
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp listed
      have ready := short_packet_ready p (small p hp) (fun _ hr => width _ (packets_clause hp hr))
      cases answer : AffineClauseVolume.BoundedOverlap.solve p with
      | none => simp [answer] at ready
      | some bit =>
        cases bit with
        | true => simp
        | false =>
          exact (no (List.any_eq_true.mpr ⟨_,List.mem_map_of_mem hp,by simp [answer]⟩)).elim
    simp [rs,no,yes]

def solve (q : Query) : Option Bool := (packetSolve q).orElse fun _ => AffineClauseVolume.BoundedOverlap.solve q

theorem solve_exact {q : Query} {b : Bool} (hit : solve q = some b) : b = true ↔ Satisfiable q := by
  cases h : packetSolve q with
  | none => exact AffineClauseVolume.BoundedOverlap.solve_exact (by simpa [solve,h] using hit)
  | some a =>
    have eq : a = b := by simpa [solve,h] using hit
    exact eq ▸ packetSolve_exact h

theorem solve_retains {q : Query} {b : Bool} (seen : AffineClauseVolume.BoundedOverlap.solve q = some b) :
    solve q = some b := by
  cases h : packetSolve q with
  | none => simpa [solve,h] using seen
  | some a =>
    have eq : a = b := Bool.eq_iff_iff.mpr ((packetSolve_exact h).trans (AffineClauseVolume.BoundedOverlap.solve_exact seen).symm)
    simp [solve,h,eq]

def tryMask (p : Probe) : Option Bool := solve (compileMixed p)

theorem tryMask_exact {p : Probe} {b : Bool} (hit : tryMask p = some b) : b = true ↔ HasMask p :=
  (solve_exact hit).trans (compileMixed_exact p)

theorem tryMask_ready (p : Probe) (small : ∀ q ∈ packets (compileMixed p), q.2.length ≤ 2) :
    (tryMask p).isSome = true := by
  have ready := packetSolve_ready (compileMixed p) small (fun r hr => (compileMixed_binary p r hr).trans (by decide))
  cases hit : packetSolve (compileMixed p) with
  | none => simp [hit] at ready
  | some b => simp [tryMask,solve,hit]

def prune (p : Probe) : Query :=
  if tryMask p == some true then pinState p.1 p.2.1 (!p.2.2) else p.1

theorem prune_sat (p : Probe) : Satisfiable (prune p) ↔ Satisfiable p.1 := by
  obtain ⟨q,v,b⟩ := p
  unfold prune
  split
  · rename_i test
    exact hasMask_prune ((tryMask_exact (beq_iff_eq.mp test)).mp rfl)
  · rfl

end CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors
