import ResidualAffineBoundarySyndromeRun
import ResidualAffineAdaptiveOrbitNative
import ResidualAffineDisjointCoverNative

/-! Eliminate affine bridge constraints using translations certified on the local affine boards. -/
namespace CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded.Boundary.Cover.Raw.Discovery.Partial.Syndrome.Repair

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open AffineRows (Eqn Equations)
open AffineClauseVolume (Satisfiable deny deny_exact)
open AffineRelativeBasis (holds_append)
open AffineTriangularPivots (Homogeneous cold cold_exact zero_model)
local notation "translate" => FlipNormalization.xor

set_option maxHeartbeats 1400000

def liveDenial (F : Equations) (c : Clause Nat) : Bool := XORSAT.solve (deny c ++ F)

theorem liveDenial_exact (F : Equations) (c : Clause Nat) :
    liveDenial F c = true ↔ ∃ a : Assignment, F.Holds a ∧ c.eval a = false := by
  simp only [liveDenial,XORSAT.solve_eq_true_iff,XORSAT.Satisfiable,holds_append,deny_exact]
  exact exists_congr fun _ => and_comm

def liveNames (p : State) : List Nat :=
  (p.2.filter (liveDenial p.1)).flatMap (List.map Prod.fst)

def directions (p : State) : Equations := Adaptive.Orbit.kernel p.1 ++ cold (liveNames p)

theorem kernel_exact (F : Equations) (d : Assignment) :
    (Adaptive.Orbit.kernel F).Holds d ↔ ∀ e ∈ F, ((e.vars.map d).sum : Bool) = false := by
  simp only [Adaptive.Orbit.kernel,AffineSystem.Holds,List.forall_mem_map,AffineEquation.Holds]

private theorem literal_stable {a d : Assignment} (l : Literal Nat) (zero : d l.1 = false) :
    l.eval (translate a d) = l.eval a := by simp [Literal.eval,FlipNormalization.xor,zero]

private theorem clause_stable {a d : Assignment} (c : Clause Nat)
    (zero : ∀ v ∈ c.map Prod.fst, d v = false) : c.eval (translate a d) = c.eval a := by
  induction c with
  | nil => rfl
  | cons l c ih =>
    simp only [List.map_cons,List.forall_mem_cons] at zero
    rw [Clause.eval_cons,Clause.eval_cons,literal_stable l zero.1,ih zero.2]

private theorem false_read {c : Clause Nat} {l : Literal Nat} {a : Assignment}
    (used : l ∈ c) (denied : c.eval a = false) : a l.1 = !l.2 := by
  have pins := (deny_exact c a).mpr denied
  exact (AffineClauseVolume.pin_holds a _).mp (pins _ (List.mem_map_of_mem used))

theorem directions_exact (p : State) (d : Assignment) :
    (directions p).Holds d ↔
      (Adaptive.Orbit.kernel p.1).Holds d ∧
      ∀ c ∈ p.2, ∀ a : Assignment, p.1.Holds a → c.eval (translate a d) = c.eval a := by
  simp only [directions,holds_append,cold_exact,AffineTriangularPivots.sameAt]
  constructor
  · rintro ⟨linear,fixed⟩
    refine ⟨linear,?_⟩
    intro c member a base
    by_cases live : liveDenial p.1 c = true
    · apply clause_stable
      exact fun v hv => fixed v (List.mem_flatMap.mpr ⟨c,List.mem_filter.mpr ⟨member,live⟩,hv⟩)
    · have moved := AffineTriangularPivots.xor_board base ((kernel_exact p.1 d).mp linear)
      have always (w : Assignment) (model : p.1.Holds w) : c.eval w = true := by
        exact Bool.eq_true_of_not_eq_false fun no => live ((liveDenial_exact ..).mpr ⟨w,model,no⟩)
      rw [always _ moved,always _ base]
  · rintro ⟨linear,stable⟩
    refine ⟨linear,?_⟩
    intro v used
    obtain ⟨c,hc,hv⟩ := List.mem_flatMap.mp used
    obtain ⟨member,lit⟩ := List.mem_filter.mp hc
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hv
    obtain ⟨a,base,no⟩ := (liveDenial_exact ..).mp lit
    have before := false_read hl no
    have after := false_read hl ((stable c member a base).trans no)
    change (a l.1 ^^ d l.1) = !l.2 at after
    rw [← before] at after
    cases ha : a l.1 <;> cases hd : d l.1 <;> simp_all

theorem directions_zero (p : State) : Homogeneous (directions p) := by
  intro e used
  rcases List.mem_append.mp used with left | right
  · obtain ⟨r,_,rfl⟩ := List.mem_map.mp left
    rfl
  · obtain ⟨v,_,rfl⟩ := List.mem_map.mp right
    rfl

theorem directions_preserve {p : State} {a d : Assignment} (base : AffineUnitPropagation.Holds p a)
    (allowed : (directions p).Holds d) : AffineUnitPropagation.Holds p (translate a d) := by
  have h := (directions_exact p d).mp allowed
  refine ⟨AffineTriangularPivots.xor_board base.1 ((kernel_exact ..).mp h.1),?_⟩
  rw [CNF.eval_eq_true_iff] at ⊢
  have body := base.2
  rw [CNF.eval_eq_true_iff] at body
  exact fun c use => (h.2 c use a base.1).trans (body c use)

def family (ps : List State) : Equations := ps.flatMap directions

theorem family_zero (ps : List State) : Homogeneous (family ps) := by
  intro e he
  obtain ⟨p,_,mem⟩ := List.mem_flatMap.mp he
  exact directions_zero p e mem

theorem family_preserve {ps : List State} {a d : Assignment} (h : JointFit ps a)
    (allowed : (family ps).Holds d) : JointFit ps (translate a d) := by
  intro p hp
  exact directions_preserve (h p hp) fun e he => allowed e (List.mem_flatMap.mpr ⟨p,hp,he⟩)

def tagValue (v : Nat) : Nat := 2*v

def tagDirection (v : Nat) : Nat := 2*v+1

def tagRow (tag : Nat → Nat) (e : Eqn) : Eqn := ⟨e.vars.map tag,e.rhs⟩

def correctRow (e : Eqn) : Eqn := ⟨e.vars.map tagValue ++ e.vars.map tagDirection,e.rhs⟩

def twoCopies (F D : Equations) : Equations := F.map correctRow ++ D.map (tagRow tagDirection)

def hidden (F D : Equations) : List Nat := (XORSAT.labels (F ++ D)).map tagDirection

def liftPair (a d : Assignment) (v : Nat) : Bool := if v % 2 = 0 then a (v/2) else d (v/2)

private theorem lift_value (a d : Assignment) (v : Nat) : liftPair a d (tagValue v) = a v := by
  have hp : tagValue v % 2 = 0 := by unfold tagValue; omega
  have hv : tagValue v / 2 = v := by unfold tagValue; omega
  simp only [liftPair,hp,ite_true,hv]

private theorem lift_direction (a d : Assignment) (v : Nat) : liftPair a d (tagDirection v) = d v := by
  have hp : ¬ tagDirection v % 2 = 0 := by unfold tagDirection; omega
  have hv : tagDirection v / 2 = v := by unfold tagDirection; omega
  simp only [liftPair,hp,ite_false,hv]

private theorem tagRow_exact (tag : Nat → Nat) (e : Eqn) (a : Assignment) :
    (tagRow tag e).Holds a ↔ e.Holds (fun v => a (tag v)) := by
  simp only [tagRow,AffineEquation.Holds,List.map_map,Function.comp_def]

private theorem correctRow_exact (e : Eqn) (z : Assignment) :
    (correctRow e).Holds z ↔ e.Holds (translate (fun v => z (tagValue v)) (fun v => z (tagDirection v))) := by
  change ((e.vars.map tagValue ++ e.vars.map tagDirection).map z).sum = e.rhs ↔
    ((e.vars.map fun v => z (tagValue v) + z (tagDirection v)).sum : Bool) = e.rhs
  simp only [List.map_append,List.sum_append,List.map_map,Function.comp_def,List.sum_map_add]

theorem twoCopies_exact (F D : Equations) (z : Assignment) : (twoCopies F D).Holds z ↔
    F.Holds (translate (fun v => z (tagValue v)) (fun v => z (tagDirection v))) ∧
    D.Holds (fun v => z (tagDirection v)) := by
  rw [twoCopies,holds_append]
  simp only [AffineSystem.Holds,List.forall_mem_map,correctRow_exact,tagRow_exact]

def projected (F D : Equations) : Equations := AffineRows.project (twoCopies F D) (hidden F D)

def relax (F D : Equations) : Equations := (projected F D).map (tagRow (· / 2))

private theorem visible_even {F D : Equations} {e : Eqn} {v : Nat}
    (he : e ∈ projected F D) (hv : v ∈ e.vars) : v % 2 = 0 := by
  have label := XORSAT.mem_labels.mp ((AffineRows.project_board (twoCopies F D) (hidden F D) e he).subset hv)
  obtain ⟨r,hr,inRow⟩ := label
  have hiddenOf {x : Nat} {t : Eqn} (whereRow : t ∈ F ∨ t ∈ D) (hx : x ∈ t.vars) :
      tagDirection x ∈ hidden F D :=
    List.mem_map_of_mem (XORSAT.mem_labels.mpr ⟨t,List.mem_append.mpr whereRow,hx⟩)
  have never : v ∉ hidden F D := fun h => AffineRows.project_omits (twoCopies F D) (hidden F D) h e he hv
  rcases List.mem_append.mp hr with first | second
  · obtain ⟨t,ht,rfl⟩ := List.mem_map.mp first
    rcases List.mem_append.mp inRow with left | right
    · obtain ⟨x,_,rfl⟩ := List.mem_map.mp left
      unfold tagValue
      omega
    · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp right
      exact (never (hiddenOf (Or.inl ht) hx)).elim
  · obtain ⟨t,ht,rfl⟩ := List.mem_map.mp second
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp inRow
    exact (never (hiddenOf (Or.inr ht) hx)).elim

theorem relax_exact (F D : Equations) (a : Assignment) : (relax F D).Holds a ↔
    ∃ d : Assignment, D.Holds d ∧ F.Holds (translate a d) := by
  let base := liftPair a (fun _ => false)
  have decode : (relax F D).Holds a ↔ (projected F D).Holds base := by
    simp only [relax,AffineSystem.Holds,List.forall_mem_map,tagRow_exact]
    refine forall_congr' fun e => forall_congr' fun he => ?_
    unfold AffineEquation.Holds
    have eq : e.vars.map (fun v => a (v/2)) = e.vars.map base :=
      List.map_congr_left fun v hv => by simp [base,liftPair,visible_even he hv]
    rw [eq]
  rw [decode]
  change (AffineRows.project (twoCopies F D) (hidden F D)).Holds base ↔ _
  rw [AffineRows.project_exact]
  constructor
  · rintro ⟨z,same,models⟩
    obtain ⟨fit,dir⟩ := (twoCopies_exact F D z).mp models
    refine ⟨fun v => z (tagDirection v),dir,?_⟩
    intro e he
    have eq : e.vars.map (translate a (fun v => z (tagDirection v))) =
        e.vars.map (translate (fun v => z (tagValue v)) (fun v => z (tagDirection v))) := by
      apply List.map_congr_left
      intro v _
      have out : tagValue v ∉ hidden F D := by
        intro h
        obtain ⟨w,_,hw⟩ := List.mem_map.mp h
        unfold tagValue tagDirection at hw
        omega
      simp only [FlipNormalization.xor,show z (tagValue v) = a v from (same _ out).trans (lift_value a _ v)]
    unfold AffineEquation.Holds
    rw [eq]
    exact fit e he
  · rintro ⟨d,dir,fit⟩
    let fixed : Assignment := fun w => if w ∈ XORSAT.labels (F ++ D) then d w else false
    have onLabels (e : Eqn) (he : e ∈ F ∨ e ∈ D) (v : Nat) (hv : v ∈ e.vars) :
        fixed v = d v := by
      simp [fixed,XORSAT.mem_labels.mpr ⟨e,List.mem_append.mpr he,hv⟩]
    refine ⟨liftPair a fixed,?_,?_⟩
    · intro v out
      by_cases even : v % 2 = 0
      · simp [liftPair,base,even]
      · have eq : tagDirection (v/2) = v := by unfold tagDirection; omega
        have offLabel : v/2 ∉ XORSAT.labels (F ++ D) := fun h => out (eq ▸ List.mem_map_of_mem h)
        simp [liftPair,base,even,fixed,offLabel]
    · apply (twoCopies_exact F D _).mpr
      simp only [lift_value,lift_direction]
      constructor
      · intro e he
        have eq : e.vars.map (translate a fixed) = e.vars.map (translate a d) := by
          apply List.map_congr_left
          intro v hv
          simp only [FlipNormalization.xor,onLabels e (Or.inl he) v hv]
        unfold AffineEquation.Holds
        rw [eq]
        exact fit e he
      · intro e he
        have eq : e.vars.map fixed = e.vars.map d := List.map_congr_left (onLabels e (Or.inr he))
        unfold AffineEquation.Holds
        rw [eq]
        exact dir e he


theorem relax_support {F D : Equations} {ns : List Nat} (within : Support.Local ns F) :
    Support.Local ns (relax F D) := by
  intro e he v hv
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp he
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hv
  have even := visible_even hr hw
  obtain ⟨t,ht,used⟩ := XORSAT.mem_labels.mp
    ((AffineRows.project_board (twoCopies F D) (hidden F D) r hr).subset hw)
  have evenTag {x : Nat} (bad : tagDirection x % 2 = 0) : False := by unfold tagDirection at bad; omega
  rcases List.mem_append.mp ht with first | second
  · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp first
    rcases List.mem_append.mp used with left | right
    · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp left
      have eq : tagValue x / 2 = x := by unfold tagValue; omega
      exact eq.symm ▸ within q hq hx
    · obtain ⟨x,_,rfl⟩ := List.mem_map.mp right
      exact (evenTag even).elim
  · obtain ⟨q,_,rfl⟩ := List.mem_map.mp second
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp used
    exact (evenTag even).elim

def reduce (p : Plan) : Plan :=
  (AffineRelativeBasis.select (mergeBoards p.2) (relax p.1 (family p.2)),p.2)


theorem zero_width_iff (p : Plan) (live : XORSAT.Satisfiable (mergeBoards p.2)) :
    (reduce p).1 = [] ↔ ∀ a : Assignment, (mergeBoards p.2).Holds a →
      ∃ d : Assignment, (family p.2).Holds d ∧ p.1.Holds (translate a d) := by
  let base := mergeBoards p.2
  let changeBoard := relax p.1 (family p.2)
  change AffineRelativeBasis.select base changeBoard = [] ↔ _
  constructor
  · intro empty a ha
    have selected : (AffineRelativeBasis.select base changeBoard).Holds a := by simp [empty,AffineSystem.Holds]
    exact (relax_exact ..).mp ((AffineRelativeBasis.select_exact base changeBoard a ha).mp selected)
  · intro possible
    have implied (a : Assignment) (ha : base.Holds a) : changeBoard.Holds a :=
      (relax_exact ..).mpr (possible a ha)
    obtain ⟨a,ha⟩ := live
    have consistent : XORSAT.Satisfiable (changeBoard ++ base) :=
      ⟨a,(holds_append ..).mpr ⟨implied a ha,ha⟩⟩
    have same : AffineRelativeBasis.Presents base changeBoard [] := by
      intro w hw
      exact ⟨fun _ => implied w hw,fun _ => by simp [AffineSystem.Holds]⟩
    exact List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero
      (AffineRelativeBasis.select_minimal base changeBoard [] consistent same))

def Fits (p : Plan) : Prop := ∃ a : Assignment, JointFit p.2 a ∧ p.1.Holds a

theorem reduce_exact (p : Plan) : Fits (reduce p) ↔ Fits p := by
  have basis (a : Assignment) (h : JointFit p.2 a) := AffineRelativeBasis.select_exact
    (mergeBoards p.2) (relax p.1 (family p.2)) a
      (fun e mem => let ⟨q,hq,he⟩ := List.mem_flatMap.mp mem; (h q hq).1 e he)
  change (∃ a, JointFit p.2 a ∧ (reduce p).1.Holds a) ↔ _
  constructor
  · rintro ⟨a,ha,board⟩
    obtain ⟨d,hd,fit⟩ := (relax_exact ..).mp ((basis a ha).mp board)
    exact ⟨translate a d,family_preserve ha hd,fit⟩
  · rintro ⟨a,ha,fit⟩
    have same : translate a (fun _ => false) = a := by funext v; simp [FlipNormalization.xor]
    exact ⟨a,ha,(basis a ha).mpr ((relax_exact ..).mpr ⟨fun _ => false,zero_model (family_zero _),same.symm ▸ fit⟩)⟩

theorem reduce_support {p : Plan} (within : Support.Local (scope (p.2.map Prod.snd)) p.1) :
    Support.Local (scope ((reduce p).2.map Prod.snd)) (reduce p).1 := by
  intro e he v hv
  have sub := AffineRelativeBasis.select_sublist (mergeBoards p.2) (relax p.1 (family p.2))
  exact relax_support within e (List.mem_reverse.mp (sub.subset he)) hv

theorem reach_fits {p : Plan} (localScope : StateScope p.2) (apart : Apart (p.2.map Prod.snd))
    (within : Support.Local (scope (p.2.map Prod.snd)) p.1) :
    Reach p.1 (Local p.1) p.2 (target p.1) ↔ Fits p := by
  rw [local_reach _ _ localScope apart]
  exact exists_congr fun a => and_congr_right fun _ => signature_full within a

theorem prepare_shape (q : State) :
    let p := makePlan (trim q)
    StateScope p.2 ∧ Apart (p.2.map Prod.snd) ∧ Support.Local (scope (p.2.map Prod.snd)) p.1 := by
  let s := trim q
  let p := makePlan s
  have names : p.2.map Prod.snd = parts s.2 := by simp [p,makePlan,projectBoards,List.map_map,Function.comp_def]
  refine ⟨?_,names.symm ▸ parts_apart s.2,?_⟩
  · intro block member
    obtain ⟨f,_,rfl⟩ := List.mem_map.mp member
    exact fun _ he _ hv => Separator.leftBoard_support he hv
  · intro e he v hv
    have sub := AffineRelativeBasis.select_sublist (mergeBoards p.2) s.1
    have source := trim_covers_live q e (List.mem_reverse.mp (sub.subset he)) hv
    exact names.symm ▸ scope_source _ source

theorem prepare_fits (q : State) : Fits (makePlan (trim q)) ↔ Satisfiable q := by
  let s := trim q
  let p := makePlan s
  have h := prepare_shape q
  have within : Support.Local (scope (parts s.2)) s.1 :=
    fun e he v hv => scope_source _ (trim_covers_live q e he hv)
  have perm : (parts s.2).flatten.Perm s.2 := parts_cover s.2
  have sat : Satisfiable (s.1,(parts s.2).flatten) ↔ Satisfiable s := by
    apply exists_congr
    intro a
    simp only [CNF.eval_eq_true_iff,perm.mem_iff]
  have old : Satisfiable s ↔ Satisfiable q :=
    ⟨fun ⟨a,on⟩ => let ⟨w,old,_⟩ := (trim_exact q a).mp on; ⟨w,old⟩,
      fun ⟨a,on⟩ => ⟨a,(trim_exact q a).mpr ⟨a,on,fun _ _ => rfl⟩⟩⟩
  exact (reach_fits h.1 h.2.1 h.2.2).symm.trans
    ((bridge_reach (parts_apart s.2) within).trans (sat.trans old))

attribute [local irreducible] makePlan trim Reach relax family AffineRelativeBasis.select in
theorem reduced_reach (q : State) :
    let r := reduce (makePlan (trim q))
    Reach r.1 (Local r.1) r.2 (target r.1) ↔ Satisfiable q := by
  let p : Plan := makePlan (trim q)
  change Reach (reduce p).1 (Local (reduce p).1) (reduce p).2 (target (reduce p).1) ↔ Satisfiable q
  have h : StateScope p.2 ∧ Apart (p.2.map Prod.snd) ∧ Support.Local (scope (p.2.map Prod.snd)) p.1 :=
    prepare_shape q
  have within : Support.Local (scope ((reduce p).2.map Prod.snd)) (reduce p).1 :=
    reduce_support (p := p) h.2.2
  exact (reach_fits (p := reduce p) h.1 h.2.1 within).trans
    ((reduce_exact p).trans (prepare_fits q))

def tryPlan (cap : Nat) (p : Plan) : Option Bool :=
  let r := reduce p
  if r.1.length < p.1.length then inspect cap r else none

def tryDirect (cap : Nat) (q : State) : Option Bool := tryPlan cap (makePlan (trim q))

attribute [local irreducible] makePlan trim inspect Reach reduce in
theorem tryDirect_exact {cap : Nat} {q : State} {b : Bool} (ok : tryDirect cap q = some b) :
    b = true ↔ Satisfiable q := by
  simp only [tryDirect,tryPlan] at ok
  split at ok
  · exact (inspect_exact (p := reduce (makePlan (trim q))) ok).trans (reduced_reach q)
  · contradiction

end CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded.Boundary.Cover.Raw.Discovery.Partial.Syndrome.Repair
