import ResidualAffineObservationRankPrivateGroupReadings

/-! Joint denial projections add at most the smaller private denial rank
over the exterior board on which both denials are individually feasible. -/
namespace CanonicalResidual.PhaseJoin.AffineObservationRank.Conditioned.Shared.Absorbed.PrivateGroupProjection

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open AffineRows (Eqn Equations Board normalize normalize_board trim_eval clear run run_exact)
open AffineClauseVolume (deny)
open AffineRelativeBasis (holds_append select)
open PrivateGroupMass (directions locked locked_exact homogeneous_locked homogeneous_deny homogeneous_select_length)
open AffineTriangularPivots (cold)
open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors

set_option maxHeartbeats 3500000
set_option maxRecDepth 16000

private def splitStep (ns : List Nat) (v : Nat) (B E : Equations) : Equations :=
  match B.find? (fun e => e.vars.contains v) with
  | none => AffineRows.step ns v E
  | some p => (E.map (clear ns v p))

private theorem splitStep_length (ns : List Nat) (v : Nat) (B E : Equations) :
    (splitStep ns v B E).length ≤ E.length := by
  unfold splitStep
  split
  · exact AffineRows.step_length ..
  · simp

private theorem splitStep_board {ns : List Nat} (v : Nat) {B E : Equations}
    (be : Board ns E) : Board ns (splitStep ns v B E) := by
  unfold splitStep
  split
  · exact AffineRows.step_board v be
  · intro e he
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp he
    unfold clear
    split
    · exact List.filter_sublist
    · exact be r hr

private theorem splitStep_exact (ns : List Nat) (v : Nat) (B E : Equations) (a : Assignment) :
    (AffineRows.step ns v (B ++ E)).Holds a ↔
      (AffineRows.step ns v B ++ splitStep ns v B E).Holds a := by
  cases bp : B.find? (fun e => e.vars.contains v) with
  | some p =>
    simp only [AffineRows.step,splitStep,List.find?_append,bp,Option.some_or,Option.elim_some,
      trim_eval,List.map_append,holds_append]
  | none =>
    cases ep : E.find? (fun e => e.vars.contains v) with
    | none => simp only [AffineRows.step,splitStep,List.find?_append,bp,ep,Option.none_or,Option.elim_none]
    | some p =>
      have kept : B.map (clear ns v p) = B := by
        calc
          B.map (clear ns v p) = B.map id := List.map_congr_left fun e he => by
            have off := List.find?_eq_none.mp bp e he
            simp only [clear,off,Bool.false_eq_true,ite_false,id_eq]
          _ = B := List.map_id _
      simp only [AffineRows.step,splitStep,List.find?_append,bp,ep,Option.none_or,Option.elim_none,
        Option.elim_some,trim_eval,List.map_append,kept,holds_append]

private theorem append_board {ns : List Nat} {B E : Equations} (b : Board ns B) (e : Board ns E) :
    Board ns (B ++ E) :=
  fun r hr => (List.mem_append.mp hr).elim (b r) (e r)

/-- During elimination, pivots already supplied by the base transform each
additional row once. Other pivots act on the additional rows alone. -/
private theorem run_extension {ns gone : List Nat} {B E : Equations}
    (unique : ns.Nodup) (base : Board ns B) (extra : Board ns E) :
    ∃ R : Equations, R.length ≤ E.length ∧
      ∀ a : Assignment, (run ns (B ++ E) gone).Holds a ↔ (run ns B gone ++ R).Holds a := by
  induction gone generalizing B E with
  | nil => exact ⟨E,le_rfl,fun _ => Iff.rfl⟩
  | cons v vs ih =>
    have ll := splitStep_length ns v B E
    obtain ⟨R,sz,law⟩ := ih (AffineRows.step_board v base) (splitStep_board (B := B) v extra)
    refine ⟨R,sz.trans ll,fun a => ?_⟩
    change (run ns (AffineRows.step ns v (B ++ E)) vs).Holds a ↔
      (run ns (AffineRows.step ns v B) vs ++ R).Holds a
    rw [← law]
    rw [run_exact unique (AffineRows.step_board v (append_board base extra)),
      run_exact unique (append_board (AffineRows.step_board v base) (splitStep_board v extra))]
    exact exists_congr fun x => and_congr_right fun _ => splitStep_exact ns v B E x

private theorem normalize_on {ns : List Nat} {F : Equations} (uniq : ns.Nodup)
    (scope : XORSAT.labels F ⊆ ns) (a : Assignment) : (normalize ns F).Holds a ↔ F.Holds a := by
  rw [AffineRows.normalize,trim_eval]
  simp only [AffineSystem.Holds,List.forall_mem_map]
  exact forall_congr' fun e => forall_congr' fun he =>
    AffineRows.canonical_eval e uniq (fun v hv => scope (XORSAT.mem_labels.mpr ⟨e,he,hv⟩)) a

private theorem run_image {ns gone outside : List Nat} {F : Equations}
    (uniq : ns.Nodup) (scope : XORSAT.labels F ⊆ ns)
    (disjoint : ∀ v ∈ outside, v ∉ gone)
    (covers : ∀ v ∈ XORSAT.labels F, v ∉ outside → v ∈ gone) (a : Assignment) :
    (run ns (normalize ns F) gone).Holds a ↔ (image F outside).Holds a := by
  rw [run_exact uniq (normalize_board ns F),image_exact]
  constructor
  · rintro ⟨b,agree,base⟩
    exact ⟨b,(normalize_on uniq scope b).mp base,fun v hv => agree v (disjoint v hv)⟩
  · rintro ⟨b,base,agree⟩
    let z : Assignment := fun v => if v ∈ XORSAT.labels F then b v else a v
    refine ⟨z,?_,(normalize_on uniq scope z).mpr ?_⟩
    · intro v hv
      by_cases named : v ∈ XORSAT.labels F
      · have visible : v ∈ outside := by
          by_contra no
          exact hv (covers v named no)
        simpa [z,named] using agree v visible
      · simp [z,named]
    · intro e he
      have vals : e.vars.map z = e.vars.map b := List.map_congr_left fun v hv =>
        ite_eq_left (XORSAT.mem_labels.mpr ⟨e,he,hv⟩)
      simpa only [AffineEquation.Holds,vals] using base e he

/-- Adding equations before exterior projection costs at most one additional
exterior equation per added row. The base and extension are eliminated together. -/
theorem image_extension (B E : Equations) (outside : List Nat) :
    ∃ R : Equations, R.length ≤ E.length ∧
      ∀ a : Assignment, (image (B ++ E) outside).Holds a ↔
        ((image B outside).Holds a ∧ R.Holds a) := by
  let ns := XORSAT.labels (B ++ E)
  let gone := hidden (B ++ E) outside
  have uniq : ns.Nodup := XORSAT.nodup_labels _
  have baseScope : XORSAT.labels B ⊆ ns := by
    intro v hv
    obtain ⟨e,he,used⟩ := XORSAT.mem_labels.mp hv
    exact XORSAT.mem_labels.mpr ⟨e,List.mem_append_left _ he,used⟩
  have extScope : XORSAT.labels E ⊆ ns := by
    intro v hv
    obtain ⟨e,he,used⟩ := XORSAT.mem_labels.mp hv
    exact XORSAT.mem_labels.mpr ⟨e,List.mem_append_right _ he,used⟩
  have disjoint (v : Nat) (h : v ∈ outside) : v ∉ gone := fun used => (mem_hidden.mp used).2 h
  have covers (v : Nat) (h : v ∈ ns) (no : v ∉ outside) : v ∈ gone := mem_hidden.mpr ⟨h,no⟩
  obtain ⟨R,size,law⟩ := run_extension (gone := gone) uniq (normalize_board ns B) (normalize_board ns E)
  refine ⟨R,size.trans (AffineRows.normalize_length ..),fun a => ?_⟩
  rw [← run_image (F := B ++ E) uniq (fun _ h => h) disjoint covers a,
    ← run_image uniq baseScope disjoint (fun v hv => covers v (baseScope hv)) a,
    ← holds_append,← law,run_exact uniq (normalize_board ns (B ++ E)),
    run_exact uniq (append_board (normalize_board ns B) (normalize_board ns E))]
  refine exists_congr fun x => and_congr_right fun _ => ?_
  rw [normalize_on uniq (fun _ h => h),holds_append,holds_append,normalize_on uniq baseScope,
    normalize_on uniq extScope]

private theorem mix_same (x y : Bool) : x + x + y = y := by cases x <;> cases y <;> rfl

private theorem mix_restore (x y z : Bool) : (x + y + z) + y + z = x := by
  cases x <;> cases y <;> cases z <;> rfl

private theorem transfer_selected {F D : Equations} {outside : List Nat} {seed x y : Assignment}
    (seedD : D.Holds seed) (xF : F.Holds x) (yF : F.Holds y) (seedF : F.Holds seed)
    (same : ∀ v ∈ outside, x v = y v) (yD : D.Holds y)
    (used : (select (locked F outside seed) D).Holds x) : D.Holds x := by
  let z : Assignment := fun v => x v + y v + seed v
  let E := select (locked F outside seed) D
  have sub : E ⊆ D := fun _ h => List.mem_reverse.mp ((AffineRelativeBasis.select_sublist ..).subset h)
  have held : E.Holds z := AffineWidthTwo.mix3 used (fun e he => yD e (sub he)) (fun e he => seedD e (sub he))
  have lockedZ : (locked F outside seed).Holds z := (locked_exact ..).mpr
    ⟨AffineWidthTwo.mix3 xF yF seedF, fun v hv => by simp only [z,same v hv,mix_same]⟩
  have all : D.Holds z := (AffineRelativeBasis.select_exact _ _ _ lockedZ).mp held
  have restored : (fun v => z v + y v + seed v) = x := funext fun v => mix_restore ..
  exact restored ▸ AffineWidthTwo.mix3 all yD seedD

private theorem image_pair_presents {F A D T : Equations} {outside : List Nat} {seed : Assignment}
    (seedF : F.Holds seed) (seedD : D.Holds seed)
    (baseT : ∀ a, T.Holds a → (image (D ++ F) outside).Holds a ∧ (image (A ++ F) outside).Holds a) :
    ∃ R : Equations, R.length ≤ (select (locked F outside seed) D).length ∧
      AffineRelativeBasis.Presents T (image ((A ++ F) ++ D) outside) R := by
  let E := select (locked F outside seed) D
  obtain ⟨R,len,present⟩ := image_extension (A ++ F) E outside
  refine ⟨R,len,fun a ha => ?_⟩
  obtain ⟨right,left⟩ := baseT a ha
  have fromExtension : R.Holds a ↔ (image ((A ++ F) ++ E) outside).Holds a :=
    ((present a).trans (and_iff_right left)).symm
  rw [fromExtension,image_exact,image_exact]
  obtain ⟨y,yAll,yEq⟩ := (image_exact ..).mp right
  obtain ⟨yD,yF⟩ := (holds_append ..).mp yAll
  constructor
  · rintro ⟨x,xAll,xEq⟩
    obtain ⟨xAF,xE⟩ := (holds_append ..).mp xAll
    have xD := transfer_selected seedD ((holds_append ..).mp xAF).2 yF seedF
      (fun v hv => (xEq v hv).trans (yEq v hv).symm) yD xE
    exact ⟨x,(holds_append ..).mpr ⟨xAF,xD⟩,xEq⟩
  · rintro ⟨x,xAll,xEq⟩
    obtain ⟨xAF,xD⟩ := (holds_append ..).mp xAll
    refine ⟨x,(holds_append ..).mpr ⟨xAF,fun e he => xD e ?_⟩,xEq⟩
    exact List.mem_reverse.mp ((AffineRelativeBasis.select_sublist ..).subset he)

def privateDenialRank (F : Equations) (outside : List Nat) (c : Clause Nat) : Nat :=
  (select (directions F outside) (cold (c.map Prod.fst))).length

theorem joint_denial_width_right {F T : Equations} {outside : List Nat} {c d : Clause Nat}
    (baseT : ∀ a, T.Holds a → (image (deny c ++ F) outside).Holds a ∧
      (image (deny d ++ F) outside).Holds a)
    (live : XORSAT.Satisfiable (image (deny (c ++ d) ++ F) outside ++ T)) :
    (select T (image (deny (c ++ d) ++ F) outside)).length ≤ privateDenialRank F outside d := by
  obtain ⟨a,ha⟩ := live
  obtain ⟨joint,_⟩ := (holds_append ..).mp ha
  obtain ⟨seed,seedAll,_⟩ := (image_exact ..).mp joint
  have seedParts : (deny c).Holds seed ∧ (deny d).Holds seed ∧ F.Holds seed := by
    simpa only [deny,List.map_append,holds_append,and_assoc] using seedAll
  have seedLocked : XORSAT.Satisfiable (deny d ++ locked F outside seed) :=
    ⟨seed,(holds_append ..).mpr ⟨seedParts.2.1,(locked_exact ..).mpr ⟨seedParts.2.2,fun _ _ => rfl⟩⟩⟩
  have transfer := homogeneous_select_length seedLocked
  rw [homogeneous_locked,homogeneous_deny] at transfer
  obtain ⟨R,size,present⟩ := image_pair_presents seedParts.2.2 seedParts.2.1
    (fun a h => (baseT a h).symm)
  apply (AffineRelativeBasis.select_minimal T _ R ⟨a,ha⟩ ?_).trans (size.trans_eq transfer.symm)
  intro b hb
  refine (present b hb).trans ?_
  simp only [image_exact,deny,List.map_append,holds_append]
  exact exists_congr fun x => by tauto

theorem joint_denial_width {F T : Equations} {outside : List Nat} {c d : Clause Nat}
    (baseT : ∀ a, T.Holds a → (image (deny c ++ F) outside).Holds a ∧
      (image (deny d ++ F) outside).Holds a)
    (live : XORSAT.Satisfiable (image (deny (c ++ d) ++ F) outside ++ T)) :
    (select T (image (deny (c ++ d) ++ F) outside)).length ≤
      min (privateDenialRank F outside c) (privateDenialRank F outside d) := by
  have same (a : Assignment) : (image (deny (c ++ d) ++ F) outside).Holds a ↔
      (image (deny (d ++ c) ++ F) outside).Holds a := by
    simp only [image_exact,deny,List.map_append,holds_append]
    exact exists_congr fun _ => by tauto
  obtain ⟨a,ha⟩ := live
  have both := (holds_append ..).mp ha
  have swapped : XORSAT.Satisfiable (image (deny (d ++ c) ++ F) outside ++ T) :=
    ⟨a,(holds_append ..).mpr ⟨(same a).mp both.1,both.2⟩⟩
  have bound := joint_denial_width_right (fun a h => (baseT a h).symm) swapped
  have change := AffineRelativeBasis.select_minimal T _ (select T (image (deny (d ++ c) ++ F) outside))
    ⟨a,ha⟩ (fun x hx => (AffineRelativeBasis.select_exact _ _ _ hx).trans (same x).symm)
  exact le_min (change.trans bound) (joint_denial_width_right baseT ⟨a,ha⟩)

open AffineClauseVolume.BoundedOverlap (pairs)

private theorem pair_members {g : CNF Nat} {p : Clause Nat × Clause Nat} (hit : p ∈ pairs g) :
    p.1 ∈ g ∧ p.2 ∈ g := by
  induction g with
  | nil => simp [pairs,AffineClauseVolume.BoundedOverlap.tails] at hit
  | cons c cs ih =>
    rw [AffineClauseVolume.BoundedOverlap.pairs_cons,List.mem_append] at hit
    rcases hit with front | later
    · unfold AffineClauseVolume.BoundedOverlap.fromHead at front
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp front
      exact ⟨List.mem_cons_self,List.mem_cons_of_mem _ hr⟩
    · exact (ih later).imp (List.mem_cons_of_mem _) (List.mem_cons_of_mem _)

theorem obstruction_clause_private_width {F : Equations} {outside : List Nat} {g : CNF Nat}
    {r : Clause Nat} (used : r ∈ (Readings.compile (obstruction F outside g)).2) :
    ∃ c ∈ g, ∃ d ∈ g, r.length ≤ min (privateDenialRank F outside c) (privateDenialRank F outside d) := by
  obtain ⟨E,hE,rfl⟩ := List.mem_map.mp used
  obtain ⟨O,hO,rfl⟩ := List.mem_map.mp hE
  obtain ⟨seen,live⟩ := List.mem_filter.mp hO
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp seen
  obtain ⟨pc,pd⟩ := pair_members hp
  refine ⟨p.1,pc,p.2,pd,?_⟩
  simp only [Readings.row,List.length_map]
  apply joint_denial_width ?_ ((XORSAT.solve_eq_true_iff _).mp live)
  intro a ha
  have each := ((holds_append ..).mp ha).1
  exact ⟨fun e he => each e (List.mem_flatMap.mpr ⟨_,pc,he⟩),
    fun e he => each e (List.mem_flatMap.mpr ⟨_,pd,he⟩)⟩

theorem privateDenialRank_le_length (F : Equations) (outside : List Nat) (c : Clause Nat) :
    privateDenialRank F outside c ≤ c.length := by
  simpa [privateDenialRank,cold] using AffineRelativeBasis.select_length (directions F outside) (cold (c.map Prod.fst))

/-- Width-three source groups stay width-three after the #1792 compilation,
even when the raw projected pair was computed from six denial pins. -/
theorem obstruction_compile_width {width : Nat} {F : Equations} {outside : List Nat} {g : CNF Nat}
    (small : ∀ c ∈ g, c.length ≤ width) {r : Clause Nat}
    (used : r ∈ (Readings.compile (obstruction F outside g)).2) : r.length ≤ width := by
  obtain ⟨c,hc,d,_,le⟩ := obstruction_clause_private_width used
  exact le.trans ((min_le_left ..).trans ((privateDenialRank_le_length ..).trans (small c hc)))

end CanonicalResidual.PhaseJoin.AffineObservationRank.Conditioned.Shared.Absorbed.PrivateGroupProjection

