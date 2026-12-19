import ResidualProbeSharedSeedPairCoverSignedInteractionSourceTorsoContextAffineLocalRankConsensusAliasSaturationContextComponentNative
import ResidualProbeSharedSeedPairCoverSignedInteractionSourceTorsoContextAffineLocalRankConsensusAliasSaturationRawImage
import ResidualProbeSharedSeedPairCoverSignedInteractionSourceTorsoContextAffineLocalRankTablesFullProjection

/-! A shared-pivot family with exterior equality paths and exponentially many exterior stamps. -/
namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation.Raw.ContextComponent.Star

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM
open SourceBackdoor (Names)
open PhaseJoin
open PhaseJoin.Cofactor
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch
open TwoTerminal.SignedIncidence.Components (discover_mem discover_nodup)

set_option maxHeartbeats 700000
attribute [local irreducible] AffineWidthTwo.replace AffineFrameConsequences.hull Raw.decode

def left (i : Nat) : Nat := 3*i+2
def right (i : Nat) : Nat := 3*i+3
def relay (i : Nat) : Nat := 3*i+4

def gate (i : Nat) : AffineCertificate.Gate := (left i,right i,0,false)
def row (i : Nat) : AffineEquation Nat := AffineCertificate.equation (gate i)

def wires (i : Nat) : CNF Nat :=
  [[(left i,false),(relay i,true)],[(left i,true),(relay i,false)],
    [(right i,false),(relay i,true)],[(right i,true),(relay i,false)]]

def frame (n : Nat) : CNF Nat :=
  [(0,true),(1,true)] :: (List.range n).flatMap wires

def gates (n : Nat) : List AffineCertificate.Gate := (List.range n).map gate
def formula (n : Nat) : CNF Nat := AffineScopedImage.reify (gates n) (frame n)
def source (n : Nat) : XORSAT.System := (AffineScopedImage.repeated (gates n)).dedup
def support (n : Nat) : Names := 0 :: (List.range n).flatMap (fun i => [left i,right i])
def free (n : Nat) : Names := 0 :: (List.range n).map left
def norm (n : Nat) : XORSAT.System := AffineRows.normalize (XORSAT.labels (source n)) (source n)

theorem binary_frame (n : Nat) : ProjectedPins.Binary (frame n) := by
  intro r used
  rcases List.mem_cons.mp used with rfl | rest
  · decide
  · obtain ⟨i,_,h⟩ := List.mem_flatMap.mp rest
    simp only [wires,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> exact le_rfl

theorem formula_width (n : Nat) : ∀ r ∈ formula n, r.length ≤ 3 := by
  intro r used
  rcases List.mem_append.mp used with parity | ordinary
  · obtain ⟨g,hg,hr⟩ := List.mem_flatMap.mp parity
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hg
    simp only [gate,AffineCertificate.rows,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> exact le_rfl
  · exact (binary_frame n _ ordinary).trans (by decide)

theorem formula_size (n : Nat) : (formula n).length = 8*n+1 := by
  have count (xs : List Nat) (f : Nat → CNF Nat) (four : ∀ i, (f i).length = 4) :
      (xs.flatMap f).length = 4*xs.length := by
    induction xs with
    | nil => rfl
    | cons i xs ih => simp only [List.flatMap_cons,List.length_append,List.length_cons,four,ih]; omega
  change (((List.range n).map gate).flatMap AffineCertificate.rows ++
    ([(0,true),(1,true)] :: (List.range n).flatMap wires)).length = _
  rw [List.flatMap_map]
  simp only [List.length_append,List.length_cons]
  rw [count _ (fun i => AffineCertificate.rows (gate i)) (fun _ => rfl),
    count _ wires (fun _ => rfl),List.length_range]
  omega

private theorem frame_eval (n : Nat) (a : Nat → Bool) :
    (frame n).eval a = true ↔ (a 0 = true ∨ a 1 = true) ∧
      ∀ i < n, a (left i) = a (relay i) ∧ a (right i) = a (relay i) := by
  have clause (p q : Bool) :
      ((p = false ∨ q = true) ∧ (p = true ∨ q = false)) ↔ p = q := by
    cases p <;> cases q <;> decide
  rw [CNF.eval_eq_true_iff]
  simp only [frame,List.forall_mem_flatMap,List.mem_range,wires,List.forall_mem_cons,
    List.not_mem_nil,false_implies,implies_true,and_true,Clause.eval_cons,Clause.eval_nil,
    Bool.or_false,Bool.or_eq_true,Literal.eval_eq_true_iff]
  constructor
  · intro ⟨guard,wiresHold⟩
    refine ⟨guard,fun i hi => ?_⟩
    obtain ⟨ll,lr,rl,rr⟩ := wiresHold i hi
    exact ⟨(clause _ _).mp ⟨ll,lr⟩,(clause _ _).mp ⟨rl,rr⟩⟩
  · intro ⟨guard,copiesHold⟩
    refine ⟨guard,fun i hi => ?_⟩
    obtain ⟨leftCopy,rightCopy⟩ := copiesHold i hi
    exact ⟨((clause _ _).mpr leftCopy).1,((clause _ _).mpr leftCopy).2,
      ((clause _ _).mpr rightCopy).1,((clause _ _).mpr rightCopy).2⟩

private theorem mem_source {n : Nat} {e : AffineEquation Nat} :
    e ∈ source n ↔ ∃ i < n, e = row i := by
  simp only [source,List.mem_dedup,AffineScopedImage.repeated,List.mem_flatMap,List.mem_replicate,
    gates,List.mem_map,List.mem_range]
  constructor
  · rintro ⟨_,⟨i,hi,rfl⟩,_,he⟩
    exact ⟨i,hi,he⟩
  · rintro ⟨i,hi,rfl⟩
    exact ⟨gate i,⟨i,hi,rfl⟩,by decide,rfl⟩

private theorem row_vars (i : Nat) : (row i).vars = [left i,right i,0] := rfl

private theorem row_unique (i : Nat) : (row i).vars.Nodup := by
  simp [row_vars,left,right]

private theorem mem_support {n v : Nat} :
    v ∈ support n ↔ v = 0 ∨ ∃ i < n, v = left i ∨ v = right i := by
  simp [support,List.mem_flatMap]

private theorem support_in_frame {n v : Nat} (seen : v ∈ support n) : v ∈ (frame n).vars := by
  rcases mem_support.mp seen with rfl | ⟨i,hi,rfl | rfl⟩
  · exact CNF.mem_vars.mpr ⟨_,List.mem_cons_self,true,List.mem_cons_self⟩
  · exact CNF.mem_vars.mpr ⟨[(left i,false),(relay i,true)],List.mem_cons_of_mem _
      (List.mem_flatMap.mpr ⟨i,List.mem_range.mpr hi,by simp [wires]⟩),false,List.mem_cons_self⟩
  · exact CNF.mem_vars.mpr ⟨[(right i,false),(relay i,true)],List.mem_cons_of_mem _
      (List.mem_flatMap.mpr ⟨i,List.mem_range.mpr hi,by simp [wires]⟩),false,List.mem_cons_self⟩

private theorem labels_eq {n v : Nat} (live : 0 < n) : v ∈ XORSAT.labels (source n) ↔ v ∈ support n := by
  constructor
  · intro h
    obtain ⟨e,he,hv⟩ := XORSAT.mem_labels.mp h
    obtain ⟨i,hi,rfl⟩ := mem_source.mp he
    simp only [row_vars,List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl
    · exact mem_support.mpr (.inr ⟨i,hi,.inl rfl⟩)
    · exact mem_support.mpr (.inr ⟨i,hi,.inr rfl⟩)
    · exact mem_support.mpr (.inl rfl)
  · intro h
    rcases mem_support.mp h with rfl | ⟨i,hi,rfl | rfl⟩
    · exact XORSAT.mem_labels.mpr ⟨row 0,mem_source.mpr ⟨0,live,rfl⟩,by simp [row_vars]⟩
    · exact XORSAT.mem_labels.mpr ⟨row i,mem_source.mpr ⟨i,hi,rfl⟩,by simp [row_vars]⟩
    · exact XORSAT.mem_labels.mpr ⟨row i,mem_source.mpr ⟨i,hi,rfl⟩,by simp [row_vars]⟩

private theorem project_shape {n : Nat} (live : 0 < n) :
    LocalRank.project (Raw.decode (formula n)) [] = (norm n,frame n) := by
  rw [formula,Raw.decode_reify _ _ (binary_frame n)]
  change AffineAbsorption.project ((source n,frame n),[]) = (norm n,frame n)
  have hidden : AffineAbsorption.hidden ((source n,frame n),[]) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro v hv
    simp [support_in_frame ((labels_eq live).mp hv)]
  simp [AffineAbsorption.project,hidden,norm,AffineRows.project,AffineRows.run]

private theorem normalized_vars {n : Nat} {i : Nat} (hi : i < n) (v : Nat) :
    v ∈ (AffineRows.canonical (XORSAT.labels (source n)) (row i)).vars ↔ v ∈ (row i).vars := by
  rw [AffineRows.canonical,List.mem_filter,AffineRows.coefficient_mem _ (row_unique i)]
  simp only [List.contains_iff_mem]
  exact ⟨And.right,fun h => ⟨XORSAT.mem_labels.mpr ⟨row i,mem_source.mpr ⟨i,hi,rfl⟩,h⟩,h⟩⟩

private theorem mem_normalized {n : Nat} {e : AffineEquation Nat} :
    e ∈ norm n ↔ ∃ i < n, e = AffineRows.canonical (XORSAT.labels (source n)) (row i) := by
  simp only [norm,AffineRows.normalize,AffineRows.trim,List.mem_dedup,List.mem_filter,List.mem_map]
  constructor
  · rintro ⟨⟨r,hr,rfl⟩,_⟩
    obtain ⟨i,hi,rfl⟩ := mem_source.mp hr
    exact ⟨i,hi,rfl⟩
  · rintro ⟨i,hi,rfl⟩
    refine ⟨⟨row i,mem_source.mpr ⟨i,hi,rfl⟩,rfl⟩,?_⟩
    have pivot := (normalized_vars hi 0).mpr (by simp [row_vars])
    unfold AffineRows.nontrivial
    cases h : (AffineRows.canonical (XORSAT.labels (source n)) (row i)).vars with
    | nil => simp [h] at pivot
    | cons x xs => rfl

private theorem normalized_labels {n v : Nat} (live : 0 < n) :
    v ∈ XORSAT.labels (norm n) ↔ v ∈ support n := by
  rw [← labels_eq live]
  constructor
  · intro h
    obtain ⟨e,he,hv⟩ := XORSAT.mem_labels.mp h
    obtain ⟨i,hi,rfl⟩ := mem_normalized.mp he
    exact XORSAT.mem_labels.mpr ⟨row i,mem_source.mpr ⟨i,hi,rfl⟩,(normalized_vars hi _).mp hv⟩
  · intro h
    obtain ⟨e,he,hv⟩ := XORSAT.mem_labels.mp h
    obtain ⟨i,hi,rfl⟩ := mem_source.mp he
    exact XORSAT.mem_labels.mpr ⟨_,mem_normalized.mpr ⟨i,hi,rfl⟩,(normalized_vars hi _).mpr hv⟩

private theorem incidence_labels {f : XORSAT.System} {v : Nat} :
    v ∈ (incidence f).vars ↔ v ∈ XORSAT.labels f := by
  rw [CNF.mem_vars,XORSAT.mem_labels]
  constructor
  · rintro ⟨r,hr,t,ht⟩
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hr
    obtain ⟨w,hw,literal⟩ := List.mem_map.mp ht
    have eq : w = v := congrArg Prod.fst literal
    exact ⟨e,he,eq ▸ hw⟩
  · rintro ⟨e,he,hv⟩
    exact ⟨_,List.mem_map_of_mem he,true,List.mem_map_of_mem (f := fun w => (w,true)) hv⟩

theorem one_site {n : Nat} (live : 0 < n) :
    ∃ b, sites (norm n) = [b] ∧ ∀ v, v ∈ b ↔ v ∈ support n := by
  have axis : 0 ∈ (incidence (norm n)).vars :=
    incidence_labels.mpr ((normalized_labels live).mpr (mem_support.mpr (.inl rfl)))
  obtain ⟨b,found,pivot⟩ := region_cover axis
  change b ∈ sites (norm n) at found
  have atPivot {e : AffineEquation Nat} (used : e ∈ norm n) : touches b e = true := by
    obtain ⟨i,hi,rfl⟩ := mem_normalized.mp used
    exact List.any_eq_true.mpr ⟨0,(normalized_vars hi 0).mpr (by simp [row_vars]),
      List.contains_iff_mem.mpr pivot⟩
  have all (v : Nat) (present : v ∈ (incidence (norm n)).vars) : v ∈ b := by
    obtain ⟨e,he,hv⟩ := XORSAT.mem_labels.mp (incidence_labels.mp present)
    exact affine_region_closed found he (atPivot he) hv
  have limit (block : Names) (used : block ∈ sites (norm n)) :
      ∀ v ∈ block, v ∈ (incidence (norm n)).vars := by
    intro v hv
    have inner := Blocks.block_scope (discover_mem.mp used) hv
    exact CNF.mem_distinctVars.mp (Blocks.mem_active.mp inner).1
  have uniq (block : Names) (used : block ∈ sites (norm n)) : block = b := by
    obtain ⟨seed,active,eq⟩ := Blocks.block_cases (discover_mem.mp used)
    have seen : seed ∈ block := eq ▸ (Blocks.offer_mem active).mpr (Blocks.reach_active active _).1
    exact region_agree used found seen (all seed (limit _ used seed seen))
  have nodup : (sites (norm n)).Nodup := discover_nodup _
  have single : sites (norm n) = [b] := by
    have bound : (sites (norm n)).length ≤ 1 := nodup.length_le_of_subset (show sites (norm n) ⊆ [b] from
      fun z hz => List.mem_singleton.mpr (uniq z hz))
    generalize eq : sites (norm n) = xs at found bound ⊢
    cases xs with
    | nil => exact (List.not_mem_nil found).elim
    | cons z zs =>
      have zs_eq : zs = [] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at bound; omega)
      subst zs
      simp only [List.mem_singleton] at found
      subst z
      rfl
  exact ⟨b,single,fun v => ⟨fun hv => (normalized_labels live).mp (incidence_labels.mp (limit _ found v hv)),
    fun hv => all v (incidence_labels.mpr ((normalized_labels live).mpr hv))⟩⟩

private theorem row_eval (i : Nat) (a : Nat → Bool) :
    (row i).Holds a ↔ a (left i) + (a (right i) + a 0) = false := by
  simp only [row,gate,AffineCertificate.equation,AffineEquation.Holds,List.map_cons,List.map_nil,
    List.sum_cons,List.sum_nil,add_zero]

private theorem norm_eval (n : Nat) (a : Nat → Bool) :
    (norm n).Holds a ↔ ∀ i < n, (row i).Holds a := by
  rw [norm,AffineRows.normalize_eval]
  exact ⟨fun h i hi => h _ (mem_source.mpr ⟨i,hi,rfl⟩),
    fun h e he => by obtain ⟨i,hi,rfl⟩ := mem_source.mp he; exact h i hi⟩

private theorem component_whole {n : Nat} {b : Names} (same : ∀ v, v ∈ b ↔ v ∈ support n) :
    ComponentBinary.component (norm n) b = norm n := by
  apply List.filter_eq_self.mpr
  intro e he
  obtain ⟨i,hi,rfl⟩ := mem_normalized.mp he
  exact List.any_eq_true.mpr ⟨0,(normalized_vars hi 0).mpr (by simp [row_vars]),
    List.contains_iff_mem.mpr ((same 0).mpr (mem_support.mpr (.inl rfl)))⟩

private theorem no_constants (n : Nat) : ComponentBinary.constants (norm n) = [] := by
  apply List.filter_eq_nil_iff.mpr
  intro e he
  obtain ⟨i,hi,rfl⟩ := mem_normalized.mp he
  have seen := (normalized_vars hi 0).mpr (by simp [row_vars])
  cases h : (AffineRows.canonical (XORSAT.labels (source n)) (row i)).vars with
  | nil => simp [h] at seen
  | cons x xs => simp

private def copy (i : Nat) : AffineEquation Nat := ⟨[left i,right i],false⟩
private def copies (n : Nat) : XORSAT.System := (List.range n).map copy
private def fixed : AffineEquation Nat := ⟨[0],false⟩

private theorem copies_eval (n : Nat) (a : Nat → Bool) :
    (copies n).Holds a ↔ ∀ i < n, a (left i) = a (right i) := by
  simp only [copies,AffineSystem.Holds,List.forall_mem_map,List.mem_range,copy,
    AffineEquation.Holds,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
  have same (p q : Bool) : p + q = false ↔ p = q := by cases p <;> cases q <;> decide
  simp only [same]

private theorem copy_replacement {n : Nat} (live : 0 < n) :
    AffineWidthTwo.Equivalent (norm n ++ copies n) (fixed :: copies n) := by
  intro a
  have equation (i : Nat) (equal : a (left i) = a (right i)) :
      (row i).Holds a ↔ a 0 = false := by
    rw [row_eval,equal]
    cases a (right i) <;> cases a 0 <;> decide
  have fix : fixed.Holds a ↔ a 0 = false := by
    simp only [fixed,AffineEquation.Holds,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
  rw [AffineRelativeBasis.holds_append,norm_eval,copies_eval]
  change ((∀ i < n, (row i).Holds a) ∧ (∀ i < n, a (left i) = a (right i))) ↔
    AffineSystem.Holds ([fixed] ++ copies n) a
  rw [AffineRelativeBasis.holds_append,copies_eval]
  simp only [AffineSystem.Holds,List.forall_mem_singleton,fix]
  exact ⟨fun ⟨rows,eqs⟩ => ⟨(equation 0 (eqs 0 live)).mp (rows 0 live),eqs⟩,
    fun ⟨pin,eqs⟩ => ⟨fun i hi => (equation i (eqs i hi)).mpr pin,eqs⟩⟩

private theorem copied_component {n : Nat} {b : Names} (live : 0 < n)
    (same : ∀ v, v ∈ b ↔ v ∈ support n) :
    (translate (norm n) (onBlock (frameFacts (frame n)) b)).1 = [] := by
  have thin : AffineWidthTwo.Narrow (copies n) := by
    intro e he
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp he
    exact le_rfl
  apply translate_with_local_facts (used := copies n) (binary_frame n) thin
  · intro e he
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp he
    have seen : (copy i).vars ⊆ support n := by
      intro v hv
      simp only [copy,List.mem_cons,List.not_mem_nil,or_false] at hv
      exact mem_support.mpr (.inr ⟨i,List.mem_range.mp hi,hv⟩)
    exact ⟨fun _ h => support_in_frame (seen h),fun v h => (same v).mpr (seen h)⟩
  · intro a model
    apply (copies_eval n a).mpr
    intro i hi
    have paths := (frame_eval n a).mp model |>.2 i hi
    exact paths.1.trans paths.2.symm
  · refine ⟨fixed :: copies n,?_,copy_replacement live⟩
    intro e he
    rcases List.mem_cons.mp he with rfl | used
    · decide
    · exact thin _ used

theorem context_removes_board {n : Nat} (live : 0 < n) :
    (compress (Raw.decode (formula n))).1 = [] := by
  obtain ⟨b,found,same⟩ := one_site live
  rw [compress,project_shape live]
  simp [assemble,packets,found,component_whole same,no_constants,copied_component live same]

private def zero : Nat → Bool := fun _ => false
private def leftModel (v : Nat) : Bool := v == 0 || (Decidable.decide (2 ≤ v) && v % 3 == 2)
private def rightModel (v : Nat) : Bool := v % 3 == 0

private theorem base_holds (n : Nat) : (norm n).Holds zero := by
  apply (norm_eval n zero).mpr
  intro i _
  apply (row_eval i zero).mpr
  rfl

private theorem plain_declines {n : Nat} (live : 0 < n) : AffineWidthTwo.replace (norm n) = none := by
  have leftL (i : Nat) : leftModel (left i) = true := by
    have h : (3*i+2) % 3 = 2 := by omega
    simp [leftModel,left,h,show 2 ≤ 3*i+2 by omega]
  have leftR (i : Nat) : leftModel (right i) = false := by
    have h : (3*i+3) % 3 = 0 := by omega
    simp [leftModel,right,h]
  have rightL (i : Nat) : rightModel (left i) = false := by
    have h : (3*i+2) % 3 = 2 := by omega
    simp [rightModel,left,h]
  have rightR (i : Nat) : rightModel (right i) = true := by
    have h : (3*i+3) % 3 = 0 := by omega
    simp [rightModel,right,h]
  have lm : (norm n).Holds leftModel := by
    apply (norm_eval n leftModel).mpr
    intro i _
    rw [row_eval,leftL,leftR,show leftModel 0 = true from rfl]
    decide
  have rm : (norm n).Holds rightModel := by
    apply (norm_eval n rightModel).mpr
    intro i _
    rw [row_eval,rightL,rightR,show rightModel 0 = true from rfl]
    decide
  cases computed : AffineWidthTwo.replace (norm n) with
  | none => rfl
  | some g =>
    obtain ⟨shape,eqv⟩ := (AffineWidthTwo.replace_spec _ _).mp computed
    have narrow : AffineWidthTwo.Narrow g := shape ▸ AffineWidthTwo.consequences_narrow (norm n)
    have majority := AffineWidthTwo.majorityClosed_narrow narrow zero leftModel rightModel
      ((eqv _).mp (base_holds n)) ((eqv _).mp lm) ((eqv _).mp rm)
    have invalid := (row_eval 0 _).mp ((norm_eval n _).mp ((eqv _).mpr majority) 0 live)
    exact ((by decide : ¬ (false + (false + true) = false)) invalid).elim

private theorem plain_shape {n : Nat} (live : 0 < n) :
    ComponentBinary.compress (Raw.decode (formula n)) = (norm n,frame n) := by
  obtain ⟨b,found,same⟩ := one_site live
  rw [ComponentBinary.compress,project_shape live]
  simp [ComponentBinary.packets,found,component_whole same,no_constants,
    ComponentBinary.translate,plain_declines live]

private def lift (a : Nat → Bool) (v : Nat) : Bool :=
  if v = 0 then a 0 else if v = 1 then true else a (left ((v-2)/3))

private theorem lift_left (a : Nat → Bool) (i : Nat) : lift a (left i) = a (left i) := by
  have k : (left i-2)/3 = i := by unfold left; omega
  rw [lift,ite_eq_right (by unfold left; omega),ite_eq_right (by unfold left; omega),k]

private theorem lift_right (a : Nat → Bool) (i : Nat) : lift a (right i) = a (left i) := by
  have k : (right i-2)/3 = i := by unfold right; omega
  rw [lift,ite_eq_right (by unfold right; omega),ite_eq_right (by unfold right; omega),k]

private theorem lift_relay (a : Nat → Bool) (i : Nat) : lift a (relay i) = a (left i) := by
  have k : (relay i-2)/3 = i := by unfold relay; omega
  rw [lift,ite_eq_right (by unfold relay; omega),ite_eq_right (by unfold relay; omega),k]

private theorem lift_frame (n : Nat) (a : Nat → Bool) : (frame n).eval (lift a) = true :=
  (frame_eval n _).mpr ⟨.inr rfl,fun i _ => ⟨(lift_left a i).trans (lift_relay a i).symm,
    (lift_right a i).trans (lift_relay a i).symm⟩⟩

private theorem lift_free {n : Nat} (a : Nat → Bool) {v : Nat} (used : v ∈ free n) :
    lift a v = a v := by
  rcases List.mem_cons.mp used with rfl | someLeft
  · rfl
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp someLeft
    exact lift_left a i

private theorem free_scope (n : Nat) : free n ⊆ support n := by
  intro v hv
  rcases List.mem_cons.mp hv with rfl | someLeft
  · exact mem_support.mpr (.inl rfl)
  · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp someLeft
    exact mem_support.mpr (.inr ⟨i,List.mem_range.mp hi,.inl rfl⟩)

private theorem free_unique (n : Nat) : (free n).Nodup := by
  change (0 :: (List.range n).map left).Nodup
  refine List.nodup_cons.mpr ⟨?_,List.nodup_range.map ?_⟩
  · intro bad
    obtain ⟨i,_,h⟩ := List.mem_map.mp bad
    simp [left] at h
  · intro i j h
    simp only [left] at h
    omega

private theorem exterior_shape {n : Nat} {b : Names} (found : sites (norm n) = [b])
    (same : ∀ v, v ∈ b ↔ v ∈ support n) :
    layout (norm n,frame n) = ([b],frame n) := by
  unfold layout
  change (sites (norm n),cross (sites (norm n)) (frame n)) = _
  rw [found]
  congr 1
  apply List.filter_eq_self.mpr
  intro r used
  simp only [Bool.not_eq_true',Bool.eq_false_iff]
  intro internal
  obtain ⟨block,atBlock,rowInside⟩ := List.any_eq_true.mp internal
  have placed : inside b r = true := (List.mem_singleton.mp atBlock) ▸ rowInside
  rcases List.mem_cons.mp used with rfl | other
  · have guard : 1 ∈ b := inside_mem placed (by simp : (1,true) ∈ ([(0,true),(1,true)] : Clause Nat))
    rcases mem_support.mp ((same 1).mp guard) with h | ⟨i,_,h | h⟩ <;> simp [left,right] at h
  · obtain ⟨i,_,h⟩ := List.mem_flatMap.mp other
    have witness : (relay i,false) ∈ r ∨ (relay i,true) ∈ r := by
      simp only [wires,List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl | rfl | rfl | rfl <;> simp
    have member : relay i ∈ b := witness.elim (inside_mem placed) (inside_mem placed)
    rcases mem_support.mp ((same _).mp member) with h | ⟨j,_,h | h⟩ <;>
      simp only [left,right,relay] at h <;> omega

private theorem ports_all {n : Nat} {b : Names} (same : ∀ v, v ∈ b ↔ v ∈ support n) :
    boundary (frame n).distinctVars b = b := by
  apply List.filter_eq_self.mpr
  intro v hv
  exact List.contains_iff_mem.mpr (CNF.mem_distinctVars.mpr (support_in_frame ((same v).mp hv)))

private theorem exponential_projection {n : Nat} {b : Names} (unique : b.Nodup)
    (scope : free n ⊆ b) : 2^(n+1) ≤ (ProjectedPins.projection (frame n) b).length := by
  let keys := b.filter (free n).contains
  have same : ∀ v, v ∈ keys ↔ v ∈ free n := by
    intro v
    simp only [keys,List.mem_filter,List.contains_iff_mem]
    exact ⟨And.right,fun h => ⟨scope h,h⟩⟩
  have keysUnique : keys.Nodup := unique.filter _
  have size : keys.length = n+1 := by
    have both : keys.length = (free n).length := Nat.le_antisymm
      (keysUnique.length_le_of_subset (fun v => (same v).mp))
      ((free_unique n).length_le_of_subset (fun v => (same v).mpr))
    simpa [free,Nat.add_comm] using both
  have full := Tables.full_projection (binary_frame n) keysUnique
    (fun a => ⟨lift a,lift_frame n a,fun _ hv => lift_free a ((same _).mp hv)⟩)
  have image : ProjectedPins.projection (frame n) keys ⊆
      (ProjectedPins.projection (frame n) b).map (fun row => row.filter fun l => (free n).contains l.1) := by
    intro word found
    obtain ⟨a,model,rfl⟩ := (ProjectedPins.projection_exact (binary_frame n) keys _).mp found
    refine List.mem_map.mpr ⟨b.map (fun v => (v,a v)),(ProjectedPins.projection_exact (binary_frame n) b _).mpr
      ⟨a,model,rfl⟩,?_⟩
    rw [List.filter_map]
    rfl
  rw [←size,← Tables.allStamps_count,←full]
  simpa only [List.length_map] using (ProjectedPins.projection_nodup (frame n) keys).length_le_of_subset image

theorem plain_exterior_exponential {n : Nat} (live : 0 < n) :
    ∃ b ∈ (layout (ComponentBinary.compress (Raw.decode (formula n)))).1,
      2^(n+1) ≤ (ProjectedPins.projection
        (layout (ComponentBinary.compress (Raw.decode (formula n)))).2
        (boundary (layout (ComponentBinary.compress (Raw.decode (formula n)))).2.distinctVars b)).length := by
  obtain ⟨b,found,same⟩ := one_site live
  have unique := region_unique (show b ∈ sites (norm n) by simp [found])
  rw [plain_shape live,exterior_shape found same]
  exact ⟨b,List.mem_cons_self,by
    change 2^(n+1) ≤ (ProjectedPins.projection (frame n) (boundary (frame n).distinctVars b)).length
    rw [ports_all same]
    exact exponential_projection unique (fun v h => (same v).mpr (free_scope n h))⟩

theorem plain_cap_declines {n cap : Nat} (live : 0 < n) (small : cap < 2^(n+1))
    (rank held width : Nat) : ComponentBinary.attempt rank cap held width (formula n) = none := by
  obtain ⟨b,used,count⟩ := plain_exterior_exponential live
  rw [plain_shape live] at used count
  rw [ComponentBinary.attempt,ComponentBinary.attemptMixed,plain_shape live,Saturation.attempt,
    ComponentBinary.collect_none_of_large_projection (binary_frame n) ⟨zero,base_holds n⟩ used (small.trans_le count),
    Option.bind_none]

theorem context_accepts {n : Nat} (live : 0 < n) (held width : Nat) :
    ContextComponent.attempt 0 4 held width (formula n) = some true := by
  let s := Raw.decode (formula n)
  have binary : ProjectedPins.Binary s.2 := by
    change ProjectedPins.Binary (Raw.decode (formula n)).2
    rw [formula,Raw.decode_reify _ _ (binary_frame n)]
    exact binary_frame n
  have thin := compress_binary binary
  have empty : (compress s).1 = [] := context_removes_board live
  have vacancies : (layout (compress s)).1 = [] := by
    change sites (compress s).1 = []
    rw [empty]
    decide +kernel
  obtain ⟨answer,report⟩ := LocalRank.attempt_of_two_ports (k := 0) (cap := 4) thin (by decide)
    (fun b used => (List.not_mem_nil (vacancies ▸ used)).elim)
    (fun b used => (List.not_mem_nil (vacancies ▸ used)).elim)
  have complete := Saturation.attempt_retains (Alias.attempt_retains (Closure.attempt_retains
    (Consensus.attempt_retains (Tables.attempt_retains (held := held) (width := width) report))))
  have verdict : ContextComponent.attempt 0 4 held width (formula n) = some answer := complete
  have model : AffineClauseVolume.Satisfiable s := by
    change AffineClauseVolume.Satisfiable (Raw.decode (formula n))
    rw [formula,Raw.decode_reify _ _ (binary_frame n)]
    refine ⟨lift zero,?_,lift_frame n zero⟩
    intro e he
    obtain ⟨i,hi,rfl⟩ := mem_source.mp he
    rw [row_eval,lift_left,lift_right,show lift zero 0 = false from rfl]
    rfl
  exact verdict.trans (congrArg some ((attempt_exact verdict).mpr ((Raw.decode_sat _).mp model)))

theorem fixed_time_family (held width : Nat) :
    ComputableInPolyTime (ContextComponent.attempt 0 4 held width) encCNF (encOption encBool) ∧
      ∀ n, 0 < n → ContextComponent.attempt 0 4 held width (formula n) = some true :=
  ⟨ContextComponent.attempt_poly 0 4 held width,fun _ live => context_accepts live held width⟩

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation.Raw.ContextComponent.Star
