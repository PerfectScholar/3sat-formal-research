import ResidualAffinePhaseMaskGramAlternationGuardedPairEnvelopeNative
import ResidualPhaseAffineProjectionNative

/-! Project each conditional affine summary before merging it with the other summaries. -/
namespace CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded.Boundary

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Cofactor (Assignment AgreesOutside)
open AffineRows (Equations encSystem)

set_option maxHeartbeats 1450000

def table (frames : List Equations) : Table := frames.map fun F => (F,1)

theorem table_support (frames : List Equations) (a : Assignment) :
    value a (table frames) ≠ 0 ↔ ∃ F ∈ frames, F.Holds a := by
  classical
  have count : value a (table frames) = (frames.filter (fun F => Decidable.decide (F.Holds a))).length := by
    induction frames with
    | nil => simp [table,value]
    | cons F frames ih =>
      have step : table (F :: frames) = [(F,1)] ++ table frames := rfl
      rw [step,value_append,value_single,ih]
      by_cases h : F.Holds a
      · simp [indicator,h]; omega
      · simp [indicator,h]
  rw [count]
  simp only [ne_eq,Int.natCast_eq_zero]
  constructor
  · intro nonempty
    cases h : frames.filter (fun F => Decidable.decide (F.Holds a)) with
    | nil => exact (nonempty (by simp [h])).elim
    | cons F Fs =>
      have member : F ∈ frames.filter (fun F => Decidable.decide (F.Holds a)) := by simp [h]
      obtain ⟨inFrames,on⟩ := List.mem_filter.mp member
      exact ⟨F,inFrames,decide_eq_true_eq.mp on⟩
  · rintro ⟨F,member,on⟩ zero
    have inFilter : F ∈ frames.filter (fun F => Decidable.decide (F.Holds a)) := by simp [member,on]
    exact List.not_mem_nil (List.length_eq_zero_iff.mp zero ▸ inFilter)

def merge (frames : List Equations) : Equations := Envelope.join (table frames)

theorem merge_contains {frames : List Equations} {F : Equations} (member : F ∈ frames)
    {a : Assignment} (on : F.Holds a) : (merge frames).Holds a :=
  Envelope.join_contains _ _ ((table_support frames a).mpr ⟨F,member,on⟩)

theorem merge_least {frames : List Equations} {H : Equations}
    (contains : ∀ F ∈ frames, Nested H F) : Nested H (merge frames) := by
  apply Envelope.join_least
  intro a nz
  obtain ⟨F,member,on⟩ := (table_support frames a).mp nz
  exact contains F member a on

def projectFirst (frames : List Equations) (hidden : List Nat) : Equations :=
  merge (frames.map (fun F => AffineRows.project F hidden))

theorem projected_names {frames : List Equations} {hidden : List Nat} {x : Nat}
    (name : x ∈ Support.names (table (frames.map (fun F => AffineRows.project F hidden)))) :
    x ∉ hidden := by
  obtain ⟨e,he,hx⟩ := XORSAT.mem_labels.mp name
  obtain ⟨entry,member,he⟩ := List.mem_flatMap.mp he
  obtain ⟨F,inProjected,rfl⟩ := List.mem_map.mp member
  obtain ⟨G,_,rfl⟩ := List.mem_map.mp inProjected
  exact fun hiddenName => AffineRows.project_omits G hidden hiddenName e he hx

theorem projectFirst_omits (frames : List Equations) (hidden : List Nat) {x : Nat}
    (removed : x ∈ hidden) : ∀ e ∈ projectFirst frames hidden, x ∉ e.vars := by
  let ts := table (frames.map (fun F => AffineRows.project F hidden))
  change ∀ e ∈ Envelope.join ts, x ∉ e.vars
  cases h : Support.hull ts with
  | none => simp [Envelope.join,h,Envelope.impossible]
  | some H =>
    intro e he hx
    have inHull : e ∈ H := by simpa [Envelope.join,h] using he
    have inNames : x ∈ Support.names ts := ((hull_shape h).1 e inHull).subset hx
    exact projected_names inNames removed

def visibleNames (frames : List Equations) (hidden : List Nat) : List Nat :=
  (Support.names (table frames)).filter fun x => !hidden.contains x

theorem projected_scope (frames : List Equations) (hidden : List Nat) :
    Support.names (table (frames.map (fun F => AffineRows.project F hidden))) ⊆ visibleNames frames hidden := by
  intro x used
  have retained := projected_names used
  obtain ⟨e,he,hx⟩ := XORSAT.mem_labels.mp used
  obtain ⟨entry,member,he⟩ := List.mem_flatMap.mp he
  obtain ⟨F,inProjected,rfl⟩ := List.mem_map.mp member
  obtain ⟨G,original,rfl⟩ := List.mem_map.mp inProjected
  have before : x ∈ XORSAT.labels G := ((AffineRows.project_board G hidden) e he).subset hx
  obtain ⟨g,hg,hx⟩ := XORSAT.mem_labels.mp before
  have gt : (G,1) ∈ table frames := List.mem_map_of_mem original
  exact List.mem_filter.mpr ⟨XORSAT.mem_labels.mpr ⟨g,List.mem_flatMap.mpr ⟨(G,1),gt,hg⟩,hx⟩, by simp [retained]⟩

theorem projectFirst_rows (frames : List Equations) (hidden : List Nat) :
    (projectFirst frames hidden).length ≤ max 1 (visibleNames frames hidden).length := by
  let ts := table (frames.map (fun F => AffineRows.project F hidden))
  change (Envelope.join ts).length ≤ _
  cases h : Support.hull ts with
  | none => simp [Envelope.join,h,Envelope.impossible]
  | some F =>
    have names := (XORSAT.nodup_labels _).length_le_of_subset (projected_scope frames hidden)
    simpa only [Envelope.join,h,Option.getD_some] using
      (hull_shape h).2.trans (names.trans (Nat.le_max_right 1 (visibleNames frames hidden).length))

theorem projectFirst_exact (frames : List Equations) (hidden : List Nat) (a : Assignment) :
    (projectFirst frames hidden).Holds a ↔ (AffineRows.project (merge frames) hidden).Holds a := by
  constructor
  · apply merge_least (frames := frames.map (fun F => AffineRows.project F hidden))
    intro G member b on
    obtain ⟨F,inFrames,rfl⟩ := List.mem_map.mp member
    obtain ⟨c,agree,original⟩ := (AffineRows.project_exact F hidden b).mp on
    exact (AffineRows.project_exact _ _ _).mpr ⟨c,agree,merge_contains inFrames original⟩
  · intro on
    obtain ⟨b,agree,lifted⟩ := (AffineRows.project_exact _ _ _).mp on
    have contains : Nested (projectFirst frames hidden) (merge frames) := by
      apply merge_least
      intro F member c hc
      have projected := (AffineRows.project_exact F hidden c).mpr ⟨c,fun _ _ => rfl,hc⟩
      exact merge_contains (List.mem_map_of_mem member) projected
    intro e he
    have readings : e.vars.map b = e.vars.map a := by
      apply List.map_congr_left
      exact fun x hx => agree x (fun removed => projectFirst_omits frames hidden removed e he hx)
    simpa only [AffineEquation.Holds,readings] using contains b lifted e he

abbrev PairInput := Query × (Nat × Nat)

def pairFrames (p : PairInput) : List Equations :=
  let (q,u,v) := p
  [PairEnvelope.cell q u v false false, PairEnvelope.cell q u v false true,
    PairEnvelope.cell q u v true false, PairEnvelope.cell q u v true true]

def atPair (p : PairInput × List Nat) : Equations := projectFirst (pairFrames p.1) p.2

theorem atPair_exact (p : PairInput × List Nat) (a : Assignment) :
    (atPair p).Holds a ↔ (AffineRows.project (PairEnvelope.atPair p.1.1 p.1.2.1 p.1.2.2) p.2).Holds a :=
  projectFirst_exact (pairFrames p.1) p.2 a

theorem atPair_model (p : PairInput × List Nat) {a : Assignment} (model : AffineUnitPropagation.Holds p.1.1 a) :
    (atPair p).Holds a :=
  (atPair_exact p a).mpr ((AffineRows.project_exact _ _ _).mpr
    ⟨a,fun _ _ => rfl,PairEnvelope.atPair_model p.1.2.1 p.1.2.2 model⟩)

def enrich (p : PairInput × List Nat) : Query := (atPair p ++ p.1.1.1,p.1.1.2)

attribute [local irreducible] atPair in
theorem enrich_exact (p : PairInput × List Nat) (a : Assignment) :
    AffineUnitPropagation.Holds (enrich p) a ↔ AffineUnitPropagation.Holds p.1.1 a := by
  change ((atPair p ++ p.1.1.1).Holds a ∧ p.1.1.2.eval a = true) ↔
    (p.1.1.1.Holds a ∧ p.1.1.2.eval a = true)
  rw [AffineRelativeBasis.holds_append]
  exact ⟨fun ⟨⟨_,base⟩,body⟩ => ⟨base,body⟩,
    fun model => ⟨⟨atPair_model p model,model.1⟩,model.2⟩⟩

private abbrev G := encSystem
private abbrev L := encList G
private abbrev N := encNat
private abbrev H := encList N
private abbrev P := encPair encQuery (encPair N N)

private theorem table_poly : ComputableInPolyTime table L encTable :=
  map ((id' (encIn := G)).prod (const (1 : Int) (encOut := encIntBin)))

attribute [local irreducible] table Envelope.join AffineRows.project in
theorem projectFirst_poly : ComputableInPolyTime (fun p : List Equations × List Nat => projectFirst p.1 p.2)
    (encPair L H) G := by
  have proj := AffineRows.project_poly.comp ((snd (encPair L H) G).prod ((fst (encPair L H) G).snd'))
  exact Envelope.join_poly.comp (table_poly.comp (mapWithInput (fst L H) proj))

attribute [local irreducible] PairEnvelope.cell in
theorem pairFrames_poly : ComputableInPolyTime pairFrames P L := by
  exact cons' (PairEnvelope.cell_poly false false) (cons' (PairEnvelope.cell_poly false true)
    (cons' (PairEnvelope.cell_poly true false) (cons' (PairEnvelope.cell_poly true true) (const ([] : List Equations)))))

attribute [local irreducible] projectFirst pairFrames in
theorem atPair_poly : ComputableInPolyTime atPair (encPair P H) G :=
  projectFirst_poly.comp ((pairFrames_poly.comp (fst P H)).prod (snd P H))

attribute [local irreducible] atPair in
theorem enrich_poly : ComputableInPolyTime enrich (encPair P H) encQuery := by
  let q := (fst P H).fst'
  exact (listAppend' atPair_poly q.fst').prod q.snd'

end CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded.Boundary
