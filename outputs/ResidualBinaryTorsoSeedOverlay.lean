import ResidualBinaryTorsoOverlay

/-! Separate the original binary subformula from the seed-dependent rows. -/
namespace CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.CoverageAnchors.SharedPhases.DoublePhases.SharedTorso.SeedOverlay

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.PinSummary.ExteriorScope
open PropagationRepair (opposite)

set_option maxHeartbeats 1700000

def widePart (f : CNF Nat) : CNF Nat := f.filter (fun r => !(decide (r.length ≤ 2)))

def pins (s : SeedPair) : Clause Nat := [opposite s.1,opposite s.2]

def units (k : Clause Nat) : CNF Nat := k.map fun l => [l]

def Holds (k : Clause Nat) (a : Nat → Bool) : Prop := ∀ l ∈ k,a l.1 = l.2

theorem units_exact (k : Clause Nat) (a : Nat → Bool) :
    (units k).eval a = true ↔ Holds k a := by
  simp only [units,Holds,CNF.eval_eq_true_iff,List.forall_mem_map]
  exact forall_congr' fun l => forall_congr' fun _ => by
    simp [Clause.eval_cons,Clause.eval_nil,Literal.eval]

def overlayFrom (wide : CNF Nat) (s : SeedPair) (k : Clause Nat) : CNF Nat :=
  units (pins s ++ k) ++ BinaryConflict.project (cofactor (wide,s),k)

def overlay (f : CNF Nat) (s : SeedPair) (k : Clause Nat) : CNF Nat := overlayFrom (widePart f) s k

theorem overlay_width (f : CNF Nat) (s : SeedPair) (k : Clause Nat) :
    ∀ r ∈ overlay f s k,r.length ≤ 2 := by
  intro r used
  rcases List.mem_append.mp used with first | last
  · obtain ⟨_,_,rfl⟩ := List.mem_map.mp first
    simp
  · exact BinaryConflict.project_width _ r last

private theorem update_view (k : Clause Nat) {a w : Nat → Bool} (yes : Holds k w) :
    Holds k (fun v => if v ∈ k.map Prod.fst then w v else a v) := by
  intro l hl
  have included : l.1 ∈ k.map Prod.fst := List.mem_map_of_mem hl
  exact (ite_eq_left included).trans (yes l hl)

private theorem strip_preserved (k : Clause Nat) {r : Clause Nat} {a w : Nat → Bool}
    (yes : Holds k w) (model : (BinaryConflict.strip (k,r)).eval a = true) :
    (BinaryConflict.strip (k,r)).eval (fun v => if v ∈ k.map Prod.fst then w v else a v) = true := by
  obtain ⟨l,kept,good⟩ := (Clause.eval_eq_true_iff ..).mp model
  refine (Clause.eval_eq_true_iff ..).mpr ⟨l,kept,?_⟩
  split
  · rename_i fixed
    obtain ⟨q,hq,eq⟩ := List.mem_map.mp fixed
    by_contra missed
    have opp : q = opposite l := by
      have agrees := yes q hq
      rw [eq] at agrees
      have differs : q.2 ≠ l.2 := fun same => missed (agrees.trans same)
      apply Prod.ext
      · exact eq
      · change q.2 = !l.2
        cases a₀ : q.2 <;> cases b₀ : l.2 <;> simp_all
    have notOpp := (List.mem_filter.mp kept).2
    change (!k.contains (opposite l)) = true at notOpp
    rw [← opp,List.contains_iff_mem.mpr hq] at notOpp
    contradiction
  · exact good

private theorem project_preserved (f : CNF Nat) (k : Clause Nat) {a w : Nat → Bool}
    (yes : Holds k w) (model : (BinaryConflict.project (f,k)).eval a = true) :
    (BinaryConflict.project (f,k)).eval (fun v => if v ∈ k.map Prod.fst then w v else a v) = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r used
  obtain ⟨c,_,rfl⟩ := List.mem_map.mp (List.mem_filter.mp used).1
  exact strip_preserved k yes ((CNF.eval_eq_true_iff ..).mp model _ used)

private theorem restrict_pair_split (f : CNF Nat) (s : SeedPair) (r : Clause Nat) :
    r ∈ cofactor (f,s) ↔ r ∈ cofactor (binaryPart f,s) ∨ r ∈ cofactor (widePart f,s) := by
  have cases (r : Clause Nat) : r ∈ f ↔ r ∈ binaryPart f ∨ r ∈ widePart f := by
    by_cases yes : r.length ≤ 2 <;> simp [binaryPart,widePart,yes]
  have lift {f g h : CNF Nat} (hs : ∀ r : Clause Nat,r ∈ f ↔ r ∈ g ∨ r ∈ h)
      (v : Nat) (b : Bool) (r : Clause Nat) :
      r ∈ f.restrict v b ↔ r ∈ g.restrict v b ∨ r ∈ h.restrict v b := by
    constructor
    · intro used
      obtain ⟨q,hq,hno,eq⟩ := CNF.mem_restrict.mp used
      exact ((hs q).mp hq).elim (fun earlier => .inl (CNF.mem_restrict.mpr ⟨q,earlier,hno,eq⟩))
        (fun later => .inr (CNF.mem_restrict.mpr ⟨q,later,hno,eq⟩))
    · intro seen
      rcases seen with first | last
      · obtain ⟨q,hq,hno,eq⟩ := CNF.mem_restrict.mp first
        exact CNF.mem_restrict.mpr ⟨q,(hs q).mpr (.inl hq),hno,eq⟩
      · obtain ⟨q,hq,hno,eq⟩ := CNF.mem_restrict.mp last
        exact CNF.mem_restrict.mpr ⟨q,(hs q).mpr (.inr hq),hno,eq⟩
  exact lift (lift cases _ _) _ _ r

private theorem project_split (f : CNF Nat) (s : SeedPair) (k : Clause Nat) (a : Nat → Bool) :
    (BinaryConflict.project (cofactor (f,s),k)).eval a = true ↔
      (BinaryConflict.project (cofactor (binaryPart f,s),k)).eval a = true ∧
      (BinaryConflict.project (cofactor (widePart f,s),k)).eval a = true := by
  simp only [CNF.eval_eq_true_iff,BinaryConflict.project,List.mem_filter,List.mem_map]
  constructor
  · intro whole
    exact ⟨fun r h => whole r ⟨h.1.imp fun q ⟨seen,eq⟩ => ⟨(restrict_pair_split f s q).mpr (.inl seen),eq⟩,h.2⟩,
      fun r h => whole r ⟨h.1.imp fun q ⟨seen,eq⟩ => ⟨(restrict_pair_split f s q).mpr (.inr seen),eq⟩,h.2⟩⟩
  · rintro ⟨bin,wide⟩ r ⟨⟨q,seen,eq⟩,small⟩
    exact ((restrict_pair_split f s q).mp seen).elim
      (fun h => bin r ⟨⟨q,h,eq⟩,small⟩) (fun h => wide r ⟨⟨q,h,eq⟩,small⟩)

private theorem pin_free (f : CNF Nat) (s : SeedPair) (l : Literal Nat) (used : l ∈ pins s) :
    l.1 ∉ (cofactor (f,s)).vars := by
  simp only [pins,List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with rfl | rfl
  · intro seen
    have names := CNF.vars_restrict_subset
      (List.mem_toFinset.mpr seen :
        s.1.1 ∈ ((cofactor (f,s)).vars.toFinset))
    have inside := (Finset.mem_erase.mp names).2
    exact CNF.notMem_vars_restrict f s.1.1 (!s.1.2) (List.mem_toFinset.mp inside)
  · exact CNF.notMem_vars_restrict _ _ _

private theorem follows_from_project {f : CNF Nat} (width : ∀ r ∈ f,r.length ≤ 2)
    {k : Clause Nat} {a : Nat → Bool}
    (model : (BinaryConflict.project (f,k)).eval a = true) : f.eval a = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r used
  have short : (BinaryConflict.strip (k,r)).length ≤ 2 := (List.length_filter_le ..).trans (width r used)
  have present : BinaryConflict.strip (k,r) ∈ BinaryConflict.project (f,k) :=
    List.mem_filter.mpr ⟨List.mem_map_of_mem used,decide_eq_true short⟩
  obtain ⟨l,hl,yes⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp model _ present)
  exact (Clause.eval_eq_true_iff ..).mpr ⟨l,(List.mem_filter.mp hl).1,yes⟩

private theorem reset_pins (f : CNF Nat) (s : SeedPair) (k : Clause Nat) (a w : Nat → Bool) :
    (BinaryConflict.project (cofactor (f,s),k)).eval
        (fun v => if v ∈ (pins s).map Prod.fst then w v else a v) =
      (BinaryConflict.project (cofactor (f,s),k)).eval a := by
  apply CNF.eval_congr
  intro v used
  apply ite_eq_right
  intro hit
  obtain ⟨l,atPin,rfl⟩ := List.mem_map.mp hit
  obtain ⟨r,hr,b,hb⟩ := CNF.mem_vars.mp used
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp (List.mem_filter.mp hr).1
  exact pin_free f s l atPin (CNF.mem_vars.mpr ⟨q,hq,b,(List.mem_filter.mp hb).1⟩)

theorem projected_sat_iff_overlay {f : CNF Nat} {s : SeedPair} {k : Clause Nat}
    (compatible : ∃ w : Nat → Bool,Holds (pins s ++ k) w) :
    (BinaryConflict.project (cofactor (f,s),k)).Satisfiable ↔
      (binaryPart f ++ overlay f s k).Satisfiable := by
  constructor
  · rintro ⟨a,old⟩
    obtain ⟨w,fixed⟩ := compatible
    have inPins : Holds (pins s) w := fun l hl => fixed l (List.mem_append_left _ hl)
    have inK : Holds k w := fun l hl => fixed l (List.mem_append_right _ hl)
    let a₁ (v : Nat) := if v ∈ k.map Prod.fst then w v else a v
    let a₂ (v : Nat) := if v ∈ (pins s).map Prod.fst then w v else a₁ v
    have now : (BinaryConflict.project (cofactor (f,s),k)).eval a₂ = true :=
      (reset_pins f s k a₁ w).trans (project_preserved _ _ inK old)
    have held : Holds (pins s ++ k) a₂ := by
      intro l hl
      rcases List.mem_append.mp hl with pin | known
      · simp only [a₂,ite_eq_left (List.mem_map_of_mem pin),inPins l pin]
      · by_cases pin : l.1 ∈ (pins s).map Prod.fst
        · exact (ite_eq_left pin).trans (inK l known)
        · exact (ite_eq_right pin).trans (update_view k inK l known)
    have left : a₂ s.1.1 = !s.1.2 := held (opposite s.1) (by simp [pins])
    have right : a₂ s.2.1 = !s.2.2 := held (opposite s.2) (by simp [pins])
    obtain ⟨bin,extra⟩ := (project_split f s k a₂).mp now
    refine ⟨a₂,?_⟩
    rw [CNF.eval_append,Bool.and_eq_true,overlay,overlayFrom,CNF.eval_append,Bool.and_eq_true,units_exact]
    refine ⟨?_,held,extra⟩
    have base := follows_from_project (binary_cofactor_width f s) bin
    rwa [cofactor,CNF.eval_restrict_of_eq right,CNF.eval_restrict_of_eq left] at base
  · rintro ⟨a,model⟩
    rw [CNF.eval_append,Bool.and_eq_true,overlay,overlayFrom,CNF.eval_append,Bool.and_eq_true,units_exact] at model
    obtain ⟨base,held,extra⟩ := model
    have left : a s.1.1 = !s.1.2 := held (opposite s.1) (by simp [pins])
    have right : a s.2.1 = !s.2.2 := held (opposite s.2) (by simp [pins])
    have source : (cofactor (binaryPart f,s)).eval a = true := by
      rwa [cofactor,CNF.eval_restrict_of_eq right,CNF.eval_restrict_of_eq left]
    have known : Holds k a := fun l hl => held l (List.mem_append_right _ hl)
    exact ⟨a,(project_split f s k a).mpr ⟨BinaryConflict.project_of_model source known,extra⟩⟩

theorem cached_rejects_exact {f : CNF Nat} {s : SeedPair} {k : Clause Nat}
    (compatible : ∃ w : Nat → Bool,Holds (pins s ++ k) w) :
    (!Overlay.solve (Overlay.cache (binaryPart f),overlay f s k)) =
      BinaryConflict.rejects (cofactor (f,s),k) := by
  unfold BinaryConflict.rejects
  congr 1
  apply Bool.eq_iff_iff.mpr
  rw [Overlay.solve_exact (binary_width f) (overlay_width f s k),
    TwoSAT.solve_eq_true_iff, and_iff_right (BinaryConflict.project_width _)]
  exact (projected_sat_iff_overlay compatible).symm

private def Explains (f : CNF Nat) (k : Clause Nat) : Prop :=
  ∀ l ∈ k,∃ r ∈ f,l ∈ r ∧ ∀ q ∈ r,q ≠ l → opposite q ∈ k

private theorem step_explains {p : Frame} {k : Clause Nat}
    (inside : k ⊆ p.2) (explain : Explains p.1 k) : Explains p.1 (step (p,k)) := by
  have grows : k ⊆ step (p,k) := by
    intro l used
    exact List.mem_filter.mpr ⟨inside used,Bool.or_eq_true_iff.mpr (.inl (List.contains_iff_mem.mpr used))⟩
  intro l used
  have why : (k.contains l || p.1.any (enables k l)) = true := (List.mem_filter.mp used).2
  rw [Bool.or_eq_true] at why
  rcases why with retained | fresh
  · obtain ⟨r,atSource,atRow,others⟩ := explain l (List.contains_iff_mem.mp retained)
    exact ⟨r,atSource,atRow,fun q seen apart => grows (others q seen apart)⟩
  · obtain ⟨r,atSource,rule⟩ := List.any_eq_true.mp fresh
    have terms := Bool.and_eq_true_iff.mp rule
    refine ⟨r,atSource,List.contains_iff_mem.mp terms.1,?_⟩
    intro q seen apart
    have related := List.all_eq_true.mp terms.2 q seen
    rw [Bool.or_eq_true] at related
    exact grows (List.contains_iff_mem.mp (related.resolve_left (fun h => apart (beq_iff_eq.mp h))))

private theorem collect_explains (p : Frame) : Explains p.1 (collect p) := by
  have loop (n : Nat) : let k := (fun k => step (p,k))^[n] []
      k ⊆ p.2 ∧ Explains p.1 k := by
    induction n with
    | zero => simp [Explains]
    | succ n ih =>
      change (fun k => step (p,k))^[n+1] [] ⊆ p.2 ∧
        Explains p.1 ((fun k => step (p,k))^[n+1] [])
      rw [Function.iterate_succ_apply']
      exact ⟨(step_sublist _).subset,step_explains ih.1 ih.2⟩
  exact (loop p.2.length).2

private theorem collected_live {p : Frame} {l : Literal Nat} (used : l ∈ collect p) :
    l.1 ∈ p.1.vars := by
  obtain ⟨r,atSource,atRow,_⟩ := collect_explains p l used
  exact CNF.mem_vars.mpr ⟨r,atSource,l.2,by simpa using atRow⟩

theorem collected_no_opposition {p : Frame} (clear : conflict (p.1,collect p) = false)
    {l : Literal Nat} (used : l ∈ collect p) : opposite l ∉ collect p := by
  intro opposed
  obtain ⟨r,atSource,_,others⟩ := collect_explains p l used
  have fails : falsified (collect p,r) = true := by
    apply List.all_eq_true.mpr
    intro q atRow
    by_cases eq : q = l
    · exact List.contains_iff_mem.mpr (eq ▸ opposed)
    · exact List.contains_iff_mem.mpr (others q atRow eq)
  have hit : conflict (p.1,collect p) = true := List.any_eq_true.mpr ⟨r,atSource,fails⟩
  rw [clear] at hit
  contradiction

theorem collected_compatible {f : CNF Nat} {s : SeedPair} (apart : s.1.1 ≠ s.2.1) (names : Clause Nat)
    (clear : conflict (cofactor (f,s),collect (cofactor (f,s),names)) = false) :
    ∃ w : Nat → Bool,Holds (pins s ++ collect (cofactor (f,s),names)) w := by
  let k := collect (cofactor (f,s),names)
  let w (v : Nat) := if v = s.1.1 then !s.1.2 else if v = s.2.1 then !s.2.2 else k.contains (v,true)
  have atFirst : w s.1.1 = !s.1.2 := by simp [w]
  have atSecond : w s.2.1 = !s.2.2 := by simp [w,Ne.symm apart]
  refine ⟨w,?_⟩
  intro l used
  rcases List.mem_append.mp used with pinned | known
  · simp only [pins,List.mem_cons,List.not_mem_nil,or_false] at pinned
    rcases pinned with rfl | rfl
    · exact atFirst
    · exact atSecond
  · have live := collected_live (p := (cofactor (f,s),names)) known
    have offFirst : l.1 ≠ s.1.1 := fun eq => pin_free f s (opposite s.1) (by simp [pins]) (eq ▸ live)
    have offSecond : l.1 ≠ s.2.1 := fun eq => pin_free f s (opposite s.2) (by simp [pins]) (eq ▸ live)
    simp only [w,ite_eq_right offFirst,ite_eq_right offSecond]
    obtain ⟨v,b⟩ := l
    cases b
    · exact Bool.eq_false_iff.mpr
        (fun yes => collected_no_opposition (p := (cofactor (f,s),names)) clear known (List.contains_iff_mem.mp yes))
    · exact List.contains_iff_mem.mpr known

theorem cached_report_rejects {f : CNF Nat} {s : SeedPair} (apart : s.1.1 ≠ s.2.1) (names : Clause Nat)
    (clear : conflict (cofactor (f,s),collect (cofactor (f,s),names)) = false) :
    (!Overlay.solve (Overlay.cache (binaryPart f),overlay f s (collect (cofactor (f,s),names)))) =
      (BinaryConflict.report ((f,names),s)).2.2 := by
  rw [cached_rejects_exact (collected_compatible apart names clear)]
  change _ = (conflict (cofactor (f,s),collect (cofactor (f,s),names)) || _)
  rw [clear,Bool.false_or]

abbrev Prepared := Overlay.Cache × CNF Nat × Frame

def prepare (f : CNF Nat) : Prepared :=
  (Overlay.cache (binaryPart f),widePart f,(f,vocabulary f))

def denied (p : Prepared × SeedPair) : Bool :=
  let ((table,wide,source),s) := p
  if s.1.1 == s.2.1 then (BinaryConflict.report (source,s)).2.2
  else if static table.1 s then true
  else
    let cof := cofactor (source.1,s)
    let known := collect (cof,source.2)
    if conflict (cof,known) then true
    else !Overlay.solve (table,overlayFrom wide s known)

theorem denied_exact (f : CNF Nat) (s : SeedPair) :
    denied (prepare f,s) = (BinaryConflict.report ((f,vocabulary f),s)).2.2 := by
  by_cases repeated : s.1.1 = s.2.1
  · simp [denied,prepare,repeated]
  · have different : (s.1.1 == s.2.1) = false := by simpa using repeated
    unfold denied prepare
    simp only [different,Bool.false_eq_true,ite_false]
    change (if static (GuardImplicationTable.build (binaryPart f)) s then true else
      if conflict (cofactor (f,s),collect (cofactor (f,s),vocabulary f)) then true
      else !Overlay.solve (Overlay.cache (binaryPart f),overlay f s (collect (cofactor (f,s),vocabulary f)))) = _
    split
    · rename_i early
      exact (static_sound early).symm
    · cases hit : conflict (cofactor (f,s),collect (cofactor (f,s),vocabulary f))
      · simpa only [hit,Bool.false_eq_true,ite_false] using cached_report_rejects repeated (vocabulary f) hit
      · simp only [ite_true]
        symm
        change (conflict (cofactor (f,s),collect (cofactor (f,s),vocabulary f)) || _) = true
        rw [hit,Bool.true_or]

def learned (f : CNF Nat) : CNF Nat :=
  let data := prepare f
  ((seeds f).filter (fun s => denied (data,s))).map pairClause

theorem learned_exact (f : CNF Nat) : learned f = BinaryConflict.upgradedLearned f := by
  simp only [learned,BinaryConflict.upgradedLearned,BinaryConflict.upgradedReports,
    List.filter_map,List.map_map,Function.comp_def,denied_exact]
  rfl

abbrev close := BatchSaturation.stabilize learned

theorem close_exact (f : CNF Nat) : close f = BatchSaturation.close f := by
  have same := funext learned_exact
  change BatchSaturation.stabilize learned f = BatchSaturation.stabilize BinaryConflict.upgradedLearned f
  rw [same]

section Native

open Turing.MultiTapeTM ComputableInPolyTime
open BinaryFrameMonomials.SharedProjection (clauseCheck_poly)

private abbrev N := encNat
private abbrev B := encBool
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev F := encPair C R
private abbrev S := encPair L L
private abbrev Q := GuardImplicationTable.encOracle
private abbrev K := encPair Q (encList N)
private abbrev D := encPair K (encPair C F)
private abbrev E := encPair D S
private abbrev U := encPair C (encPair S R)

theorem wide_part_poly : ComputableInPolyTime widePart C C :=
  filter (bool_not.comp (unary_le' (length_list L) (const 2)))

private theorem clause_poly : ComputableInPolyTime pairClause S R :=
  cons' (fst L L) (cons' (snd L L) (const []))

private theorem pins_poly : ComputableInPolyTime pins S R := by
  have flip : ComputableInPolyTime (opposite (V := Nat)) L L :=
    (fst N B).prod (bool_not.comp (snd N B))
  exact cons' (flip.comp (fst L L)) (cons' (flip.comp (snd L L)) (const []))

theorem overlay_from_poly :
    ComputableInPolyTime (fun p : CNF Nat × SeedPair × Clause Nat => overlayFrom p.1 p.2.1 p.2.2) U C := by
  let args := snd C (encPair S R)
  have facts := listAppend' (pins_poly.comp args.fst') args.snd'
  have one : ComputableInPolyTime (fun l : Literal Nat => [l]) L R := cons' id' (const [])
  have body := cofactor_poly.comp ((fst C (encPair S R)).prod args.fst')
  exact listAppend' ((map one).comp facts) (BinaryConflict.project_poly.comp (body.prod args.snd'))

theorem prepare_poly : ComputableInPolyTime prepare C D :=
  (Overlay.cache_poly.comp binary_part_poly).prod (wide_part_poly.prod board_poly.fst')

private theorem static_poly : ComputableInPolyTime (fun p : GuardImplicationTable.Oracle × SeedPair =>
    static p.1 p.2) (encPair Q S) B := by
  let s := snd Q S
  exact bool_and' (bool_not.comp (beq s.fst'.fst' s.snd'.fst'))
    (clauseCheck_poly.comp ((fst Q S).prod (clause_poly.comp s)))

attribute [local irreducible] BinaryConflict.report static Overlay.solve overlayFrom prepare in
theorem denied_poly : ComputableInPolyTime denied E B := by
  let keys := snd D S
  let frame := (fst D S).snd'.snd'
  let wide := (fst D S).snd'.fst'
  let data := (fst D S).fst'
  have repeated := beq keys.fst'.fst' keys.snd'.fst'
  have fallback := (BinaryConflict.report_poly.comp (frame.prod keys)).snd'.snd'
  have early := static_poly.comp (data.fst'.prod keys)
  have focused := cofactor_poly.comp (frame.fst'.prod keys)
  have known := collect_poly.comp (focused.prod frame.snd')
  have refreshed := focused.prod known
  have qdata := data.comp (fst E F)
  have qwide := wide.comp (fst E F)
  have qkeys := keys.comp (fst E F)
  have phase := snd E F
  have add := overlay_from_poly.comp (qwide.prod (qkeys.prod phase.snd'))
  have test := bool_not.comp (Overlay.solve_poly.comp (qdata.prod add))
  have dynamic := ((conflict_poly.comp phase).ite (const true) test).comp (id'.prod refreshed)
  exact (repeated.ite fallback (early.ite (const true) dynamic)).of_enc_eq (fun _ => rfl)

attribute [local irreducible] prepare denied seeds pairClause in
theorem learned_poly : ComputableInPolyTime learned C C := by
  let plan := encPair C D
  have checked := filterWithInput (test := fun (p : CNF Nat × Prepared) s => denied (p.2,s))
    (seeds_poly.comp (fst C D)) (denied_poly.comp ((fst plan S).snd'.prod (snd plan S)))
  exact ((map clause_poly).comp (checked.comp (id'.prod prepare_poly))).of_enc_eq (fun _ => rfl)

theorem close_poly : ComputableInPolyTime close C C := by
  have same := funext learned_exact
  have laws : BatchSaturation.Correct learned := same.symm ▸ BatchSaturation.projectedCorrect
  exact BatchSaturation.stabilize_poly learned laws learned_poly

end Native

private def testFrame (b : Bool) : CNF Nat :=
  [[(3,true),(4,true)],[(3,true),(4,false)],[(0,true),(1,true),(2,true)],
    [(0,true),(3,false),(5,true)],[(1,true),(3,false),(5,b)]]

private def testSeed : SeedPair := ((0,true),(1,true))

theorem cached_dynamic_opposite_controls :
    let f := testFrame false
    let g := testFrame true
    let k (h : CNF Nat) := collect (cofactor (h,testSeed),vocabulary h)
    binaryPart f = binaryPart g ∧ testSeed ∈ seeds f ∧ testSeed ∈ seeds g ∧
    static (prepare f).1.1 testSeed = false ∧ static (prepare g).1.1 testSeed = false ∧
    conflict (cofactor (f,testSeed),k f) = false ∧ conflict (cofactor (g,testSeed),k g) = false ∧
    Overlay.boundary ((prepare f).1,overlay f testSeed (k f)) = [3] ∧
    Overlay.boundary ((prepare g).1,overlay g testSeed (k g)) = [3] ∧
    denied (prepare f,testSeed) = true ∧ denied (prepare g,testSeed) = false := by decide +kernel

end CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.CoverageAnchors.SharedPhases.DoublePhases.SharedTorso.SeedOverlay
