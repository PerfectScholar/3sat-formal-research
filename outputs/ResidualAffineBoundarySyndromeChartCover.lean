import ResidualAffineBoundarySyndromeChartsNative

/-! Remove observed violations that are covered by other observed violations. -/
namespace CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded.Boundary.Cover.Raw.Discovery.Partial.Syndrome.Repair.Charts.Prune

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open AffineRows (Equations)
open AffineRelativeBasis (holds_append)
open AffineClauseLearning (pin)
open AffineClauseVolume (pin_holds)
open BinaryTorsoPath.TwoCut.ScopedFlips (Scope words words_complete bit permits normals equation equation_exact
  local_annihilator)

local notation "observe" => BinaryTorsoPath.TwoCut.ScopedFlips.restrict
local notation "translate" => FlipNormalization.xor

set_option maxHeartbeats 1600000

abbrev Entry := Scope × ObservationTable

def BlocksAt (e : Entry) (a : Assignment) : Prop := bit e.2 (observe e.1 a) = true

def BlocksAny (es : List Entry) (a : Assignment) : Prop := ∃ e ∈ es, BlocksAt e a

def mark (p : State) (s : Scope) : Entry := (s,chart p s)

def pool (p : State) : List Entry := (scopes p).map (mark p)

theorem marked_blocks {p : State} {s : Scope} {a : Assignment} (base : p.1.Holds a) :
    BlocksAt (mark p s) a ↔ blocked p s a := chart_reads base

def pins (s : Scope) (w : Observation) : Equations :=
  [pin (s.1,w.1),pin (s.2.1,w.2.1),pin (s.2.2,w.2.2)]

theorem pins_exact (s : Scope) (w : Observation) (a : Assignment) :
    (pins s w).Holds a ↔ observe s a = w := by
  obtain ⟨x,y,z⟩ := s
  obtain ⟨b,c,d⟩ := w
  simp [pins,AffineSystem.Holds,pin_holds,BinaryTorsoPath.TwoCut.ScopedFlips.restrict]

def compatible (F : Equations) (sc : Scope × (Scope × Scope))
    (w : Observation × (Observation × Observation)) : Bool :=
  XORSAT.solve (pins sc.1 w.1 ++ pins sc.2.1 w.2.1 ++ pins sc.2.2 w.2.2 ++ F)

theorem compatible_exact (F : Equations) (sc : Scope × (Scope × Scope))
    (w : Observation × (Observation × Observation)) :
    compatible F sc w = true ↔ ∃ a : Assignment, F.Holds a ∧
      observe sc.1 a = w.1 ∧ observe sc.2.1 a = w.2.1 ∧ observe sc.2.2 a = w.2.2 := by
  simp only [compatible,XORSAT.solve_eq_true_iff,XORSAT.Satisfiable,holds_append,pins_exact]
  exact exists_congr fun _ => by tauto

abbrev Observations := Observation × (Observation × Observation)

def candidates : List Observations :=
  words.flatMap fun u => words.flatMap fun v => words.map fun w => (u,v,w)

set_option maxRecDepth 2500 in
theorem candidates_count : candidates.length = 512 := by decide

theorem candidates_complete (q : Observations) : q ∈ candidates :=
  List.mem_flatMap.mpr ⟨q.1,words_complete _,List.mem_flatMap.mpr
    ⟨q.2.1,words_complete _,List.mem_map_of_mem (words_complete q.2.2)⟩⟩

def counter (F : Equations) (e l r : Entry) (w : Observations) : Bool :=
  bit e.2 w.1 && !bit l.2 w.2.1 && !bit r.2 w.2.2 && compatible F (e.1,l.1,r.1) w

def covers (F : Equations) (e l r : Entry) : Bool :=
  !(candidates.any (counter F e l r))

theorem covers_exact (F : Equations) (e l r : Entry) :
    covers F e l r = true ↔
      ∀ a : Assignment, F.Holds a → BlocksAt e a → BlocksAt l a ∨ BlocksAt r a := by
  simp only [covers,Bool.not_eq_true',Bool.eq_false_iff]
  constructor
  · intro safe a base subject
    apply or_iff_not_imp_left.mpr
    intro left
    by_contra right
    have common := (compatible_exact F (e.1,l.1,r.1) (observe e.1 a,observe l.1 a,observe r.1 a)).mpr
      ⟨a,base,rfl,rfl,rfl⟩
    have hit : counter F e l r (observe e.1 a,observe l.1 a,observe r.1 a) = true := by
      simp only [counter,Bool.and_eq_true,Bool.not_eq_true',Bool.eq_false_iff]
      exact ⟨⟨⟨subject,left⟩,right⟩,common⟩
    exact safe (List.any_eq_true.mpr ⟨_,candidates_complete _,hit⟩)
  · intro safe hit
    simp only [List.any_eq_true,counter,Bool.and_eq_true,Bool.not_eq_true',Bool.eq_false_iff] at hit
    obtain ⟨⟨u,v,w⟩,_,⟨⟨⟨blocked,left⟩,right⟩,ok⟩⟩ := hit
    obtain ⟨a,base,atU,atV,atW⟩ := (compatible_exact ..).mp ok
    have subject : BlocksAt e a := by unfold BlocksAt; rwa [atU]
    rcases safe a base subject with yes | yes
    · exact left (by simpa only [BlocksAt,atV] using yes)
    · exact right (by simpa only [BlocksAt,atW] using yes)

def removable (F : Equations) (e : Entry) (rest : List Entry) : Bool :=
  rest.any fun l => rest.any fun r => covers F e l r

theorem removable_exact (F : Equations) (e : Entry) (rest : List Entry) :
    removable F e rest = true ↔
      ∃ l ∈ rest, ∃ r ∈ rest, ∀ a : Assignment, F.Holds a → BlocksAt e a → BlocksAt l a ∨ BlocksAt r a := by
  simp only [removable,List.any_eq_true,covers_exact]

def sweep (F : Equations) (kept : List Entry) : List Entry → List Entry
  | [] => kept.reverse
  | e :: rest =>
    if removable F e (kept ++ rest) then sweep F kept rest else sweep F (e :: kept) rest

abbrev SweepState := List Entry × List Entry

def tick (F : Equations) (s : SweepState) (e : Entry) : SweepState :=
  let rest := s.2.drop 1
  let kept := if removable F e (s.1 ++ rest) then s.1 else e :: s.1
  (kept,rest)

theorem fold_replays (F : Equations) (kept todo : List Entry) :
    ((todo.foldl (tick F) (kept,todo)).1).reverse = sweep F kept todo := by
  induction todo generalizing kept with
  | nil => rfl
  | cons e rest ih =>
    rw [List.foldl_cons]
    simp only [tick,List.drop_succ_cons,List.drop_zero,sweep]
    split <;> exact ih _

theorem sweep_subset (F : Equations) (kept todo : List Entry) : sweep F kept todo ⊆ kept ++ todo := by
  induction todo generalizing kept with
  | nil => intro e he; simpa [sweep] using he
  | cons e rest ih =>
    intro r used
    simp only [sweep] at used
    split at used
    · have h := ih kept used
      rcases List.mem_append.mp h with left | right
      · exact List.mem_append_left _ left
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ right)
    · have h := ih (e::kept) used
      simpa only [List.mem_append,List.mem_cons] using
        (show r ∈ kept ∨ r = e ∨ r ∈ rest from by
          simp only [List.mem_append,List.mem_cons] at h
          tauto)

theorem sweep_preserves {F : Equations} {a : Assignment} (base : F.Holds a) (kept todo : List Entry) :
    BlocksAny (sweep F kept todo) a ↔ BlocksAny (kept ++ todo) a := by
  induction todo generalizing kept with
  | nil => simp [sweep,BlocksAny]
  | cons e rest ih =>
    simp only [sweep]
    split
    · rename_i skip
      rw [ih]
      constructor
      · intro h
        obtain ⟨c,hc,bad⟩ := h
        refine ⟨c,?_,bad⟩
        rcases List.mem_append.mp hc with earlier | later
        · exact List.mem_append_left _ earlier
        · exact List.mem_append_right _ (List.mem_cons_of_mem _ later)
      · rintro ⟨c,hc,bad⟩
        rcases List.mem_append.mp hc with earlier | later
        · exact ⟨c,List.mem_append_left _ earlier,bad⟩
        · rcases List.mem_cons.mp later with rfl | tail
          · obtain ⟨l,hl,r,hr,hit⟩ := (removable_exact ..).mp skip
            rcases hit a base bad with yes | yes
            · exact ⟨l,hl,yes⟩
            · exact ⟨r,hr,yes⟩
          · exact ⟨c,List.mem_append_right _ tail,bad⟩
    · rw [ih]
      unfold BlocksAny
      apply exists_congr
      intro r
      simp only [List.mem_append,List.mem_cons]
      tauto

def retained (p : State) : List Entry := sweep p.1 [] (pool p)

theorem retained_subset (p : State) : retained p ⊆ pool p := by
  simpa only [retained,List.nil_append] using sweep_subset p.1 [] (pool p)

theorem retained_preserves {p : State} {a : Assignment} (base : p.1.Holds a) :
    BlocksAny (retained p) a ↔ BlocksAny (pool p) a := by
  simpa only [retained,List.nil_append] using sweep_preserves base [] (pool p)

theorem formula_exact {p : State} {a : Assignment} (base : p.1.Holds a) :
    p.2.eval a = true ↔ (uncovered p).eval a = true ∧ ¬ BlocksAny (retained p) a := by
  rw [retained_preserves base]
  constructor
  · intro model
    have all := (CNF.eval_eq_true_iff ..).mp model
    refine ⟨(CNF.eval_eq_true_iff ..).mpr (fun c hc => all c (uncovered_exact.mp hc).1),?_⟩
    rintro ⟨e,he,denied⟩
    obtain ⟨s,_,rfl⟩ := List.mem_map.mp he
    obtain ⟨c,hc,bad⟩ := (marked_blocks base).mp denied
    exact Bool.noConfusion ((all c (List.mem_filter.mp hc).1).symm.trans bad)
  · rintro ⟨free,clear⟩
    apply (CNF.eval_eq_true_iff ..).mpr
    intro c hc
    by_cases out : c ∈ uncovered p
    · exact (CNF.eval_eq_true_iff ..).mp free c out
    · apply Bool.eq_true_of_not_eq_false
      intro bad
      have inGroup : ∃ s ∈ scopes p, determines p.1 s c = true := by
        by_contra empty
        exact out (uncovered_exact.mpr ⟨hc,fun s hs yes => empty ⟨s,hs,yes⟩⟩)
      obtain ⟨s,hs,yes⟩ := inGroup
      exact clear ⟨mark p s,List.mem_map_of_mem hs,
        (marked_blocks base).mpr ⟨c,List.mem_filter.mpr ⟨hc,yes⟩,bad⟩⟩

def entryRows (e : Entry) : Equations := (normals e.2).map (equation e.1)

def directions (p : State) : Equations :=
  Repair.directions (p.1,uncovered p) ++ (retained p).flatMap entryRows

private theorem entryRows_exact (e : Entry) (d : Assignment) :
    (entryRows e).Holds d ↔ permits e.2 (observe e.1 d) = true := by
  rw [local_annihilator]
  simp only [entryRows,AffineSystem.Holds,List.forall_mem_map,equation_exact]

theorem directions_exact (p : State) (d : Assignment) :
    (directions p).Holds d ↔
      (Adaptive.Orbit.kernel p.1).Holds d ∧
      (∀ c ∈ uncovered p, ∀ a : Assignment, p.1.Holds a → c.eval (translate a d) = c.eval a) ∧
      (∀ e ∈ retained p, ∀ a : Assignment, p.1.Holds a → (BlocksAt e a ↔ BlocksAt e (translate a d))) := by
  rw [directions,holds_append,Repair.directions_exact]
  have entries : AffineSystem.Holds ((retained p).flatMap entryRows) d ↔
      ∀ e ∈ retained p, permits e.2 (observe e.1 d) = true := by
    simp only [AffineSystem.Holds,List.forall_mem_flatMap]
    exact forall_congr' fun e => forall_congr' fun _ => entryRows_exact e d
  rw [entries]
  have toBits (k : (Adaptive.Orbit.kernel p.1).Holds d) {e : Entry} (he : e ∈ retained p) :
      permits e.2 (observe e.1 d) = true ↔
        ∀ a : Assignment, p.1.Holds a → (BlocksAt e a ↔ BlocksAt e (translate a d)) := by
    obtain ⟨s,_,rfl⟩ := List.mem_map.mp (retained_subset p he)
    have moved {a : Assignment} (h : p.1.Holds a) :=
      AffineTriangularPivots.xor_board h ((kernel_exact ..).mp k)
    exact (permits_exact (p := p) (s := s) k).trans
      (forall_congr' fun a => forall_congr' fun ha =>
        iff_congr (marked_blocks ha).symm (marked_blocks (moved ha)).symm)
  constructor
  · rintro ⟨⟨kernel,outside⟩,cert⟩
    exact ⟨kernel,outside,fun e he => (toBits kernel he).mp (cert e he)⟩
  · rintro ⟨kernel,outside,cert⟩
    exact ⟨⟨kernel,outside⟩,fun e he => (toBits kernel he).mpr (cert e he)⟩

theorem directions_extend {p : State} {d : Assignment} (old : (Charts.directions p).Holds d) :
    (directions p).Holds d := by
  obtain ⟨kernel,free,cert⟩ := (Charts.directions_exact ..).mp old
  refine (directions_exact ..).mpr ⟨kernel,free,?_⟩
  intro e he a ha
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp (retained_subset p he)
  have moved := AffineTriangularPivots.xor_board ha ((kernel_exact ..).mp kernel)
  exact (marked_blocks ha).trans ((cert s hs a ha).trans (marked_blocks moved).symm)

theorem directions_preserve {p : State} {a d : Assignment} (model : AffineUnitPropagation.Holds p a)
    (cert : (directions p).Holds d) : AffineUnitPropagation.Holds p (translate a d) := by
  obtain ⟨kernel,free,stable⟩ := (directions_exact ..).mp cert
  have moved := AffineTriangularPivots.xor_board model.1 ((kernel_exact ..).mp kernel)
  obtain ⟨outside,clear⟩ := (formula_exact model.1).mp model.2
  refine ⟨moved,(formula_exact moved).mpr ⟨?_,?_⟩⟩
  · exact (CNF.eval_eq_true_iff ..).mpr
      fun c hc => (free c hc a model.1).trans ((CNF.eval_eq_true_iff ..).mp outside c hc)
  · rintro ⟨e,he,bad⟩
    exact clear ⟨e,he,(stable e he a model.1).mpr bad⟩

theorem singleton_directions_exact {p : State} {e : Entry} (single : retained p = [e])
    (covered : uncovered p = []) (d : Assignment) :
    (directions p).Holds d ↔
      (Adaptive.Orbit.kernel p.1).Holds d ∧
      ∀ a : Assignment, p.1.Holds a → (p.2.eval a = true ↔ p.2.eval (translate a d) = true) := by
  rw [directions_exact]
  simp only [single,covered,List.not_mem_nil,false_implies,implies_true,true_and,
    List.forall_mem_singleton]
  refine and_congr_right fun kernel => forall_congr' fun a => forall_congr' fun ha => ?_
  have hb := AffineTriangularPivots.xor_board ha ((kernel_exact ..).mp kernel)
  have one (b : Assignment) (h : p.1.Holds b) : p.2.eval b = true ↔ ¬ BlocksAt e b := by
    rw [formula_exact h,covered,single]
    simp [BlocksAny,CNF.eval_nil]
  rw [one _ ha,one _ hb]
  tauto

end CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded.Boundary.Cover.Raw.Discovery.Partial.Syndrome.Repair.Charts.Prune
