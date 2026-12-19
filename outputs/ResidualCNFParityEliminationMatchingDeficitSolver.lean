import ResidualCNFParityEliminationMatchingDeficitGraph
import ResidualCNFParityEliminationMatchingComponentHallNative

/-! Apply the existing Hall-core reservation solver to the actual prepared parity board. -/
namespace CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Matching.Hardness.Bounded.ComponentDeficit

open Cslib.Logic.PL
open CanonicalResidual.ProjectionWidth CanonicalResidual.SemanticSupport
open CanonicalResidual.ConflictTransversal
open CanonicalResidual.ChoiceCapacity
open CanonicalResidual.ChoiceCapacity.Transversal
open CanonicalResidual.ChoiceCapacity.Transversal.Deficit

set_option maxHeartbeats 2500000
set_option maxRecDepth 12500

def widthCheck (rows : CNF Nat) : Bool := rows.all fun r => decide (r.length ≤ 3)

theorem widthCheck_exact (rows : CNF Nat) : widthCheck rows = true ↔ ∀ r ∈ rows, r.length ≤ 3 := by
  unfold widthCheck
  rw [List.all_eq_true]
  exact ⟨fun h r hr => of_decide_eq_true (h r hr),fun h r hr => decide_eq_true (h r hr)⟩

def admissible (table : CNF Nat) (rows : CNF Nat) (marked : List ChoiceMatching.Tag) : Bool :=
  widthCheck rows && respectsConflicts table marked && checkThreePerLabel marked

def compile (s : Board) : Option ClassRelaxation.Input :=
  let rows := choices s
  let ss := sites rows
  let marked := ChoiceMatching.tags s.2 (ss.map siteChoice)
  if admissible s.2 rows marked then
    some ((blocks rows,siteEdges s.2 ss),entries ss marked)
  else none

abbrev liveMenus (f : ParityCNF) := choices (Fundamental.prepare f)

def compiledInput (f : ParityCNF) : ClassRelaxation.Input :=
  labeledBoard (labelFrame f) (liveMenus f)

private def guardFor (f : ParityCNF) : Bool :=
  admissible (labelFrame f) (liveMenus f)
    (ChoiceMatching.tags (labelFrame f) (siteChoices (liveMenus f)))

private theorem compile_eq (f : ParityCNF) :
    compile (Fundamental.prepare f) = if guardFor f then some (compiledInput f) else none := rfl

theorem compiledInput_shape {f : ParityCNF} (admit : ready (Fundamental.prepare f) = true)
    (ok : guardFor f = true) : ClassRelaxation.Shape (compiledInput f) := by
  have ⟨both,groups⟩ := Bool.and_eq_true_iff.mp ok
  have ⟨width,safe⟩ := Bool.and_eq_true_iff.mp both
  have clean : ∀ r ∈ liveMenus f, r.Nodup := fun _ hr => menu_nodup admit hr
  apply labeledBoard_shape ((widthCheck_exact _).mp width) clean ?_ safe
    ((checkThreePerLabel_exact (choicePool_nodup clean)).mp groups)
  intro a b ha hb equal
  rw [siteChoices_exact] at ha hb
  exact port_injective admit ha hb equal

theorem compile_succeeds {f : ParityCNF} (admit : ready (Fundamental.prepare f) = true)
    (width : ∀ r ∈ liveMenus f, r.length ≤ 3) (small : SmallComponents f) :
    compile (Fundamental.prepare f) = some (compiledInput f) := by
  have sitePool : siteChoices (liveMenus f) = pool f := siteChoices_exact _
  have clean : ∀ r ∈ liveMenus f, r.Nodup := fun _ hr => menu_nodup admit hr
  have safe : respectsConflicts (labelFrame f) (ChoiceMatching.tags (labelFrame f) (siteChoices (liveMenus f))) = true := by
    rw [sitePool]
    exact (respectsConflicts_exact _ _).mpr (fun _ ha _ hb edge => conflict_label_eq admit small ha hb edge)
  have cap : ThreePerLabel (labelFrame f) (siteChoices (liveMenus f)) := by
    rw [sitePool]
    exact componentFibre_card_le admit small
  have passes := (checkThreePerLabel_exact (choicePool_nodup clean)).mpr cap
  have yes : guardFor f = true :=
    Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨(widthCheck_exact _).mpr width,safe⟩,passes⟩
  rw [compile_eq,ite_eq_left yes]

theorem compiledInput_exact {f : ParityCNF} (shape : Shape f)
    (admit : ready (Fundamental.prepare f) = true) :
    HasTransversal (compiledInput f).1 ↔ ∃ a, parityEval f a = true := by
  have ⟨separated,positive⟩ := Bool.and_eq_true_iff.mp admit
  have pos := (positiveCheck_exact _).mp positive
  exact (labeledBoard_exact ..).trans
    ((choices_model_exact pos).trans ((demands_exact (of_decide_eq_true separated) pos).trans
    ((Fundamental.prepare_equiv f).trans (prepare_sat shape))))

theorem minimum_reuse_of_parity_model {f : ParityCNF} (shape : Shape f)
    (admit : ready (Fundamental.prepare f) = true) (ok : ClassRelaxation.Shape (compiledInput f))
    (sat : ∃ a, parityEval f a = true) (m : Matching (system (compiledInput f) ok))
    (largest : ∀ other : Matching (system (compiledInput f) ok), other.colors.card ≤ m.colors.card) :
    (∃ pick, Valid (system (compiledInput f) ok) pick ∧
      (doubled (system (compiledInput f) ok) pick).card = (liveMenus f).length - m.colors.card) ∧
    (∀ pick, Valid (system (compiledInput f) ok) pick →
      (liveMenus f).length - m.colors.card ≤ (doubled (system (compiledInput f) ok) pick).card) := by
  obtain ⟨best,lower⟩ := minimum_exceptions ok ((compiledInput_exact shape admit).mpr sat) m largest
  exact ⟨by simpa only [compiledInput,labeledBoard,blocks,List.length_map,List.length_zipIdx] using best,
    by simpa only [compiledInput,labeledBoard,blocks,List.length_map,List.length_zipIdx] using lower⟩

def deficitProbe (k : Nat) (f : ParityCNF) : Option Bool :=
  if shapeCheck f then
    let s := Fundamental.prepare f
    if ready s then (compile s).bind (ReservationPrefixes.solveTrimmed k) else none
  else none

theorem deficitProbe_sound {f : ParityCNF} {k : Nat} {b : Bool} (hit : deficitProbe k f = some b) :
    b = true ↔ ∃ a, parityEval f a = true := by
  by_cases shape : shapeCheck f = true
  · rw [deficitProbe,ite_eq_left shape] at hit
    by_cases admitted : ready (Fundamental.prepare f) = true
    · rw [ite_eq_left admitted,compile_eq] at hit
      by_cases guard : guardFor f = true
      · rw [ite_eq_left guard] at hit
        have checked := compiledInput_shape admitted guard
        change ReservationPrefixes.solveTrimmed k (compiledInput f) = some b at hit
        rw [ReservationPrefixes.solveTrimmed_same checked] at hit
        exact (Deficit.solve_sound checked hit).trans (compiledInput_exact ((shapeCheck_exact _).mp shape) admitted)
      · rw [ite_eq_right guard] at hit
        cases hit
    · rw [ite_eq_right admitted] at hit
      cases hit
  · rw [deficitProbe,ite_eq_right shape] at hit
    cases hit

theorem deficitProbe_on_small {f : ParityCNF} (shape : Shape f)
    (admit : ready (Fundamental.prepare f) = true) (width : ∀ r ∈ liveMenus f, r.length ≤ 3)
    (small : SmallComponents f) (k : Nat) :
    deficitProbe k f = Deficit.solve k (compiledInput f) := by
  have passes := compile_succeeds admit width small
  have guard : guardFor f = true := by
    rw [compile_eq] at passes
    by_contra no
    rw [ite_eq_right no] at passes
    cases passes
  rw [deficitProbe,ite_eq_left ((shapeCheck_exact _).mpr shape),ite_eq_left admit,passes]
  change ReservationPrefixes.solveTrimmed k (compiledInput f) = Deficit.solve k (compiledInput f)
  exact ReservationPrefixes.solveTrimmed_same (compiledInput_shape admit guard) k

theorem deficitProbe_complete_at_cap {f : ParityCNF} (shape : Shape f)
    (admit : ready (Fundamental.prepare f) = true) (width : ∀ r ∈ liveMenus f, r.length ≤ 3)
    (small : SmallComponents f) (k : Nat) :
    ∃ ok : ClassRelaxation.Shape (compiledInput f),
      ∃ m : Matching (system (compiledInput f) ok),
        (∀ other : Matching (system (compiledInput f) ok), other.colors.card ≤ m.colors.card) ∧
        (deficitProbe k f).isSome = decide ((liveMenus f).length - m.colors.card ≤ k) := by
  have passes := compile_succeeds admit width small
  have guard : guardFor f = true := by
    rw [compile_eq] at passes
    by_contra no
    rw [ite_eq_right no] at passes
    cases passes
  have ok := compiledInput_shape admit guard
  obtain ⟨m,largest⟩ := exists_maximum ok
  refine ⟨ok,m,largest,?_⟩
  rw [deficitProbe_on_small shape admit width small]
  simpa [compiledInput,labeledBoard,blocks] using (Deficit.solve_exact ok m largest k).1

theorem guarded_menus_width {f : CNF Nat} (width : WidthThree f) :
    ∀ r ∈ liveMenus (guarded f), r.length ≤ 3 := by
  intro r present
  obtain ⟨d,inDemands,rfl⟩ := List.mem_map.mp present
  obtain ⟨e,inNeeded,rfl⟩ := List.mem_map.mp inDemands
  have inBoard := (List.mem_filter.mp inNeeded).1
  rw [guarded_board width] at inBoard
  obtain ⟨c,inChords,rfl⟩ := List.mem_map.mp inBoard
  have upper := List.length_filter_le (p := ChoiceLeaf.feasible (labelFrame (guarded f)))
    (demand (Fundamental.row (greedyTree (supportEdges (emit f))) c))
  rw [demand,List.length_map,row_three width inChords] at upper
  exact upper

private theorem labeledBoard_no_loop (table : CNF Nat) (rows : CNF Nat) (v : Vertex) :
    ¬ Adjacent (labeledBoard table rows).1.2 v v := by
  intro both
  have edge : (v,v) ∈ siteEdges table (sites rows) := both.elim id id
  obtain ⟨s,hs,rfl⟩ := vertex_site (siteEdges_endpoints edge).1
  have fails := (siteEdges_iff hs hs).mp both
  simp [ChoiceMatching.conflict] at fails

theorem labeledBoard_colors {table : CNF Nat} {rows : CNF Nat}
    (shape : ClassRelaxation.Shape (labeledBoard table rows)) (i : Fin rows.length)
    (c : ClassRelaxation.Color) :
    let q := labeledBoard table rows
    let j : At q := ⟨i.val,by simp [q,labeledBoard,blocks]⟩
    c ∈ HallProbe.colors q j ↔
      ∃ l ∈ rows[i.val], Sum.inl (ChoiceMatching.label table (siteChoices rows) (i.val,l)).2.1 = c := by
  intro q j
  constructor
  · intro present
    obtain ⟨x,avail,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp present)
    obtain ⟨onBlock,hasCol,_⟩ := (menu_exact shape j x).mp avail
    obtain ⟨s,hs,v,eq⟩ := label_site hasCol
    rw [←v] at onBlock
    have rowEq := (site_on_row (i := i) onBlock).1
    obtain ⟨_,localPos,read⟩ := site_at hs
    have inR : s.2 ∈ rows[s.1.1] := read ▸ List.getElem_mem localPos
    refine ⟨s.2,by simpa only [rowEq] using inR,?_⟩
    have siteEq : siteChoice s = (i.val,s.2) := Prod.ext rowEq rfl
    change Sum.inl (ChoiceMatching.label table (siteChoices rows) (siteChoice s)).2.1 = x.2 at eq
    rwa [siteEq] at eq
  · rintro ⟨l,hl,label⟩
    obtain ⟨s,hs,listed,val⟩ := on_row_site i hl
    have atI := (site_on_row listed).1
    have siteEq : siteChoice s = (i.val,l) := Prod.ext atI val
    have entry := label_of_site (table := table) hs
    change ClassRelaxation.HasColor q s.1
      (Sum.inl (ChoiceMatching.label table (siteChoices rows) (siteChoice s)).2.1) at entry
    have got : ClassRelaxation.HasColor q s.1 c := by rwa [siteEq,label] at entry
    exact HallProbe.offered_color shape j (x := (s.1,c))
      ⟨listed,got,labeledBoard_no_loop table rows s.1⟩

theorem boundedImage_deficit_complete (source : CNF Nat) (k : Nat) :
    ∃ ok : ClassRelaxation.Shape (compiledInput (boundedImage source)),
      ∃ m : Matching (system (compiledInput (boundedImage source)) ok),
        (∀ other : Matching (system (compiledInput (boundedImage source)) ok),
          other.colors.card ≤ m.colors.card) ∧
        (deficitProbe k (boundedImage source)).isSome =
          decide ((liveMenus (boundedImage source)).length - m.colors.card ≤ k) := by
  obtain ⟨shape,admit,small⟩ := boundedImage_keeps_class source
  exact deficitProbe_complete_at_cap shape admit
    (guarded_menus_width (split_bounds source).1) small k

end CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Matching.Hardness.Bounded.ComponentDeficit
