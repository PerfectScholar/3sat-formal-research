import ResidualWideRelativeColourCutBarrier

namespace CanonicalResidual.WideRelativeCompletion.PairCompatibility.ObservedColour

open Cslib.Logic.PL
open Cslib.Complexity hiding Graph
open ColourApexFold (Graph adjacent)
open Entry.Exterior (Batch Report Ready stamp)
open PhaseJoin
open RelativePositiveBoundary.Barrier.ReadyImage (mutex mutexRow)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine hiding stamp
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch

set_option maxHeartbeats 1050000

def taggedEquation (code : Nat ↪ Nat) (v : Nat) : AffineEquation Nat := ⟨(scope v).map code,true⟩

def reportTable (r : Report) : SameScopeTrim.Table := (r.1,r.2.2.map Entry.word)

def parityBoard (code : Nat ↪ Nat) (g : Graph) : XORSAT.System := g.1.map (taggedEquation code)

private theorem tagged_equation_exact (code : Nat ↪ Nat) (v : Nat) (a : Nat → Bool) :
    (taggedEquation code v).Holds a ↔ (equation v).Holds (a ∘ code) := by
  simp only [taggedEquation,equation,AffineEquation.Holds,List.map_map,Function.comp_def]

private theorem idxOf_code (code : Nat ↪ Nat) (b : Names) (n : Nat) :
    (b.map code).idxOf (code n) = b.idxOf n := by
  induction b with
  | nil => rfl
  | cons x xs ih =>
    have same : (code x == code n) = (x == n) := Bool.eq_iff_iff.mpr (by simp [code.injective.eq_iff])
    simp [List.idxOf_cons,same,ih]

private theorem reads_code (code : Nat ↪ Nat) (b : Names) (ws : List (List Bool)) (a : Nat → Bool) :
    ScopeAffineSamples.AffineReads (b.map code,ws) a ↔ ScopeAffineSamples.AffineReads (b,ws) (a ∘ code) := by
  have value (n : Nat) (w : List Bool) : SameScopeTrim.value (b.map code) w (code n) = SameScopeTrim.value b w n := by
    rw [SameScopeTrim.value,SameScopeTrim.value,idxOf_code]
  have eq (n : Nat) (coeff : Nat → Bool) :
      ScopeAffineSamples.weight (b.map code,ws) (fun w => SameScopeTrim.value (b.map code) w (code n)) coeff =
        ScopeAffineSamples.weight (b,ws) (fun w => SameScopeTrim.value b w n) coeff := by
    simp only [ScopeAffineSamples.weight,ScopeAffineSamples.positions,value n]
  constructor
  · rintro ⟨coeff,odd,bits⟩
    exact ⟨coeff,odd,fun n hn => (eq n coeff).symm.trans (bits _ (List.mem_map_of_mem hn))⟩
  · rintro ⟨coeff,odd,bits⟩
    refine ⟨coeff,odd,fun n hn => ?_⟩
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hn
    exact (eq x coeff).trans (bits x hx)

private theorem report_words {code : Nat ↪ Nat} {r : Report} {b : Names} {v : Nat}
    (shape : DataAt code r.2.2 v b) (w : List Bool) :
    w ∈ (reportTable r).2 ↔ ∃ c : Color,w = b.map (one v c) := by
  have wordAt (c : Color) : Entry.word (stampAt code b v c) = b.map (one v c) := by
    simp [Entry.word,stampAt,stamp,Clause.relabel,List.map_map,Function.comp_def]
  constructor
  · intro seen
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp seen
    obtain ⟨c,rfl⟩ := (shape.2 _).mp hp
    exact ⟨c,wordAt c⟩
  · rintro ⟨c,rfl⟩
    exact List.mem_map.mpr ⟨_,data_at_row shape c,wordAt c⟩

theorem report_affine_exact {code : Nat ↪ Nat} {batch : Batch} {r : Report} {v : Nat} {b : Names}
    (ready : Ready batch) (hr : r ∈ batch.2) (shape : DataAt code r.2.2 v b) (a : Nat → Bool) :
    (WideRelativeCompletion.affine (reportTable r)).Holds a ↔ (taggedEquation code v).Holds a := by
  have scopeEq := report_scope ready hr shape
  have tableEq : reportTable r = (b.map code,(reportTable r).2) := Prod.ext scopeEq rfl
  rw [WideRelativeCompletion.affine_exact,tableEq]
  exact (reads_code code b (reportTable r).2 a).trans
    ((CNFInput.choices_affine (t := (b,(reportTable r).2)) shape.1 (report_words shape) _).trans
      (tagged_equation_exact code v a).symm)

private theorem stamp_at_eq {code : Nat ↪ Nat} {r : Report} {b : Names} {v : Nat}
    (scopeEq : r.1 = b.map code) (a : Nat → Bool) (c : Color) :
    stamp r.1 a = stampAt code b v c ↔ ∀ n ∈ b,a (code n) = one v c n := by
  rw [scopeEq]
  constructor
  · intro eq n hn
    have here : (code n,a (code n)) ∈ stamp (b.map code) a := List.mem_map_of_mem (List.mem_map_of_mem hn)
    rw [eq] at here
    obtain ⟨p,hp,eqP⟩ := List.mem_map.mp here
    obtain ⟨m,_,rfl⟩ := List.mem_map.mp hp
    have tagged : code m = code n := congrArg Prod.fst eqP
    obtain rfl := code.injective tagged
    exact (congrArg Prod.snd eqP).symm
  · intro same
    simp only [stampAt,stamp,Clause.relabel,List.map_map,Function.comp_def]
    exact List.map_congr_left fun n hn => congrArg (code n,·) (same n hn)

def referenceReport (code : Nat ↪ Nat) (v : Nat) : AffineAbsorption.State :=
  ([taggedEquation code v],(mutex (scope v)).relabel code)

private theorem reference_scoped {code : Nat ↪ Nat} {r : Report} {b : Names} {v : Nat}
    (scopeEq : r.1 = b.map code) (shape : SameNames b v) : Scoped r.1 (referenceReport code v) := by
  constructor
  · intro e he n hn
    obtain rfl := List.mem_singleton.mp he
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hn
    exact scopeEq.symm ▸ List.mem_map_of_mem ((shape x).mpr hx)
  · intro row hr
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hr
    obtain ⟨⟨x,y⟩,ordered,rfl⟩ := List.mem_map.mp hq
    obtain ⟨hx,hy,_⟩ := PairCut.Ordered.ordered_mem.mp ordered
    refine ⟨by simp [mutexRow],fun l hl => ?_⟩
    change l ∈ [(code x,false),(code y,false)] at hl
    rcases List.mem_pair.mp hl with rfl | rfl
    · exact scopeEq.symm ▸ List.mem_map_of_mem ((shape x).mpr hx)
    · exact scopeEq.symm ▸ List.mem_map_of_mem ((shape y).mpr hy)

theorem reference_exact {code : Nat ↪ Nat} {g : Graph} {batch : Batch} {r : Report} {b : Names} {v : Nat}
    (good : Frame g) (ready : Ready batch) (hr : r ∈ batch.2) (hv : v ∈ g.1)
    (shape : DataAt code r.2.2 v b) (a : Nat → Bool) :
    Entry.Holds (referenceReport code v) a ↔ stamp r.1 a ∈ r.2.2 := by
  let w := a ∘ code
  have stateEq : Entry.Holds (referenceReport code v) a ↔
      LocalRank.Extends (LocalRank.piece (state g) b) b w := by
    unfold Entry.Holds referenceReport LocalRank.Extends
    rw [piece_eq hv shape.1,piece_binary good hv shape.1,CNF.eval_relabel]
    constructor
    · rintro ⟨eq,mutex_⟩
      exact ⟨w,fun e he => (List.mem_singleton.mp he).symm ▸
        (tagged_equation_exact code v a).mp (eq _ List.mem_cons_self),mutex_,fun _ _ => rfl⟩
    · rintro ⟨p,eq,mutex_,same⟩
      have parity : (equation v).Holds w := by
        have h := eq (equation v) List.mem_cons_self
        unfold equation AffineEquation.Holds at h ⊢
        rwa [List.map_congr_left (fun n hn => same n ((shape.1 n).mpr hn))] at h
      have binary : (mutex (scope v)).eval w = true := by
        rw [← show (mutex (scope v)).eval p = (mutex (scope v)).eval w from
          CNF.eval_congr (fun n hn => by
            obtain ⟨row,hr,bit,hl⟩ := CNF.mem_vars.mp hn
            obtain ⟨⟨x,y⟩,ord,rfl⟩ := List.mem_map.mp hr
            rcases List.mem_pair.mp hl with eqN | eqN
            · have eq : n = x := congrArg Prod.fst eqN
              exact same _ ((shape.1 n).mpr (eq.symm ▸ (PairCut.Ordered.ordered_mem.mp ord).1))
            · have eq : n = y := congrArg Prod.fst eqN
              exact same _ ((shape.1 n).mpr (eq.symm ▸ (PairCut.Ordered.ordered_mem.mp ord).2.1)))]
        exact mutex_
      exact ⟨fun e he => (List.mem_singleton.mp he).symm ▸ (tagged_equation_exact code v a).mpr parity,binary⟩
  exact stateEq.trans ((piece_one good hv shape.1 w).trans
    ((exists_congr (fun c => (stamp_at_eq (report_scope ready hr shape) a c).symm)).trans (shape.2 _).symm))

theorem colour_assemble_total {code : Nat ↪ Nat} {g : Graph} {batch : Batch}
    (good : Frame g) (ready : Ready batch) (reports : ReportsAt code g batch) :
    ∃ s,Entry.assemble batch = some s := by
  apply Option.isSome_iff_exists.mp
  apply (Entry.assemble_domain batch ready).mpr
  intro r hr
  obtain ⟨v,hv,b,shape⟩ := reports.every _ (List.mem_map_of_mem hr)
  exact ⟨referenceReport code v,reference_scoped (report_scope ready hr shape) shape.1,
    fun a _ => reference_exact good ready hr hv shape a⟩

theorem assemble_parts {batch : Batch} {s : AffineAbsorption.State}
    (hit : Entry.assemble batch = some s) :
    (batch.2.map Entry.compileReport).all Option.isSome = true ∧
    s = Entry.merge batch.1 (batch.2.filterMap Entry.compileReport) := by
  dsimp only [Entry.assemble] at hit
  split at hit
  · have eq : (batch.2.map Entry.compileReport).filterMap id = batch.2.filterMap Entry.compileReport := by
      simp [List.filterMap_map]
    exact ⟨by assumption,by rw [← eq]; exact (Option.some.inj hit).symm⟩
  · contradiction

private theorem part_candidate {r : Report} {s : AffineAbsorption.State}
    (wrote : Entry.compileReport r = some s) : s = WideRelativeCompletion.candidate (reportTable r) :=
  (WideRelativeCompletion.compile_fits wrote).1

theorem assembled_board_exact {code : Nat ↪ Nat} {g : Graph} {batch : Batch} {s : AffineAbsorption.State}
    (ready : Ready batch) (reports : ReportsAt code g batch) (hit : Entry.assemble batch = some s)
    (a : Nat → Bool) : s.1.Holds a ↔ (parityBoard code g).Holds a := by
  obtain ⟨compiled,rfl⟩ := assemble_parts hit
  change AffineSystem.Holds ((batch.2.filterMap Entry.compileReport).flatMap Prod.fst) a ↔ _
  have atReport {r : Report} (hr : r ∈ batch.2) {p : AffineAbsorption.State}
      (wrote : Entry.compileReport r = some p) {v : Nat} {b : Names} (shape : DataAt code r.2.2 v b) :
      p.1.Holds a ↔ (taggedEquation code v).Holds a := by
    rw [part_candidate wrote]
    exact report_affine_exact ready hr shape a
  simp only [AffineSystem.Holds,List.forall_mem_flatMap,parityBoard,List.forall_mem_map]
  constructor
  · intro all v hv
    obtain ⟨d,hd,b,shape⟩ := reports.covers v hv
    obtain ⟨r,hr,eq⟩ := List.mem_map.mp hd
    obtain ⟨piece,wrote⟩ := Option.isSome_iff_exists.mp (List.all_eq_true.mp compiled _ (List.mem_map_of_mem hr))
    exact (atReport hr wrote (eq.symm ▸ shape)).mp (all _ (List.mem_filterMap.mpr ⟨r,hr,wrote⟩))
  · intro all p hp
    obtain ⟨r,hr,wrote⟩ := List.mem_filterMap.mp hp
    obtain ⟨v,hv,b,shape⟩ := reports.every _ (List.mem_map_of_mem hr)
    exact (atReport hr wrote shape).mpr (all v hv)

theorem assembled_affine_scoped {code : Nat ↪ Nat} {g : Graph} {batch : Batch} {s : AffineAbsorption.State}
    (ready : Ready batch) (reports : ReportsAt code g batch) (hit : Entry.assemble batch = some s)
    {e : AffineEquation Nat} (he : e ∈ s.1) : ∃ v ∈ g.1,e.vars ⊆ (scope v).map code := by
  obtain ⟨_,rfl⟩ := assemble_parts hit
  obtain ⟨piece,listed,local_⟩ := List.mem_flatMap.mp he
  obtain ⟨r,hr,wrote⟩ := List.mem_filterMap.mp listed
  obtain ⟨v,hv,b,shape⟩ := reports.every _ (List.mem_map_of_mem hr)
  have defined := (WideRelativeCompletion.compile_fits wrote).2.1.1 e local_
  refine ⟨v,hv,fun n hn => ?_⟩
  have h : n ∈ r.1 := defined hn
  rw [report_scope ready hr shape] at h
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
  exact List.mem_map_of_mem ((shape.1 x).mp hx)

theorem assembled_exterior_subset {batch : Batch} {s : AffineAbsorption.State}
    (hit : Entry.assemble batch = some s) : batch.1 ⊆ s.2 := by
  obtain ⟨_,rfl⟩ := assemble_parts hit
  exact fun _ h => List.mem_append_left _ h

theorem assembled_binary {batch : Batch} {s : AffineAbsorption.State}
    (ready : Ready batch) (hit : Entry.assemble batch = some s) : ProjectedPins.Binary s.2 := by
  obtain ⟨_,rfl⟩ := assemble_parts hit
  intro r hr
  rcases List.mem_append.mp hr with exterior_ | local_
  · exact ready.1 r exterior_
  · obtain ⟨piece,listed,member⟩ := List.mem_flatMap.mp local_
    obtain ⟨report,_,wrote⟩ := List.mem_filterMap.mp listed
    exact ((WideRelativeCompletion.compile_fits wrote).2.1.2 r member).1

end CanonicalResidual.WideRelativeCompletion.PairCompatibility.ObservedColour
