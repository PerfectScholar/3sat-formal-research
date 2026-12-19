import ResidualHornSharedProductFactoredTransversalTriangleParityRepairColourTwoPortNative

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass.ColourObstruction.TwoPortCount

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open ColourApexFold (Edge adjacent induced_adjacent)
open ColourApexFold.TwoPortProjection (indexedPaint indexedPaint_last indexedColour properIndexed properIndexed_exact lookup_zip paletteWords phaseColour)
open CanonicalResidual.WideRelativeCompletion.PairCompatibility.ObservedColour (Color)

set_option maxRecDepth 15000
set_option maxHeartbeats 2500000
attribute [local irreducible] ComputableInPolyTime

private def freeLabels (g : ColourGraph) (e : Edge) : List Nat :=
  g.1.dedup.filter fun v => v != e.1 && v != e.2

private theorem mem_free {g : ColourGraph} {e : Edge} {v : Nat} :
    v ∈ freeLabels g e ↔ v ∈ g.1 ∧ v ≠ e.1 ∧ v ≠ e.2 := by
  simp [freeLabels,Bool.and_eq_true,bne_iff_ne]

private def edgesScoped (g : ColourGraph) : Bool :=
  g.2.all fun e => g.1.contains e.1 && g.1.contains e.2

private theorem scoped_exact {g : ColourGraph} (covered : edgesScoped g = true) :
    ColourApexFold.PairQuotient.ScopedEdges g := by
  intro e used
  have flags := Bool.and_eq_true_iff.mp (List.all_eq_true.mp covered e used)
  exact ⟨List.contains_iff_mem.mp flags.1,List.contains_iff_mem.mp flags.2⟩

private def validWord (q : ColourGraph × Edge × Bool) (word : List Nat) : Bool :=
  let free := freeLabels q.1 q.2.1
  (word.length == free.length) && properIndexed (q,free.zip word)

private def validWords (cap : Nat) (q : ColourGraph × Edge × Bool) : List (List Nat) :=
  (paletteWords cap).filter (validWord q)

def boundedCount (cap : Nat) : Counter := fun q =>
  if (q.2.1.1 != q.2.1.2) && edgesScoped q.1 && decide ((freeLabels q.1 q.2.1).length ≤ cap) then
    some (validWords cap q).length
  else none

private def totalPaint {g : ColourGraph} (p : Paint g) (v : Nat) : Color :=
  if live : v ∈ g.1 then p ⟨v,List.mem_toFinset.mpr live⟩ else 0

private theorem total_at {g : ColourGraph} (p : Paint g) (v : Vertices g) :
    totalPaint p v.val = p v := by
  simp only [totalPaint,dite_eq_left (List.mem_toFinset.mp v.property)]

private theorem encoding_injective {g : ColourGraph} {e : Edge} (ports : Ports g e)
    {c : Color × Color} {a b : Paint g} (pa : observe ports a = c) (pb : observe ports b = c)
    (same : (freeLabels g e).map (fun v => (totalPaint a v).val) =
      (freeLabels g e).map (fun v => (totalPaint b v).val)) : a = b := by
  funext v
  by_cases first : v.val = e.1
  · have atFirst := congrArg Prod.fst (pa.trans pb.symm)
    have aux : v = ⟨e.1,List.mem_toFinset.mpr ports.first⟩ := Subtype.ext first
    rw [aux]
    exact atFirst
  by_cases last : v.val = e.2
  · have atLast := congrArg Prod.snd (pa.trans pb.symm)
    have aux : v = ⟨e.2,List.mem_toFinset.mpr ports.second⟩ := Subtype.ext last
    rw [aux]
    exact atLast
  have used := mem_free.mpr ⟨List.mem_toFinset.mp v.property,first,last⟩
  exact Fin.ext (by simpa only [total_at] using List.map_inj_left.mp same _ used)

private theorem paint_encoding_agrees {g : ColourGraph} {e : Edge} (ports : Ports g e)
    (different : e.1 ≠ e.2) (same : Bool) {p : Paint g} (pins : observe ports p = (0,phaseColour same))
    (v : Vertices g) :
    indexedPaint e same ((freeLabels g e).zip ((freeLabels g e).map fun x => (totalPaint p x).val)) v.val =
      p v := by
  by_cases first : v.val = e.1
  · have aux : v = ⟨e.1,List.mem_toFinset.mpr ports.first⟩ := Subtype.ext first
    subst v
    apply Fin.ext
    have pin : p ⟨e.1,List.mem_toFinset.mpr ports.first⟩ = 0 := congrArg Prod.fst pins
    simp [indexedPaint,indexedColour,pin]
  by_cases last : v.val = e.2
  · have aux : v = ⟨e.2,List.mem_toFinset.mpr ports.second⟩ := Subtype.ext last
    subst v
    exact (indexedPaint_last different _ _).trans (congrArg Prod.snd pins).symm
  have used := mem_free.mpr ⟨List.mem_toFinset.mp v.property,first,last⟩
  apply Fin.ext
  simp only [indexedPaint,indexedColour,beq_iff_eq,first,last,ite_false,lookup_zip (totalPaint p) used,
    total_at,Nat.mod_eq_of_lt (p v).isLt]

private theorem codes_read_back (e : Edge) (same : Bool) (names : List Nat) (word : List Nat)
    (unique : names.Nodup) (unpinned : ∀ v ∈ names, v ≠ e.1 ∧ v ≠ e.2)
    (length : word.length = names.length) (small : ∀ c ∈ word, c < 3) :
    names.map (fun v => (indexedPaint e same (names.zip word) v).val) = word := by
  induction names generalizing word with
  | nil => simp at length; simp [length]
  | cons next rest ih =>
    cases word with
    | nil => simp at length
    | cons c cs =>
      have both := unpinned next (by simp)
      have tail := ih cs (List.nodup_cons.mp unique).2
        (fun v used => unpinned v (List.mem_cons_of_mem _ used)) (Nat.succ.inj length)
        (fun v used => small v (List.mem_cons_of_mem _ used))
      rw [List.map_cons]
      congr 1
      · simp [indexedPaint,indexedColour,both.1,both.2,Nat.mod_eq_of_lt (small c (by simp))]
      · calc
          _ = rest.map (fun v => (indexedPaint e same (rest.zip cs) v).val) := by
            apply List.map_inj_left.mpr
            intro v used
            have diff : next ≠ v := fun eq => (List.nodup_cons.mp unique).1 (eq ▸ used)
            have fail : (next == v) = false := beq_eq_false_iff_ne.mpr diff
            simp [indexedPaint,indexedColour,fail]
          _ = cs := tail

theorem bounded_count_exact (cap : Nat) : ExactCounter (boundedCount cap) := by
  classical
  intro g e same n ports answer
  unfold boundedCount at answer
  split at answer <;> try contradiction
  rename_i ready
  have tests := Bool.and_eq_true_iff.mp ready
  have limits := of_decide_eq_true tests.2
  have scope := scoped_exact (Bool.and_eq_true_iff.mp tests.1).2
  have different := bne_iff_ne.mp (Bool.and_eq_true_iff.mp tests.1).1
  have count := Option.some.inj answer
  have unique : (validWords cap (g,e,same)).Nodup :=
    (List.nodup_listsUpTo (by decide : ([0,1,2] : List Nat).Nodup) cap).filter _
  rw [← count,phaseCount,← List.toFinset_card_of_nodup unique]
  symm
  refine Finset.card_bij (fun p _ => (freeLabels g e).map fun v => (totalPaint p v).val) ?_ ?_ ?_
  · intro p hp
    obtain ⟨proper,pinned⟩ := in_portPaints.mp hp
    apply List.mem_toFinset.mpr
    apply List.mem_filter.mpr
    refine ⟨List.mem_listsUpTo.mpr ⟨by simpa using limits,?_⟩,?_⟩
    · intro c used
      obtain ⟨v,_,rfl⟩ := List.mem_map.mp used
      have bound := (totalPaint p v).isLt
      simp only [List.mem_cons,List.not_mem_nil,or_false]
      omega
    · apply Bool.and_eq_true_iff.mpr
      refine ⟨by simp, (properIndexed_exact scope).mpr ?_⟩
      intro x hx y hy edge
      have ix : x ∈ g.1.toFinset := List.mem_toFinset.mpr hx
      have iy : y ∈ g.1.toFinset := List.mem_toFinset.mpr hy
      rw [paint_encoding_agrees ports different same pinned ⟨x,ix⟩,
        paint_encoding_agrees ports different same pinned ⟨y,iy⟩]
      exact member_colours.mp proper _ _ edge
  · intro a ha b hb equal
    exact encoding_injective ports (in_portPaints.mp ha).2 (in_portPaints.mp hb).2 equal
  · intro word present
    obtain ⟨listed,pass⟩ := List.mem_filter.mp (List.mem_toFinset.mp present)
    have hword := List.mem_listsUpTo.mp listed
    have checks := Bool.and_eq_true_iff.mp pass
    have length := beq_iff_eq.mp checks.1
    have proper := (properIndexed_exact scope).mp checks.2
    let p : Paint g := fun v => indexedPaint e same ((freeLabels g e).zip word) v.val
    refine ⟨p,in_portPaints.mpr ⟨member_colours.mpr ?_,?_⟩,?_⟩
    · intro v w edge
      exact proper v.val (List.mem_toFinset.mp v.property) w.val (List.mem_toFinset.mp w.property) edge
    · apply Prod.ext
      · change indexedPaint e same ((freeLabels g e).zip word) e.1 = 0
        exact Fin.ext (by simp [indexedPaint,indexedColour])
      · exact indexedPaint_last different _ _
    · refine (List.map_inj_left.mpr (fun v hv => ?_)).trans
        (codes_read_back e same _ word ((List.nodup_dedup _).filter _)
          (fun v hv => (mem_free.mp hv).2) length (fun c hc => ?_))
      · have live := (mem_free.mp hv).1
        simp only [totalPaint,dite_eq_left live,p]
      · have finite := hword.2 c hc
        simp only [List.mem_cons,List.not_mem_nil,or_false] at finite
        omega

private abbrev N := encNat
private abbrev B := encBool
private abbrev V := encList N
private abbrev E := encPair N N
private abbrev H := encPair V (encList E)
private abbrev J := encPair H (encPair E B)
private abbrev A := encOption N

private theorem free_labels_poly : ComputableInPolyTime (fun q : ColourGraph × Edge × Bool => freeLabels q.1 q.2.1)
    J V := by
  let input := fst J N
  let vertex := snd J N
  let ports := input.snd'.fst'
  let first := bool_not.comp (beq vertex ports.fst')
  let last := bool_not.comp (beq vertex ports.snd')
  let labels := (CanonicalResidual.AutarkyProfile.dedup_poly N).comp (fst H (encPair E B)).fst'
  exact filterWithInput (list := fun q : ColourGraph × Edge × Bool => q.1.1.dedup)
    labels (bool_and' first last)

private theorem scoped_poly : ComputableInPolyTime edgesScoped H B := by
  let vertices := (fst H E).fst'
  let edge := snd H E
  exact allWithInput (test := fun (g : ColourGraph) e => g.1.contains e.1 && g.1.contains e.2)
    (snd V (encList E)) (bool_and' (contains vertices edge.fst') (contains vertices edge.snd'))

private theorem valid_words_poly (cap : Nat) : ComputableInPolyTime (validWords cap) J (encList V) := by
  let q := fst J V
  let word := snd J V
  let free := free_labels_poly.comp q
  let length := beq (length_list_binary' word) (length_list_binary' free)
  let fit := ColourApexFold.TwoPortProjection.properIndexed_poly.comp (q.prod ((zip N N).comp (free.prod word)))
  exact filterWithInput (test := validWord) (const (encOut := encList V) (paletteWords cap)) (bool_and' length fit)

theorem bounded_count_poly (cap : Nat) : ComputableInPolyTime (boundedCount cap) J A := by
  let q := id' (encIn := J)
  let ports := q.snd'.fst'
  let distinct := bool_not.comp (beq ports.fst' ports.snd')
  let covered := scoped_poly.comp q.fst'
  let small := binary_le' (length_list_binary' free_labels_poly) (const (encOut := N) cap)
  let ready := bool_and' (bool_and' distinct covered) small
  exact ready.ite ((optionSome N).comp (length_list_binary' (valid_words_poly cap))) (const none)

theorem bounded_count_available {g : ColourGraph} {e : Edge} {same : Bool} {cap : Nat}
    (different : e.1 ≠ e.2) (scope : ColourApexFold.PairQuotient.ScopedEdges g)
    (small : (g.1.dedup.filter fun v => v != e.1 && v != e.2).length ≤ cap) :
    ∃ n, boundedCount cap (g,e,same) = some n := by
  have edges : edgesScoped g = true := by
    apply List.all_eq_true.mpr
    intro uv used
    exact Bool.and_eq_true_iff.mpr
      ⟨List.contains_iff_mem.mpr (scope uv used).1,List.contains_iff_mem.mpr (scope uv used).2⟩
  refine ⟨(validWords cap (g,e,same)).length,?_⟩
  have apart : (e.1 != e.2) = true := bne_iff_ne.mpr different
  have size : decide ((freeLabels g e).length ≤ cap) = true := decide_eq_true small
  change (if ((e.1 != e.2) && edgesScoped g && decide ((freeLabels g e).length ≤ cap)) then
    some (validWords cap (g,e,same)).length else none) = some (validWords cap (g,e,same)).length
  rw [apart,edges,size]
  rfl

theorem colours_positive (g : ColourGraph) :
    0 < (colourings g).card ↔ ColourApexFold.Colourable g 3 := by
  rw [Finset.card_pos]
  constructor
  · rintro ⟨p,used⟩
    refine ⟨totalPaint p,?_⟩
    intro u hu v hv edge
    simp only [totalPaint,dite_eq_left hu,dite_eq_left hv]
    exact member_colours.mp used _ _ edge
  · rintro ⟨p,proper⟩
    refine ⟨fun v => p v.val,member_colours.mpr ?_⟩
    intro v w link
    exact proper v.val (List.mem_toFinset.mp v.property) w.val (List.mem_toFinset.mp w.property) link

def solveBounded (cutCap localCap : Nat) (f : CNF Nat) : Option Bool :=
  (countColourTwoPortCNF cutCap (boundedCount localCap) f).map fun n => decide (0 < n)

theorem solve_bounded_exact {cutCap localCap : Nat} {f : CNF Nat} {b : Bool}
    (answer : solveBounded cutCap localCap f = some b) : b = true ↔ f.Satisfiable := by
  obtain ⟨n,counter,verdict⟩ := Option.map_eq_some_iff.mp answer
  obtain ⟨g,read,hit⟩ := Option.bind_eq_some_iff.mp counter
  have count := count_graph_exact (bounded_count_exact localCap) hit
  rw [← verdict,decide_eq_true_eq,count]
  exact (colours_positive g).trans ((read_colour_exact read).symm.trans (parity_source_sat f))

theorem solve_bounded_poly (cutCap localCap : Nat) :
    ComputableInPolyTime (solveBounded cutCap localCap) encCNF (encOption B) := by
  let q := count_colour_two_port_cnf_poly cutCap (bounded_count_poly localCap)
  let positive := binary_lt' (const (encIn := N) (encOut := N) 0) (id' (encIn := N))
  exact (optionElimWithInput (body := fun (_ : CNF Nat) n => some (decide (0 < n))) q
    (const (encOut := encOption B) none) ((optionSome B).comp (positive.comp (snd encCNF N)))).of_enc_eq
    (fun f => by unfold solveBounded; cases countColourTwoPortCNF cutCap (boundedCount localCap) f <;> rfl)

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass.ColourObstruction.TwoPortCount
