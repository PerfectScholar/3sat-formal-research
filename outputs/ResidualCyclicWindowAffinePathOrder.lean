import ResidualCyclicWindowAffineCutStreamNative

/-! Recover an ordering from the two-component projections of an affine board,
and validate that no additional relation was lost by using those projections. -/
namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.PathOrder

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin
open AffineAbsorption (State)
open AffineRows (Eqn)
open TwoTerminal (Names)
open PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors
open AffineRelativeBasis (holds_append)

set_option maxHeartbeats 1500000
set_option maxRecDepth 15500

abbrev Blocks := List Names
abbrev Chart := Names × Rows
abbrev Packet := (Names × Names) × Rows

def charts (s : State) : List Chart :=
  (Marginal.layout s).map fun g => (g,Marginal.projectTo s.1 g)

def packet (es : Rows) (a b : Chart) : Packet :=
  ((a.1,b.1),AffineRelativeBasis.select (a.2 ++ b.2) (Marginal.projectTo es (a.1 ++ b.1)))

def packets (es : Rows) (cs : List Chart) : List Packet :=
  cs.zipIdx.flatMap fun (c,i) => (cs.drop (i+1)).map (packet es c)

def links (es : Rows) (cs : List Chart) : List Packet :=
  (packets es cs).filter fun p => !p.2.isEmpty

def reconstruction (cs : List Chart) (ls : List Packet) : Rows :=
  cs.flatMap Prod.snd ++ ls.flatMap Prod.snd

def covers (es : Rows) (back : Rows) : Bool :=
  es.all fun e => AffineWidthTwo.implies (back,e)

private theorem projection_models (es : Rows) (g : Names) {a : Nat → Bool} (src : es.Holds a) :
    (Marginal.projectTo es g).Holds a :=
  (AffineRows.project_exact ..).mpr ⟨a,fun _ _ => rfl,src⟩

private theorem packet_origin {es : Rows} {cs : List Chart} {p : Packet}
    (chosen : p ∈ links es cs) :
    ∃ a ∈ cs, ∃ b ∈ cs, p = packet es a b := by
  obtain ⟨⟨a,i⟩,here,hp⟩ := List.mem_flatMap.mp (List.mem_filter.mp chosen).1
  obtain ⟨b,there,rfl⟩ := List.mem_map.mp hp
  exact ⟨a,List.fst_mem_of_mem_zipIdx here,b,List.mem_of_mem_drop there,rfl⟩

private theorem projected_origin {es : Rows} {a b : Chart} {e : Eqn}
    (used : e ∈ (packet es a b).2) : e ∈ Marginal.projectTo es (a.1 ++ b.1) :=
  List.mem_reverse.mp ((AffineRelativeBasis.select_sublist (a.2 ++ b.2) (Marginal.projectTo es (a.1 ++ b.1))).subset used)

theorem reconstruction_entailed (s : State) {a : Nat → Bool} (source : s.1.Holds a) :
    (reconstruction (charts s) (links s.1 (charts s))).Holds a := by
  intro e he
  rcases List.mem_append.mp he with one | two
  · obtain ⟨c,found,used⟩ := List.mem_flatMap.mp one
    obtain ⟨g,_,rfl⟩ := List.mem_map.mp found
    exact projection_models s.1 g source e used
  · obtain ⟨p,found,used⟩ := List.mem_flatMap.mp two
    obtain ⟨c,_,d,_,rfl⟩ := packet_origin found
    exact projection_models s.1 (c.1 ++ d.1) source e (projected_origin used)

theorem covers_exact (es back : Rows) :
    covers es back = true ↔ ∀ a, back.Holds a → es.Holds a := by
  simp only [covers,List.all_eq_true,AffineWidthTwo.implies_exact,AffineSystem.Holds]
  exact ⟨fun h a m e he => h e he a m,fun h e he a m => h a m e he⟩

theorem reconstruction_exact (s : State)
    (ok : covers s.1 (reconstruction (charts s) (links s.1 (charts s))) = true)
    (a : Nat → Bool) : (reconstruction (charts s) (links s.1 (charts s))).Holds a ↔ s.1.Holds a :=
  ⟨(covers_exact ..).mp ok a,fun h => reconstruction_entailed s h⟩

private theorem projected_names {es : Rows} {g : Names} {e : Eqn}
    (used : e ∈ Marginal.projectTo es g) : e.vars ⊆ XORSAT.labels es :=
  (AffineRows.project_board es (outsideNames es g) e used).subset

theorem reconstruction_names (s : State) {e : Eqn}
    (used : e ∈ reconstruction (charts s) (links s.1 (charts s))) : e.vars ⊆ XORSAT.labels s.1 := by
  rcases List.mem_append.mp used with one | two
  · obtain ⟨c,found,he⟩ := List.mem_flatMap.mp one
    obtain ⟨g,_,rfl⟩ := List.mem_map.mp found
    exact projected_names he
  · obtain ⟨p,found,he⟩ := List.mem_flatMap.mp two
    obtain ⟨c,_,d,_,rfl⟩ := packet_origin found
    exact projected_names (projected_origin he)

def crosses (past : Names) (e : Eqn) : Bool :=
  e.vars.any past.contains && e.vars.any (fun v => !past.contains v)

private theorem uncut {e : Eqn} {past : Names}
    (known : e.vars ⊆ XORSAT.labels es) (notCross : crosses past e = false) :
    e.vars ⊆ past ∨ e.vars ⊆ outsideNames es past := by
  by_cases left : e.vars.any past.contains = true
  · left
    intro v hv
    by_contra absent
    simp [crosses,left] at notCross
    exact absent (notCross v hv)
  · right
    intro v hv
    have absent : v ∉ past := fun inside =>
      left (List.any_eq_true.mpr ⟨v,hv,List.contains_iff_mem.mpr inside⟩)
    simp [outsideNames,known hv,absent]

private theorem cutBoard_entails {es : Rows} {past : Names} {e : Eqn} {a : Nat → Bool}
    (base : (CutStream.cutBoard es past).Holds a)
    (entailed : ∀ b, es.Holds b → e.Holds b)
    (scope : e.vars ⊆ past ∨ e.vars ⊆ outsideNames es past) : e.Holds a := by
  have implied (g : Names) (visible : e.vars ⊆ g) (localModel : (Marginal.projectTo es g).Holds a) :
      e.Holds a := by
    obtain ⟨b,same,src⟩ := (AffineRows.project_exact ..).mp localModel
    have model := entailed b src
    have agree (v : Nat) (hv : v ∈ e.vars) : b v = a v := same v (by simp [outsideNames,visible hv])
    unfold AffineEquation.Holds at model ⊢
    rwa [← List.map_congr_left agree]
  have both := (holds_append ..).mp base
  rcases scope with left | right
  · exact implied past left both.1
  · exact implied (outsideNames es past) right both.2

/-- Only rows crossing the cut can contribute to the cut rank in any equivalent
affine presentation. -/
theorem cut_rank_le_crossing (es back : Rows) (past : Names) (live : XORSAT.Satisfiable es)
    (same : ∀ a, back.Holds a ↔ es.Holds a) (range : ∀ e ∈ back, e.vars ⊆ XORSAT.labels es) :
    (CutStream.cutRows es past).length ≤ (back.filter (crosses past)).length := by
  have consistent : XORSAT.Satisfiable (es ++ CutStream.cutBoard es past) := by
    obtain ⟨a,src⟩ := live
    exact ⟨a,(holds_append ..).mpr ⟨src,(holds_append ..).mpr
      ⟨projection_models es past src,projection_models es _ src⟩⟩⟩
  apply AffineRelativeBasis.select_minimal _ es _ consistent
  intro a base
  constructor
  · intro edge
    apply (same a).mp
    intro e he
    by_cases hit : crosses past e = true
    · exact edge e (List.mem_filter.mpr ⟨he,hit⟩)
    · exact cutBoard_entails base (fun b src => ((same b).mpr src) e he)
        (uncut (range e he) (Bool.eq_false_iff.mpr hit))
  · exact fun src e he => ((same a).mpr src) e (List.mem_filter.mp he).1

private theorem crosses_mono {past : Names} {e f : Eqn} (inside : e.vars ⊆ f.vars)
    (sign : crosses past e = true) : crosses past f = true := by
  simp only [crosses,Bool.and_eq_true,List.any_eq_true] at sign ⊢
  obtain ⟨⟨x,hx,insideX⟩,⟨y,hy,outsideY⟩⟩ := sign
  exact ⟨⟨x,inside hx,insideX⟩,⟨y,inside hy,outsideY⟩⟩

def crossingPackets (past : Names) (ls : List Packet) : List Packet :=
  ls.filter fun p => crosses past ⟨p.1.1 ++ p.1.2,false⟩

private theorem packet_scope {s : State} {p : Packet} {e : Eqn}
    (used : p ∈ links s.1 (charts s)) (picked : e ∈ p.2) :
    e.vars ⊆ p.1.1 ++ p.1.2 := by
  obtain ⟨a,_,b,_,rfl⟩ := packet_origin used
  exact Marginal.projectTo_scope (projected_origin picked)

private theorem filtered_packets {past : Names} {ls : List Packet}
    (scope : ∀ p ∈ ls, ∀ e ∈ p.2, e.vars ⊆ p.1.1 ++ p.1.2) :
    (ls.flatMap Prod.snd).filter (crosses past) =
      ((crossingPackets past ls).flatMap Prod.snd).filter (crosses past) := by
  induction ls with
  | nil => rfl
  | cons p ls ih =>
    have tail := ih (fun z hz => scope z (List.mem_cons_of_mem _ hz))
    by_cases tested : crosses past ⟨p.1.1 ++ p.1.2,false⟩ = true
    · simp [crossingPackets,tested,List.filter_append,tail]
    · have gone : p.2.filter (crosses past) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro e used h
        exact tested (crosses_mono (scope p List.mem_cons_self e used) h)
      simp [crossingPackets,tested,List.filter_append,gone,tail]

theorem network_cut_bound (s : State) (past : Names) (live : XORSAT.Satisfiable s.1)
    (ok : covers s.1 (reconstruction (charts s) (links s.1 (charts s))) = true)
    (whole : ∀ g ∈ Marginal.layout s, g ⊆ past ∨ (∀ v ∈ g, v ∉ past)) :
    (CutStream.cutRows s.1 past).length ≤
      ((crossingPackets past (links s.1 (charts s))).flatMap Prod.snd).length := by
  have single : ((charts s).flatMap Prod.snd).filter (crosses past) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro e he hit
    obtain ⟨c,found,used⟩ := List.mem_flatMap.mp he
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp found
    have support := Marginal.projectTo_scope used
    simp only [crosses,Bool.and_eq_true,List.any_eq_true] at hit
    rcases whole g hg with left | right
    · obtain ⟨v,hv,outside⟩ := hit.2
      simp [left (support hv)] at outside
    · obtain ⟨v,hv,inside⟩ := hit.1
      exact right v (support hv) (List.contains_iff_mem.mp inside)
  have bound := cut_rank_le_crossing s.1 (reconstruction (charts s) (links s.1 (charts s))) past live
    (reconstruction_exact s ok) (fun _ => reconstruction_names s)
  simp only [reconstruction,List.filter_append,single,List.nil_append] at bound
  rw [filtered_packets (fun _ h _ => packet_scope h)] at bound
  exact bound.trans (List.length_filter_le ..)

def adjacent (ls : List Packet) (a b : Names) : Bool :=
  ls.any fun p => ((p.1.1 == a) && (p.1.2 == b)) || ((p.1.1 == b) && (p.1.2 == a))

abbrev Walk := Blocks × Blocks

def choose (ls : List Packet) (w : Walk) : Option Names :=
  let free := w.1
  let last := w.2.headD []
  (free.find? (adjacent ls last)).orElse fun _ =>
    free.find? (fun g => (free.filter (adjacent ls g)).length ≤ 1)

def peel (ls : List Packet) (w : Walk) : Walk :=
  match choose ls w with
  | none => w
  | some g => (w.1.filter (· != g),g :: w.2)

def walk (gs : Blocks) (ls : List Packet) : Walk :=
  gs.foldl (fun w _ => peel ls w) (gs,[])

def order (gs : Blocks) (ls : List Packet) : Option Blocks :=
  let done := walk gs ls
  if done.1.isEmpty then some done.2.reverse else none

theorem choose_used {ls : List Packet} {w : Walk} {g : Names}
    (chosen : choose ls w = some g) : g ∈ w.1 := by
  unfold choose at chosen
  cases first : w.1.find? (adjacent ls (w.2.headD [])) with
  | none => exact List.mem_of_find?_eq_some (by simpa only [first,Option.orElse_none] using chosen)
  | some v =>
    have eq : v = g := by simpa only [first,Option.orElse_some,Option.some.injEq] using chosen
    exact eq ▸ List.mem_of_find?_eq_some first

theorem peel_perm (ls : List Packet) (w : Walk) (nodup : (w.1 ++ w.2).Nodup) :
    ((peel ls w).1 ++ (peel ls w).2).Perm (w.1 ++ w.2) := by
  cases choice : choose ls w with
  | none => simp [peel,choice]
  | some g =>
    have used := choose_used choice
    have remaining := (List.nodup_append.mp nodup).1
    have gather := List.perm_cons_erase used
    simpa only [peel,choice,← remaining.erase_eq_filter g] using
      (List.perm_middle (a := g) (l₁ := w.1.erase g) (l₂ := w.2)).trans (gather.append_right w.2).symm

private theorem fold_perm (ls : List Packet) (todo : Blocks) (w : Walk)
    (nodup : (w.1 ++ w.2).Nodup) :
    let done := todo.foldl (fun w _ => peel ls w) w
    (done.1 ++ done.2).Perm (w.1 ++ w.2) := by
  induction todo generalizing w with
  | nil => exact List.Perm.refl _
  | cons x xs ih =>
    have p := peel_perm ls w nodup
    exact (ih _ (p.nodup_iff.mpr nodup)).trans p

theorem walk_perm (gs : Blocks) (ls : List Packet) (nodup : gs.Nodup) :
    ((walk gs ls).1 ++ (walk gs ls).2).Perm gs := by
  simpa only [walk,List.append_nil] using fold_perm ls gs (gs,[]) (by simpa using nodup)

theorem order_perm {gs : Blocks} {ls : List Packet} {ordered : Blocks} (nodup : gs.Nodup)
    (out : order gs ls = some ordered) : ordered.Perm gs := by
  by_cases empty : (walk gs ls).1.isEmpty = true
  · have none := List.isEmpty_iff.mp empty
    have eq : (walk gs ls).2.reverse = ordered := by simp [order,empty] at out; exact out
    subst ordered
    exact (List.reverse_perm _).trans (by simpa only [none,List.nil_append] using walk_perm gs ls nodup)
  · simp [order,empty] at out

def suggest (s : State) : Option Blocks :=
  let cs := charts s
  let ls := links s.1 cs
  if covers s.1 (reconstruction cs ls) then order (cs.map Prod.fst) ls else none

theorem suggest_perm {s : State} {gs : Blocks} (hit : suggest s = some gs) :
    gs.Perm (Marginal.layout s) := by
  have shape : (charts s).map Prod.fst = Marginal.layout s := by simp [charts,List.map_map,Function.comp_def]
  have nodup : (Marginal.layout s).Nodup := Bridge.groups_nodup ([],Marginal.ambient s)
  by_cases ok : covers s.1 (reconstruction (charts s) (links s.1 (charts s))) = true
  · exact shape ▸ order_perm (shape.symm ▸ nodup)
      (by simpa only [suggest,ok,ite_true] using hit)
  · simp [suggest,ok] at hit

#print axioms reconstruction_exact
#print axioms reconstruction_names
#print axioms cut_rank_le_crossing
#print axioms network_cut_bound
#print axioms peel_perm
#print axioms walk_perm
#print axioms order_perm
#print axioms suggest_perm

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.PathOrder
