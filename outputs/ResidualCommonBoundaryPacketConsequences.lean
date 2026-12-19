import ResidualCommonBoundaryPacketCachedChecks
import ResidualCommonBoundaryUnitRoutingNative

namespace CanonicalResidual.PrivateLinkComponents.Projection.CommonBoundary.PacketConsequences

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.PinSummary.ExteriorScope
open CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.BinaryDomain.ImplicationCover
  (falsifiable falsifiable_exact falsifiable_poly)
open PacketSharing (Packet Binary Independent fits)

set_option maxHeartbeats 1500000

abbrev Lit := Literal Nat
abbrev Oracle := GuardImplicationTable.Oracle

def support (p : PacketSharing.Input) : List Nat :=
  (p.1 ++ p.2.flatMap fun g => g.1 ++ g.2).distinctVars

abbrev pool := BinaryCoreSummary.catalog (V := Nat)

def consequence (before left right : Oracle) (r : Clause Nat) : Bool :=
  falsifiable before r && !falsifiable left r && !falsifiable right r

def learnOne (b : CNF Nat) (before : Oracle) (rows : CNF Nat) (g : Packet) : CNF Nat :=
  let left := GuardImplicationTable.build (b ++ g.1)
  let right := GuardImplicationTable.build (b ++ g.2)
  rows.filter (consequence before left right)

def learned (p : PacketSharing.Input) : CNF Nat :=
  let before := GuardImplicationTable.build p.1
  let rows := pool (support p)
  (p.2.flatMap (learnOne p.1 before rows)).dedup

def tighten (p : PacketSharing.Input) : PacketSharing.Input := (p.1 ++ learned p,p.2)

def Entails (b : CNF Nat) (g : Packet) (r : Clause Nat) : Prop :=
  ∀ a, b.eval a = true → (g.1.eval a = true ∨ g.2.eval a = true) → r.eval a = true

theorem pool_width (names : List Nat) : Binary (pool names) := by
  exact fun r hit => ((BinaryCoreSummary.catalog_spec names r).mp hit).1

theorem pool_covers {names : List Nat} {r : Clause Nat}
    (small : r.length ≤ 2) (scope : ∀ l ∈ r, l.1 ∈ names) : r ∈ pool names := by
  exact (BinaryCoreSummary.catalog_spec names r).mpr ⟨small,scope⟩

private theorem binary_append {x y : CNF Nat} (hx : Binary x) (hy : Binary y) : Binary (x ++ y) :=
  fun r hr => (List.mem_append.mp hr).elim (hx r) (hy r)

theorem consequence_exact {b : CNF Nat} {g : Packet} (hb : Binary b)
    (hl : Binary g.1) (hr : Binary g.2) (r : Clause Nat) :
    consequence (GuardImplicationTable.build b) (GuardImplicationTable.build (b ++ g.1))
      (GuardImplicationTable.build (b ++ g.2)) r = true ↔
      (∃ a, b.eval a = true ∧ r.eval a = false) ∧ Entails b g r := by
  simp only [consequence,Bool.and_eq_true,Bool.not_eq_true',← Bool.not_eq_true,
    falsifiable_exact hb,falsifiable_exact (binary_append hb hl),falsifiable_exact (binary_append hb hr),
    CNF.eval_append]
  constructor
  · rintro ⟨⟨witness,noL⟩,noR⟩
    refine ⟨witness,fun a model either => ?_⟩
    cases answer : r.eval a
    · exact False.elim (either.elim
        (fun pay => noL ⟨a,⟨model,pay⟩,by simp [answer]⟩)
        (fun pay => noR ⟨a,⟨model,pay⟩,by simp [answer]⟩))
    · rfl
  · rintro ⟨witness,forces⟩
    exact ⟨⟨witness,fun ⟨a,⟨base,option⟩,off⟩ => off (forces a base (.inl option))⟩,
      fun ⟨a,⟨base,option⟩,off⟩ => off (forces a base (.inr option))⟩

theorem learned_width (p : PacketSharing.Input) : Binary (learned p) := by
  intro r hr
  obtain ⟨g,_,there⟩ := List.mem_flatMap.mp (List.mem_dedup.mp hr)
  exact pool_width _ r (List.mem_filter.mp there).1

theorem learned_count (p : PacketSharing.Input) :
    (learned p).length ≤ 1 + 2 * (support p).length + 4 * (support p).length^2 := by
  rw [← BinaryCoreSummary.catalog_length]
  apply (List.nodup_dedup _).length_le_of_subset
  intro r hit
  obtain ⟨_,_,used⟩ := List.mem_flatMap.mp (List.mem_dedup.mp hit)
  exact (List.mem_filter.mp used).1

theorem tighten_fits {p : PacketSharing.Input} (small : fits p = true) : fits (tighten p) = true := by
  obtain ⟨b,g⟩ := (PacketSharing.fits_iff ..).mp small
  exact (PacketSharing.fits_iff ..).mpr ⟨binary_append b (learned_width p),g⟩

theorem tighten_exact {p : PacketSharing.Input} (small : fits p = true) (a : Nat → Bool) :
    Independent (tighten p) a ↔ Independent p a := by
  obtain ⟨base,packets⟩ := (PacketSharing.fits_iff ..).mp small
  constructor
  · rintro ⟨frame,all⟩
    exact ⟨(Bool.and_eq_true_iff.mp (by simpa only [tighten,CNF.eval_append] using frame)).1,all⟩
  · rintro ⟨model,all⟩
    refine ⟨?_,all⟩
    simp only [tighten,CNF.eval_append,Bool.and_eq_true]
    refine ⟨model,(CNF.eval_eq_true_iff ..).mpr ?_⟩
    intro r used
    obtain ⟨g,source,picked⟩ := List.mem_flatMap.mp (List.mem_dedup.mp used)
    have w := packets g source
    have accepted := (List.mem_filter.mp picked).2
    exact ((consequence_exact base w.1 w.2 r).mp accepted).2 a model (all g source)

theorem learns_consequence {p : PacketSharing.Input} (small : fits p = true) {g : Packet} (used : g ∈ p.2)
    {r : Clause Nat} (within : r ∈ pool (support p)) (new : ∃ a, p.1.eval a = true ∧ r.eval a = false)
    (entails : Entails p.1 g r) : r ∈ learned p := by
  obtain ⟨base,packets⟩ := (PacketSharing.fits_iff ..).mp small
  have two := packets g used
  exact List.mem_dedup.mpr (List.mem_flatMap.mpr ⟨g,used,
    List.mem_filter.mpr ⟨within,(consequence_exact base two.1 two.2 r).mpr ⟨new,entails⟩⟩⟩)

/-- Each packet may have its own relative binary representation. -/
def IndividuallyBinary (p : PacketSharing.Input) : Prop :=
  ∀ g ∈ p.2, ∃ f : CNF Nat, Binary f ∧
    (∀ r ∈ f, ∀ l ∈ r, l.1 ∈ support p) ∧
    ∀ a, p.1.eval a = true → (f.eval a = true ↔ g.1.eval a = true ∨ g.2.eval a = true)

theorem learned_binary_exact {p : PacketSharing.Input} (small : fits p = true) (repr : IndividuallyBinary p)
    (a : Nat → Bool) : (tighten p).1.eval a = true ↔ Independent p a := by
  refine ⟨?_,fun model => ((tighten_exact small a).mpr model).1⟩
  intro frame
  have both : p.1.eval a = true ∧ (learned p).eval a = true := by
    simpa only [tighten,CNF.eval_append,Bool.and_eq_true] using frame
  refine ⟨both.1,fun g used => ?_⟩
  obtain ⟨f,width,scope,same⟩ := repr g used
  apply (same a both.1).mp
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r hr
  by_contra bad
  have off : r.eval a = false := Bool.eq_false_iff.mpr bad
  have within := pool_covers (width r hr) (scope r hr)
  have entails : Entails p.1 g r := fun w base either =>
    (CNF.eval_eq_true_iff ..).mp ((same w base).mpr either) r hr
  exact bad ((CNF.eval_eq_true_iff ..).mp both.2 r
    (learns_consequence small used within ⟨a,both.1,off⟩ entails))

def pays (ts : Clause Nat) (p : PacketSharing.Input) : Bool :=
  p.2.all fun g => PacketCachedChecks.holds ts g.1 || PacketCachedChecks.holds ts g.2

def finish (p : PacketSharing.Input) : Option Bool :=
  let ts := TwoSAT.chosenLiterals p.1
  if PacketCachedChecks.holds ts p.1 then
    if pays ts p then some true else PacketCachedChecks.run p
  else some false

def run (p : PacketSharing.Input) : Option Bool := if fits p then finish (tighten p) else none

private theorem pays_model (p : PacketSharing.Input) (ts : Clause Nat) (base : PacketCachedChecks.holds ts p.1 = true) :
    pays ts p = true ↔ Independent p (fun v => ts.contains (v,true)) := by
  simp only [pays,List.all_eq_true,Bool.or_eq_true,Independent]
  exact ⟨fun all => ⟨base,all⟩,And.right⟩

private theorem chosen_iff {b : CNF Nat} (thin : Binary b) :
    PacketCachedChecks.holds (TwoSAT.chosenLiterals b) b = true ↔ b.Satisfiable := by
  have gate : b.all RawPacketEntry.short = true := List.all_eq_true.mpr
    (fun r hr => decide_eq_true (thin r hr))
  have same : PacketCachedChecks.holds (TwoSAT.chosenLiterals b) b = TwoSAT.solve b := by
    simpa only [PacketCachedChecks.solve,ite_eq_left gate] using PacketCachedChecks.solve_eq b
  rw [same,TwoSAT.solve_eq_true_iff]
  exact and_iff_right thin

theorem finish_correct {p : PacketSharing.Input} (thin : Binary p.1) {result : Bool} (out : finish p = some result) :
    result = true ↔ ∃ a, Independent p a := by
  unfold finish at out
  dsimp only at out
  split at out
  · rename_i base
    split at out
    · rename_i success
      have eq := Option.some.inj out
      subst result
      exact ⟨fun _ => ⟨_,(pays_model p _ base).mp success⟩,fun _ => rfl⟩
    · exact PacketCachedChecks.run_correct out
  · rename_i off
    have eq := Option.some.inj out
    subst result
    refine ⟨fun no => Bool.false_ne_true no |>.elim,fun ⟨a,model⟩ => ?_⟩
    exact (off ((chosen_iff thin).mpr ⟨a,model.1⟩)).elim

theorem run_correct {p : PacketSharing.Input} {result : Bool} (out : run p = some result) :
    result = true ↔ ∃ a, Independent p a := by
  unfold run at out
  split at out
  · rename_i small
    have base := ((PacketSharing.fits_iff ..).mp (tighten_fits small)).1
    exact (finish_correct base out).trans (exists_congr (tighten_exact small))
  · contradiction

theorem decides_individually_binary {p : PacketSharing.Input} (small : fits p = true) (repr : IndividuallyBinary p) :
    run p = some (PacketCachedChecks.solve (tighten p).1) := by
  let q := tighten p
  let ts := TwoSAT.chosenLiterals q.1
  have thin : Binary q.1 := ((PacketSharing.fits_iff ..).mp (tighten_fits small)).1
  have gate : q.1.all RawPacketEntry.short = true := List.all_eq_true.mpr
    (fun r hr => decide_eq_true (thin r hr))
  have decision : PacketCachedChecks.solve q.1 = PacketCachedChecks.holds ts q.1 := by
    simp [PacketCachedChecks.solve,gate,ts]
  change run p = some (PacketCachedChecks.solve q.1)
  rw [decision]
  rw [run,ite_eq_left small]
  change (if PacketCachedChecks.holds ts q.1 then
      if pays ts q then some true else PacketCachedChecks.run q
    else some false) = _
  by_cases model : PacketCachedChecks.holds ts q.1 = true
  · have original := (learned_binary_exact small repr _).mp model
    have paysAll := (pays_model q ts model).mpr ((tighten_exact small _).mpr original)
    simp [model,paysAll]
  · simp [model]

def raw (f : CNF Nat) : Option Bool :=
  if f.all (fun r => decide (r.length ≤ 3)) then
    let p := RawPacketEntry.splitRows f
    let c := RawPacketEntry.chart p
    if PacketCachedChecks.solve c then run (PacketCachedChecks.extract p c) else none
  else none

theorem raw_correct {f : CNF Nat} {result : Bool} (out : raw f = some result) :
    result = true ↔ f.Satisfiable := by
  unfold raw at out
  split at out
  · dsimp only at out
    split at out
    · rename_i yes
      rw [PacketCachedChecks.solve_eq] at yes
      have model := TwoSAT.eval_assignment_of_mem ((TwoSAT.solve_eq_true_iff_mem ..).mp yes)
      have equivalent := RawPacketEntry.organize_sat model
      have partition : ((RawPacketEntry.splitRows f).1 ++ (RawPacketEntry.splitRows f).2).Perm f :=
        List.filter_append_perm _ _
      have frame : ((RawPacketEntry.splitRows f).1 ++ (RawPacketEntry.splitRows f).2).Satisfiable ↔
          f.Satisfiable := by
        simp only [CNF.Satisfiable,CNF.eval_eq_true_iff,partition.mem_iff]
      exact (run_correct out).trans (equivalent.symm.trans frame)
    · contradiction
  · contradiction

private abbrev N := encNat
private abbrev U := encUnary
private abbrev B := encBool
private abbrev L := encPair N B
private abbrev R := encList L
private abbrev C := encCNF
private abbrev G := encPair C C
private abbrev GS := encList G
private abbrev I := PacketSharing.encInput
private abbrev Ns := encList N
private abbrev O := GuardImplicationTable.encOracle
private abbrev Os := encPair O (encPair O O)
private abbrev Sc := encPair Os C
private abbrev Before := encPair (encPair C O) C
private abbrev X := encPair Before G

attribute [local irreducible] ComputableInPolyTime

theorem support_poly : ComputableInPolyTime support I Ns := by
  have pair := listAppend' (fst C C) (snd C C)
  have rows := flatMapWithInput (f := fun (_ : PacketSharing.Input) g => g.1 ++ g.2)
    (snd C GS) (pair.comp (snd I G))
  exact SAT.computableInPolyTime_distinctVars.comp (listAppend' (fst C GS) rows)

theorem pool_poly : ComputableInPolyTime pool Ns C := by
  let ls := UnitProjection.literals_poly
  have units := (map (cons' (id' (encIn := L)) (const []))).comp ls
  let q := fst (encPair R L) L
  let pair := cons' q.snd' (cons' (snd (encPair R L) L) (const []))
  have each := mapWithInput
    (f := fun (p : Clause Nat × Lit) r => [p.2,r]) (fst R L) pair
  have pairs : ComputableInPolyTime (fun ls : Clause Nat => ls.flatMap fun l => ls.map fun r => [l,r]) R C :=
    flatMapWithInput (id' (encIn := R)) each
  exact cons' (const (encOut := R) []) (listAppend' units (pairs.comp ls))

private theorem consequence_poly : ComputableInPolyTime
    (fun q : (Oracle × (Oracle × Oracle)) × Clause Nat => consequence q.1.1 q.1.2.1 q.1.2.2 q.2)
    (encPair Os R) B := by
  let ctx := fst Os R
  let r := snd Os R
  let first := falsifiable_poly.comp (ctx.fst'.prod r)
  let left := falsifiable_poly.comp (ctx.snd'.fst'.prod r)
  let right := falsifiable_poly.comp (ctx.snd'.snd'.prod r)
  exact bool_and' (bool_and' first (bool_not.comp left)) (bool_not.comp right)

private theorem scan_poly : ComputableInPolyTime
    (fun t : (Oracle × (Oracle × Oracle)) × CNF Nat =>
      t.2.filter (consequence t.1.1 t.1.2.1 t.1.2.2)) Sc C := by
  let args := (fst Sc R).fst'.prod (snd Sc R)
  exact filterWithInput
    (test := fun (t : (Oracle × (Oracle × Oracle)) × CNF Nat) r => consequence t.1.1 t.1.2.1 t.1.2.2 r)
    (snd Os C) (consequence_poly.comp args)

attribute [local irreducible] GuardImplicationTable.build falsifiable in
theorem learnOne_poly : ComputableInPolyTime
    (fun q : ((CNF Nat × Oracle) × CNF Nat) × Packet => learnOne q.1.1.1 q.1.1.2 q.1.2 q.2) X C := by
  let ctx := fst Before G
  let b := ctx.fst'.fst'
  let old := ctx.fst'.snd'
  let g := snd Before G
  let left := GuardImplicationTable.build_poly.comp (listAppend' b g.fst')
  let right := GuardImplicationTable.build_poly.comp (listAppend' b g.snd')
  have form : ComputableInPolyTime
      (fun q : ((CNF Nat × Oracle) × CNF Nat) × Packet =>
        ((q.1.1.2,(GuardImplicationTable.build (q.1.1.1 ++ q.2.1),
          GuardImplicationTable.build (q.1.1.1 ++ q.2.2))),q.1.2)) X Sc :=
    ((old.prod (left.prod right)).prod ctx.snd').of_enc_eq (fun _ => rfl)
  exact (scan_poly.comp form).of_enc_eq (fun _ => by unfold learnOne; rfl)

attribute [local irreducible] learnOne GuardImplicationTable.build in
theorem learned_poly : ComputableInPolyTime learned I C := by
  let b := fst C GS
  let frame := (b.prod (GuardImplicationTable.build_poly.comp b)).prod (pool_poly.comp support_poly)
  let pair := encPair Before GS
  have args : ComputableInPolyTime
      (fun q : (((CNF Nat × Oracle) × CNF Nat) × List Packet) × Packet => (q.1.1,q.2))
      (encPair pair G) X := (fst pair G).fst'.prod (snd pair G)
  have step : ComputableInPolyTime
      (fun q : (((CNF Nat × Oracle) × CNF Nat) × List Packet) × Packet =>
        learnOne q.1.1.1.1 q.1.1.1.2 q.1.1.2 q.2) (encPair pair G) C :=
    (learnOne_poly.comp args).of_enc_eq (fun _ => rfl)
  have scan := flatMapWithInput
    (f := fun (x : ((CNF Nat × Oracle) × CNF Nat) × List Packet) g =>
      learnOne x.1.1.1 x.1.1.2 x.1.2 g)
    (snd Before GS) step
  exact ((AutarkyProfile.dedup_poly R).comp (scan.comp (frame.prod (snd C GS)))).of_enc_eq
    (fun _ => by unfold learned; rfl)

theorem tighten_poly : ComputableInPolyTime tighten I I :=
  (listAppend' (fst C GS) learned_poly).prod (snd C GS)

private theorem holds_poly : ComputableInPolyTime
    (fun q : Clause Nat × CNF Nat => PacketCachedChecks.holds q.1 q.2) (encPair R C) B := by
  let T := encPair R C
  let Row := encPair T R
  let ctx := fst Row L
  let literal := snd Row L
  let fact := contains ctx.fst'.fst' (literal.fst'.prod (const (encOut := B) true))
  let test := beq fact literal.snd'
  have checkRow := anyWithInput (test := fun (q : (Clause Nat × CNF Nat) × Clause Nat) l =>
    (q.1.1.contains (l.1,true)) == l.2) (snd T R) test
  exact allWithInput (snd R C) checkRow

private theorem pays_poly :
    ComputableInPolyTime (fun q : Clause Nat × PacketSharing.Input => pays q.1 q.2) (encPair R I) B := by
  let args := fst (encPair R I) G
  let g := snd (encPair R I) G
  let first := holds_poly.comp (args.fst'.prod g.fst')
  let second := holds_poly.comp (args.fst'.prod g.snd')
  have check : ComputableInPolyTime
      (fun q : (Clause Nat × PacketSharing.Input) × Packet =>
        PacketCachedChecks.holds q.1.1 q.2.1 || PacketCachedChecks.holds q.1.1 q.2.2)
      (encPair (encPair R I) G) B := bool_or' first second
  exact allWithInput
    (test := fun (q : Clause Nat × PacketSharing.Input) g =>
      PacketCachedChecks.holds q.1 g.1 || PacketCachedChecks.holds q.1 g.2)
    (snd R I).snd' check

theorem finish_poly : ComputableInPolyTime finish I (encOption B) := by
  let T := encPair R I
  let choose := TwoSAT.computableInPolyTime_chosenLiterals.comp (fst C GS)
  let accepted := holds_poly.comp ((fst R I).prod (snd R I).fst')
  let fallback := PacketCachedChecks.run_poly.comp (snd R I)
  have decide : ComputableInPolyTime (fun q : Clause Nat × PacketSharing.Input =>
      if PacketCachedChecks.holds q.1 q.2.1 then
        if pays q.1 q.2 then some true else PacketCachedChecks.run q.2
      else some false) T (encOption B) :=
    accepted.ite (pays_poly.ite (const (some true)) fallback) (const (some false))
  exact decide.comp (choose.prod id')

theorem run_poly : ComputableInPolyTime run I (encOption B) := by
  let thin := computableInPolyTime_all_length_le 2
  let ok := bool_and' (thin.comp (fst C C)) (thin.comp (snd C C))
  have fit : ComputableInPolyTime fits I B :=
    bool_and' (thin.comp (fst C GS)) (allWithInput (snd C GS) (ok.comp (snd I G)))
  exact fit.ite (finish_poly.comp tighten_poly) (const none)

theorem raw_poly : ComputableInPolyTime raw C (encOption B) := by
  let P := encPair C C
  let short : ComputableInPolyTime RawPacketEntry.short R B := unary_le' (length_list L) (const 2)
  have split : ComputableInPolyTime RawPacketEntry.splitRows C P :=
    (filter short).prod (filter (bool_not.comp short))
  have emit : ComputableInPolyTime (fun p : RawPacketEntry.Parts × CNF Nat => PacketCachedChecks.extract p.1 p.2)
      (encPair P C) I := RawPacketEntry.extract_poly.of_enc_eq
        (fun q => by rw [PacketCachedChecks.extract_eq])
  have gate : ComputableInPolyTime (fun p : RawPacketEntry.Parts × CNF Nat =>
      if PacketCachedChecks.solve p.2 then run (PacketCachedChecks.extract p.1 p.2) else none)
      (encPair P C) (encOption B) :=
    (PacketCachedChecks.solve_poly.comp (snd P C)).ite (run_poly.comp emit) (const none)
  exact (computableInPolyTime_all_length_le 3).ite
    (gate.comp ((id'.prod RawPacketEntry.chart_poly).comp split)) (const none)

private def bitPacket (v : Nat) : Packet := ([[(v,true)]],[[(v,false)]])

private def opposite : CNF Nat := [[(0,true),(1,true)],[(0,false),(1,false)]]

private def comparison : PacketSharing.Input := ([],[bitPacket 0,bitPacket 1,(opposite,opposite)])

theorem comparison_individually_binary : IndividuallyBinary comparison := by
  intro g used
  simp only [comparison,List.mem_cons,List.not_mem_nil,or_false] at used
  have bitRepresentation (v : Nat) (a : Nat → Bool) :
      (CNF.eval a [] = true ↔ (bitPacket v).1.eval a = true ∨ (bitPacket v).2.eval a = true) := by
    cases flag : a v <;> simp [bitPacket,flag,Literal.eval]
  rcases used with rfl | rfl | rfl
  · exact ⟨[],by simp [Binary],by simp,fun a _ => bitRepresentation 0 a⟩
  · exact ⟨[],by simp [Binary],by simp,fun a _ => bitRepresentation 1 a⟩
  · refine ⟨opposite,by simp [opposite,Binary],?_,fun _ _ =>
      ⟨fun yes => .inl yes,fun hit => hit.elim id id⟩⟩
    intro r hr l hl
    simp only [opposite,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl | rfl <;>
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hl <;>
      rcases hl with rfl | rfl <;> decide

private def rawComparison : CNF Nat :=
  [[(2,false)],[(0,true),(0,false)],[(1,true),(1,false)],
    [(3,true),(0,true),(2,true)],[(3,false),(0,false),(2,true)],
    [(4,true),(1,true),(2,true)],[(4,false),(1,false),(2,true)],
    [(5,true),(0,true),(1,true)],[(5,true),(0,false),(1,false)],
    [(5,false),(0,true),(1,true)],[(5,false),(0,false),(1,false)]]

#print axioms consequence_exact
#print axioms learned_count
#print axioms tighten_exact
#print axioms learns_consequence
#print axioms learned_binary_exact
#print axioms decides_individually_binary
#print axioms run_correct
#print axioms raw_correct
#print axioms learned_poly
#print axioms run_poly
#print axioms raw_poly
#print axioms comparison_individually_binary

#eval (PacketCachedChecks.raw rawComparison,raw rawComparison)

end CanonicalResidual.PrivateLinkComponents.Projection.CommonBoundary.PacketConsequences
