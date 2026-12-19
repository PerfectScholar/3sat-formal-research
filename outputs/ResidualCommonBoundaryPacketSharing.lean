import AffineConditionalSyndromeSharedChoiceNative
import CslibFrontier.Computability.Complexity.Problems.TwoSAT.PolyTime

namespace CanonicalResidual.PrivateLinkComponents.Projection.CommonBoundary.PacketSharing

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open BooleanWitnessAlgebra.Conditional.Syndrome.SharedChoice (deny)

abbrev Packet := CNF Nat × CNF Nat
abbrev Input := CNF Nat × List Packet

def Binary (f : CNF Nat) : Prop := ∀ r ∈ f, r.length ≤ 2

def thin (f : CNF Nat) : Bool := f.all fun r => decide (r.length ≤ 2)

def fits (p : Input) : Bool :=
  thin p.1 && p.2.all (fun g => thin g.1 && thin g.2)

def Independent (p : Input) (a : Nat → Bool) : Prop :=
  p.1.eval a = true ∧ ∀ g ∈ p.2, g.1.eval a = true ∨ g.2.eval a = true

def panel (p : Input) (bit : Bool) : CNF Nat :=
  p.1 ++ p.2.flatMap (fun g => if bit then g.2 else g.1)

def Shared (p : Input) (a : Nat → Bool) : Prop :=
  ∃ bit : Bool, (panel p bit).eval a = true

/-- The left packet is forced to choose true and the right packet false. -/
def Disagreement (b : CNF Nat) (g h : Packet) (a : Nat → Bool) : Prop :=
  b.eval a = true ∧ g.2.eval a = true ∧ h.1.eval a = true ∧
    g.1.eval a ≠ true ∧ h.2.eval a ≠ true

def query (b : CNF Nat) (g h : Packet) (l r : Clause Nat) : CNF Nat :=
  b ++ g.2 ++ h.1 ++ deny l ++ deny r

def bad (b : CNF Nat) (g h : Packet) : Bool :=
  g.1.any fun l => h.2.any fun r => TwoSAT.solve (query b g h l r)

def compatible (p : Input) : Bool :=
  p.2.all fun g => p.2.all fun h => !bad p.1 g h

def panelSat (p : Input) : Bool := TwoSAT.solve (panel p false) || TwoSAT.solve (panel p true)

/-- A model of either panel is sound even when compatibility declines.
    A negative decision requires the compatibility certificate. -/
def run (p : Input) : Option Bool :=
  if fits p then
    let yes := panelSat p
    if compatible p || yes then some yes else none
  else none

theorem fits_iff (p : Input) : fits p = true ↔
    Binary p.1 ∧ ∀ g ∈ p.2, Binary g.1 ∧ Binary g.2 := by
  simp [fits,thin,Binary,List.all_eq_true]

theorem panel_eval (p : Input) (bit : Bool) (a : Nat → Bool) :
    (panel p bit).eval a = true ↔
      p.1.eval a = true ∧ ∀ g ∈ p.2, (if bit then g.2 else g.1).eval a = true := by
  simp only [panel,CNF.eval_append,Bool.and_eq_true]
  rw [CNF.eval_eq_true_iff]
  simp only [List.forall_mem_flatMap,CNF.eval_eq_true_iff]

private theorem panel_binary {p : Input} (small : fits p = true) (bit : Bool) : Binary (panel p bit) := by
  obtain ⟨base,packets⟩ := (fits_iff p).mp small
  intro r used
  rcases List.mem_append.mp used with hb | hp
  · exact base r hb
  · obtain ⟨g,hg,hr⟩ := List.mem_flatMap.mp hp
    cases bit
    · exact (packets g hg).1 r hr
    · exact (packets g hg).2 r hr

private theorem deny_eval (r : Clause Nat) (a : Nat → Bool) :
    (deny r).eval a = true ↔ r.eval a ≠ true := by
  change (deny r).eval a = true ↔ ¬ r.eval a = true
  rw [CNF.eval_eq_true_iff,Clause.eval_eq_true_iff]
  simp only [deny,List.forall_mem_map,Clause.eval_cons,Clause.eval_nil,
    Bool.or_false,Literal.eval,beq_iff_eq]
  constructor
  · rintro h ⟨l,hl,yes⟩
    have off := h l hl
    rw [yes] at off
    cases value : l.2 <;> simp [value] at off
  · intro no l hl
    have off : a l.1 ≠ l.2 := fun eq => no ⟨l,hl,eq⟩
    cases sign : l.2 <;> cases value : a l.1 <;> simp_all

private theorem query_binary {b : CNF Nat} {g h : Packet}
    (bb : Binary b) (gg : Binary g.2) (hh : Binary h.1) (l r : Clause Nat) :
    Binary (query b g h l r) := by
  intro c used
  have pin (s : Clause Nat) (hs : c ∈ deny s) : c.length ≤ 2 := by
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hs
    simp
  simp only [query,List.mem_append] at used
  rcases used with (((hb | hg) | hh') | hl) | hr
  · exact bb c hb
  · exact gg c hg
  · exact hh c hh'
  · exact pin l hl
  · exact pin r hr

theorem bad_iff {b : CNF Nat} {g h : Packet}
    (bb : Binary b) (gg : Binary g.2) (hh : Binary h.1) :
    bad b g h = true ↔ ∃ a, Disagreement b g h a := by
  simp only [bad,List.any_eq_true,TwoSAT.solve_eq_true_iff]
  constructor
  · rintro ⟨l,hl,r,hr,_,a,model⟩
    simp only [query,CNF.eval_append,Bool.and_eq_true,deny_eval] at model
    exact ⟨a,model.1.1.1.1,model.1.1.1.2,model.1.1.2,
      fun yes => model.1.2 ((CNF.eval_eq_true_iff ..).mp yes l hl),
      fun yes => model.2 ((CNF.eval_eq_true_iff ..).mp yes r hr)⟩
  · rintro ⟨a,ba,g1,h0,g0,h1⟩
    have pick (f : CNF Nat) (no : f.eval a ≠ true) :
        ∃ r ∈ f, r.eval a ≠ true := by
      classical
      by_contra missed
      apply no
      apply (CNF.eval_eq_true_iff ..).mpr
      intro r hr
      by_contra off
      exact missed ⟨r,hr,off⟩
    obtain ⟨l,hl,lf⟩ := pick g.1 g0
    obtain ⟨r,hr,rf⟩ := pick h.2 h1
    refine ⟨l,hl,r,hr,query_binary bb gg hh l r,a,?_⟩
    simpa only [query,CNF.eval_append,Bool.and_eq_true,deny_eval] using ⟨⟨⟨⟨ba,g1⟩,h0⟩,lf⟩,rf⟩

theorem compatible_iff {p : Input} (small : fits p = true) :
    compatible p = true ↔ ∀ g ∈ p.2, ∀ h ∈ p.2, ∀ a, ¬ Disagreement p.1 g h a := by
  obtain ⟨base,packets⟩ := (fits_iff p).mp small
  simp only [compatible,List.all_eq_true,Bool.not_eq_true',← Bool.not_eq_true]
  apply forall_congr'
  intro g
  apply imp_congr_right
  intro hg
  apply forall_congr'
  intro h
  apply imp_congr_right
  intro hh
  rw [bad_iff base (packets g hg).2 (packets h hh).1,not_exists]

theorem shared_sound {p : Input} {a : Nat → Bool} (model : Shared p a) : Independent p a := by
  obtain ⟨bit,model⟩ := model
  obtain ⟨base,all⟩ := (panel_eval ..).mp model
  refine ⟨base,fun g hg => ?_⟩
  cases bit
  · exact .inl (all g hg)
  · exact .inr (all g hg)

theorem shared_exact {p : Input} (small : fits p = true) (ok : compatible p = true)
    (a : Nat → Bool) : Independent p a ↔ Shared p a := by
  classical
  refine ⟨?_,shared_sound⟩
  rintro ⟨base,each⟩
  by_cases left : ∀ g ∈ p.2, g.1.eval a = true
  · exact ⟨false,(panel_eval ..).mpr ⟨base,left⟩⟩
  by_cases right : ∀ h ∈ p.2, h.2.eval a = true
  · exact ⟨true,(panel_eval ..).mpr ⟨base,right⟩⟩
  push Not at left right
  obtain ⟨g,hg,g0⟩ := left
  obtain ⟨h,hh,h1⟩ := right
  exact False.elim (((compatible_iff small).mp ok) g hg h hh a
    ⟨base,(each g hg).resolve_left g0,(each h hh).resolve_right h1,g0,h1⟩)

theorem two_packets_exact {b : CNF Nat} {g h : Packet} (small : fits (b,[g,h]) = true) :
    compatible (b,[g,h]) = true ↔ ∀ a, Independent (b,[g,h]) a ↔ Shared (b,[g,h]) a := by
  refine ⟨fun hit => shared_exact small hit,fun correct => (compatible_iff small).mpr ?_⟩
  intro u hu v hv a clash
  have model : Independent (b,[g,h]) a := by
    refine ⟨clash.1,fun candidate hc => ?_⟩
    have g_or_h : candidate = u ∨ candidate = v := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hu hv hc
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      · exact False.elim (clash.2.2.2.1 clash.2.2.1)
      · exact hc
      · exact hc.symm
      · exact False.elim (clash.2.2.2.1 clash.2.2.1)
    rcases g_or_h with rfl | rfl
    · exact .inr clash.2.1
    · exact .inl clash.2.2.1
  obtain ⟨bit,used⟩ := (correct a).mp model
  have rows := ((panel_eval ..).mp used).2
  cases bit
  · exact clash.2.2.2.1 (rows u hu)
  · exact clash.2.2.2.2 (rows v hv)

theorem outside_two_panels {p : Input} (small : fits p = true) (hit : compatible p = true)
    (outside : CNF Nat) :
    (∃ a, outside.eval a = true ∧ Independent p a) ↔
      (outside ++ panel p false).Satisfiable ∨ (outside ++ panel p true).Satisfiable := by
  simp only [shared_exact small hit,Shared,CNF.Satisfiable,CNF.eval_append,Bool.and_eq_true]
  constructor
  · rintro ⟨a,out,(_ | _),model⟩
    · exact .inl ⟨a,out,model⟩
    · exact .inr ⟨a,out,model⟩
  · rintro (⟨a,out,model⟩ | ⟨a,out,model⟩)
    · exact ⟨a,out,false,model⟩
    · exact ⟨a,out,true,model⟩

theorem panelSat_iff {p : Input} (small : fits p = true) :
    panelSat p = true ↔ ∃ a, Shared p a := by
  simp only [panelSat,Bool.or_eq_true,TwoSAT.solve_eq_true_iff]
  constructor
  · rintro (⟨_,a,model⟩ | ⟨_,a,model⟩)
    · exact ⟨a,false,model⟩
    · exact ⟨a,true,model⟩
  · rintro ⟨a,(_ | _),model⟩
    · exact .inl ⟨panel_binary small false,a,model⟩
    · exact .inr ⟨panel_binary small true,a,model⟩

theorem run_correct {p : Input} {result : Bool} (out : run p = some result) :
    (result = true ↔ ∃ a, Independent p a) := by
  unfold run at out
  split at out
  · rename_i small
    dsimp only at out
    split at out
    · rename_i hit
      have resultEq := Option.some.inj out
      subst result
      refine ⟨fun yes => ?_,fun ⟨a,model⟩ => ?_⟩
      · obtain ⟨a,shared⟩ := (panelSat_iff small).mp yes
        exact ⟨a,shared_sound shared⟩
      · rw [Bool.or_eq_true] at hit
        rcases hit with ok | yes
        · exact (panelSat_iff small).mpr ⟨a,(shared_exact small ok a).mp model⟩
        · exact yes
    · contradiction
  · contradiction

private abbrev N := encNat
private abbrev B := encBool
private abbrev C := encCNF
private abbrev L := encPair N B
private abbrev R := encList L
private abbrev G := encPair C C
private abbrev GS := encList G
abbrev encInput := encPair C GS
private abbrev P := encPair C (encPair G G)
private abbrev Pl := encPair P R
private abbrev Plr := encPair Pl R

attribute [local irreducible] ComputableInPolyTime

private theorem thin_poly : ComputableInPolyTime thin C B :=
  allWithInput id' ((unary_le' (length_list L) (const 2)).comp (snd C R))

private theorem fits_poly : ComputableInPolyTime fits encInput B := by
  let ok := bool_and' (thin_poly.comp (fst C C)) (thin_poly.comp (snd C C))
  exact bool_and' (thin_poly.comp (fst C GS)) (allWithInput (snd C GS) (ok.comp (snd encInput G)))

private theorem deny_poly : ComputableInPolyTime deny R C :=
  map (cons' ((fst N B).prod (bool_not.comp (snd N B))) (const []))

private theorem query_poly : ComputableInPolyTime
    (fun p : ((CNF Nat × (Packet × Packet)) × Clause Nat) × Clause Nat =>
      query p.1.1.1 p.1.1.2.1 p.1.1.2.2 p.1.2 p.2) Plr C := by
  let ctx := fst Pl R
  let data := ctx.fst'
  let base := listAppend' (listAppend' data.fst' data.snd'.fst'.snd') data.snd'.snd'.fst'
  exact listAppend' (listAppend' base (deny_poly.comp ctx.snd'))
    (deny_poly.comp (snd Pl R))

theorem bad_poly : ComputableInPolyTime
    (fun p : CNF Nat × (Packet × Packet) => bad p.1 p.2.1 p.2.2) P B := by
  let data := fst P R
  have sat := TwoSAT.computableInPolyTime_solve.comp query_poly
  have right := anyWithInput (test := fun (p : (CNF Nat × (Packet × Packet)) × Clause Nat) r =>
    TwoSAT.solve (query p.1.1 p.1.2.1 p.1.2.2 p.2 r)) data.snd'.snd'.snd' sat
  exact anyWithInput ((snd C (encPair G G)).fst'.fst') right

theorem compatible_poly : ComputableInPolyTime compatible encInput B := by
  let ctx := fst encInput G
  let q := fst (encPair encInput G) G
  have step := bool_not.comp (bad_poly.comp (q.fst'.fst'.prod (q.snd'.prod (snd (encPair encInput G) G))))
  have right := allWithInput
    (test := fun (p : Input × Packet) h => !bad p.1.1 p.2 h) ctx.snd' step
  exact allWithInput (snd C GS) right

private theorem panel_poly (bit : Bool) :
    ComputableInPolyTime (fun p => panel p bit) encInput C := by
  cases bit
  · exact listAppend' (fst C GS) (((flatten R).comp (map (fst C C))).comp (snd C GS))
  · exact listAppend' (fst C GS) (((flatten R).comp (map (snd C C))).comp (snd C GS))

theorem run_poly : ComputableInPolyTime run encInput (encOption B) := by
  have search : ComputableInPolyTime panelSat encInput B :=
    bool_or' (TwoSAT.computableInPolyTime_solve.comp (panel_poly false))
      (TwoSAT.computableInPolyTime_solve.comp (panel_poly true))
  exact fits_poly.ite ((bool_or' compatible_poly search).ite ((optionSome B).comp search)
    (const none)) (const none)

private def left : Packet := ([[(0,true)]],[[(1,true)]])
private def right : Packet := ([[(2,true)]],[[(3,true)]])
private def agrees : CNF Nat :=
  [[(0,false),(2,true)],[(0,true),(2,false)],[(1,false),(3,true)],[(1,true),(3,false)]]
private def forcesOpposite : CNF Nat := [[(0,false)],[(1,true)],[(2,true)],[(3,false)]]

theorem context_controls :
    compatible (agrees,[left,right]) = true ∧
    run (agrees,[left,right]) = some true ∧
    compatible ([],[left,right]) = false ∧
    run (forcesOpposite,[left,right]) = none ∧
    run ([[(0,false)],[(1,false)]],[left]) = some false := by
  decide

private def xOn : CNF Nat := [[(0,true)]]
private def three : Input := ([],[(xOn,[]),([],xOn),(xOn,xOn)])

theorem pair_test_can_decline_safe_batch :
    compatible three = false ∧ ∀ a, Independent three a ↔ Shared three a := by
  refine ⟨by decide,fun a => ⟨?_,shared_sound⟩⟩
  intro hyp
  have on : xOn.eval a = true := (hyp.2 (xOn,xOn) (by simp [three])).elim id id
  exact ⟨false,by simpa [three,panel] using on⟩

#print axioms bad_iff
#print axioms compatible_iff
#print axioms shared_exact
#print axioms two_packets_exact
#print axioms outside_two_panels
#print axioms run_correct
#print axioms bad_poly
#print axioms compatible_poly
#print axioms run_poly
#print axioms context_controls
#print axioms pair_test_can_decline_safe_batch

end CanonicalResidual.PrivateLinkComponents.Projection.CommonBoundary.PacketSharing
