import ResidualColourDomainPairs

/-! Full colour freedom can survive both forced propagation and all binary probes. -/
namespace CanonicalResidual.ColourApexFold.ColourDomain

private theorem all_three {q : State} {v : Nat}
    (kept : ∀ c : Fin 3,(v,c.val) ∈ q.2) : colours q.2 v = palette := by
  apply List.filter_eq_self.mpr
  intro n listed
  have below : n < 3 := by
    simp only [palette,List.mem_cons,List.not_mem_nil,or_false] at listed
    rcases listed with rfl | rfl | rfl <;> decide
  exact List.contains_iff_mem.mpr (kept ⟨n,below⟩)

private theorem inspect_full_domain {q : State} {v : Nat} (live : v ∈ q.1.1)
    (kept : ∀ c : Fin 3,(v,c.val) ∈ q.2) : inspect q ≠ some true := by
  have wide : (colours q.2 v).length = 3 := by rw [all_three kept]; rfl
  have shorter : (narrow q).length < q.1.1.length := by
    apply List.length_filter_lt_length_iff_exists.mpr
    exact ⟨v,live,by simp [wide]⟩
  have notAll : ((narrow q).length == q.1.1.length) = false :=
    Bool.eq_false_iff.mpr (fun eq => shorter.ne (beq_iff_eq.mp eq))
  change (if emptyDomain q then some false else if BinaryMenus.solve (binary q)
    then if (narrow q).length == q.1.1.length then some true else none else some false) ≠ some true
  cases emptyDomain q <;> cases BinaryMenus.solve (binary q) <;> simp [notAll]

theorem full_domain_remains_undecided {q : State} {v : Nat} (live : v ∈ q.1.1)
    (flexible : ∀ c : Fin 3,∃ f,Fits q f ∧ f v = c) : decideState q = none := by
  have kept (c : Fin 3) : (v,c.val) ∈ closeProbes q := by
    obtain ⟨f,fit,colour⟩ := flexible c
    have holds := ((close_probes_exact q f).mpr fit).2 v live
    simpa only [colour] using holds
  have notTrue : decideState q ≠ some true := inspect_full_domain live kept
  have notFalse : decideState q ≠ some false := by
    obtain ⟨f,fit,_⟩ := flexible 0
    exact fun h => decide_state_rejects h ⟨f,fit⟩
  cases answer : decideState q with
  | none => rfl
  | some b => cases b
              · exact (notFalse answer).elim
              · exact (notTrue answer).elim

theorem unseeded_colourable_undecided {g : Graph} (nonempty : g.1 ≠ []) (feasible : Colourable g 3) :
    decideState (g,initialise g) = none := by
  obtain ⟨v,live⟩ := List.exists_mem_of_ne_nil _ nonempty
  obtain ⟨before,proper⟩ := feasible
  apply full_domain_remains_undecided live
  intro c
  let paint (x : Nat) : Fin 3 := (before x - before v) + c
  have stays : Proper g paint := by
    intro x hx y hy adjacent eq
    exact proper x hx y hy adjacent (sub_left_inj.mp (add_right_cancel eq))
  exact ⟨paint,(initialise_exact g paint).mpr stays,by simp [paint]⟩

theorem initially_three_per_vertex (g : Graph) : (initialise g).length = 3*g.1.length := by
  rcases g with ⟨vs,es⟩
  change (vs.flatMap (fun v => palette.map (v,·))).length = 3*vs.length
  induction vs with
  | nil => rfl
  | cons v rest ih => simp [palette,Nat.mul_succ]; omega

theorem undecided_probes_exhausted {q : State} (undecided : decideState q = none) :
    let t := closeProbes q
    force (q.1,t) = t ∧ ∀ r ∈ t,probe (q.1,t) r = true := by
  dsimp only
  let t := closeProbes q
  let last : State := (q.1,t)
  have equal : tighten last = t := close_probes_fixed q
  have noAnswer : inspect last = none := undecided
  have keeps : (tighten last).Sublist (forced last) := by
    dsimp only [tighten,tightenWith]
    split
    · exact List.Sublist.refl _
    · exact List.filter_sublist
  rw [equal] at keeps
  have backwards := forced_sublist last
  have forcesSame : forced last = t :=
    backwards.eq_of_length (Nat.le_antisymm backwards.length_le keeps.length_le)
  have forceFixed : force (q.1,forced last) = forced last :=
    close_fixed (fun u => force_sublist (q.1,u)) t
  rw [forcesSame] at forceFixed
  have filterSame : t.filter (probe last) = t := by
    change (if (inspect (q.1,forced last)).isSome then forced last
      else (forced last).filter (probe (q.1,forced last))) = t at equal
    rw [forcesSame] at equal
    change inspect (q.1,t) = none at noAnswer
    simpa only [noAnswer,Option.isSome_none,Bool.false_eq_true,ite_false] using equal
  exact ⟨forceFixed,List.filter_eq_self.mp filterSame⟩

structure Arm (g : Graph) (root hub tip : Nat) : Prop where
  hubLive : hub ∈ g.1
  tipLive : tip ∈ g.1
  hubOffTip : hub ≠ tip
  rootOffHub : root ≠ hub
  rootOffTip : root ≠ tip
  hubLinks : ∀ v ∈ g.1,adjacent g hub v = true → v = root ∨ v = tip
  tipLinks : ∀ v ∈ g.1,adjacent g tip v = true → v = hub

theorem arm_flexible {g : Graph} {root hub tip : Nat} (arm : Arm g root hub tip)
    {before : Nat → Fin 3} (proper : Proper g before) (colour : Fin 3) :
    ∃ f,Proper g f ∧ f tip = colour ∧ ∀ x,x ≠ hub → x ≠ tip → f x = before x := by
  have third (a b : Fin 3) : ∃ c : Fin 3,c ≠ a ∧ c ≠ b := by revert a b; decide +kernel
  obtain ⟨middle,offRoot,offTip⟩ := third (before root) colour
  let paint (v : Nat) := if v = tip then colour else if v = hub then middle else before v
  have agrees (v : Nat) (a : v ≠ hub) (b : v ≠ tip) : paint v = before v := by simp [paint,a,b]
  have tipPaint : paint tip = colour := by simp [paint]
  have hubPaint : paint hub = middle := by simp [paint,arm.hubOffTip]
  have rootPaint := agrees root arm.rootOffHub arm.rootOffTip
  have tipEdge (y : Nat) (used : y ∈ g.1) (edge : adjacent g tip y = true) : paint tip ≠ paint y := by
    rw [arm.tipLinks y used edge,tipPaint,hubPaint]
    exact offTip.symm
  have hubEdge (y : Nat) (used : y ∈ g.1) (edge : adjacent g hub y = true) : paint hub ≠ paint y := by
    rcases arm.hubLinks y used edge with rfl | rfl
    · simpa only [hubPaint,rootPaint] using offRoot
    · simpa only [hubPaint,tipPaint] using offTip
  refine ⟨paint,fun x hx y hy edge => ?_,tipPaint,agrees⟩
  by_cases xt : x = tip
  · exact xt ▸ tipEdge y hy (xt ▸ edge)
  by_cases xh : x = hub
  · exact xh ▸ hubEdge y hy (xh ▸ edge)
  have back : adjacent g y x = true := (adjacent_symm g x y) ▸ edge
  by_cases yt : y = tip
  · exact yt ▸ (tipEdge x hx (yt ▸ back)).symm
  by_cases yh : y = hub
  · exact yh ▸ (hubEdge x hx (yh ▸ back)).symm
  simpa only [agrees x xh xt,agrees y yh yt] using proper x hx y hy edge

theorem untouched_arm_phase {g : Graph} {e : Edge} (x : e.1 ∈ g.1) (y : e.2 ∈ g.1)
    {root hub tip : Nat} (arm : Arm g root hub tip)
    (a : e.1 ≠ hub) (b : e.1 ≠ tip) (c : e.2 ≠ hub) (d : e.2 ≠ tip)
    {same : Bool} (possible : Pinned g e same) :
    atPhase (g,initialise g) e same = none := by
  obtain ⟨before,proper,first,last⟩ := possible
  apply full_domain_remains_undecided arm.tipLive
  intro colour
  obtain ⟨f,fit,tipColour,agrees⟩ := arm_flexible arm proper colour
  have follows : Fits (g,seeded (initialise g) e same) f :=
    (pin_exact (g := g) (p := (e.2,(TwoPortProjection.phaseColour same).val)) y f).mpr
      ⟨(pin_exact (g := g) (p := (e.1,0)) x f).mpr
         ⟨(initialise_exact g f).mpr fit,congrArg Fin.val ((agrees _ a b).trans first)⟩,
       congrArg Fin.val ((agrees _ c d).trans last)⟩
  exact ⟨f,follows,tipColour⟩


namespace Barrier

def tripod : Graph := (List.range 7,[(0,1),(1,2),(0,3),(3,4),(0,5),(5,6)])

private def fork (i : Fin 3) : Edge := (2*i.val+1,2*i.val+2)

private theorem fork_shape (i : Fin 3) : Arm tripod 0 (fork i).1 (fork i).2 := by
  have check : ∀ i : Fin 3,∀ y : Fin 7,
      (adjacent tripod (fork i).1 y.val = true → y.val = 0 ∨ y.val = (fork i).2) ∧
      (adjacent tripod (fork i).2 y.val = true → y.val = (fork i).1) := by decide +kernel
  have basic : ∀ i : Fin 3,(fork i).1 ∈ tripod.1 ∧ (fork i).2 ∈ tripod.1 ∧
      (fork i).1 ≠ (fork i).2 ∧ 0 ≠ (fork i).1 ∧ 0 ≠ (fork i).2 := by decide +kernel
  obtain ⟨a,b,c,d,e⟩ := basic i
  exact ⟨a,b,c,d,e,fun y hy => (check i ⟨y,List.mem_range.mp hy⟩).1,
    fun y hy => (check i ⟨y,List.mem_range.mp hy⟩).2⟩

private def paint (v : Nat) : Fin 3 := if ([1,3,5] : List Nat).contains v then 1 else 0

private theorem painted : Proper tripod paint := by
  have ok : tripod.2.all (fun e => paint e.1 != paint e.2) = true := by decide +kernel
  intro a _ b _ edge
  rcases adjacent_iff.mp edge with ab | ba
  · exact bne_iff_ne.mp (List.all_eq_true.mp ok _ ab)
  · exact (bne_iff_ne.mp (List.all_eq_true.mp ok _ ba)).symm

private theorem missed_arm (e : Edge) (a : e.1 ∈ tripod.1) (b : e.2 ∈ tripod.1) :
    ∃ i : Fin 3,e.1 ≠ (fork i).1 ∧ e.1 ≠ (fork i).2 ∧ e.2 ≠ (fork i).1 ∧ e.2 ≠ (fork i).2 := by
  have existsMissed : ∀ x y : Fin 7,∃ i : Fin 3,
      x.val ≠ (fork i).1 ∧ x.val ≠ (fork i).2 ∧ y.val ≠ (fork i).1 ∧ y.val ≠ (fork i).2 := by decide +kernel
  exact existsMissed ⟨e.1,List.mem_range.mp a⟩ ⟨e.2,List.mem_range.mp b⟩

private theorem phase_cannot_accept {e : Edge} (a : e.1 ∈ tripod.1) (b : e.2 ∈ tripod.1) (same : Bool) :
    atPhase (tripod,initialise tripod) e same ≠ some true := by
  intro hit
  obtain ⟨i,x,y,u,v⟩ := missed_arm e a b
  have fit := (seeded_exact tripod a b same).mp (decide_state_accepts hit)
  have undecided := untouched_arm_phase a b (fork_shape i) x y u v fit
  rw [undecided] at hit
  contradiction

theorem tripod_scan_undecided : scan (tripod,initialise tripod) = none := by
  apply List.findSome?_eq_none_iff.mpr
  intro e listed
  have live : e.1 ∈ tripod.1 ∧ e.2 ∈ tripod.1 := by
    rcases List.mem_append.mp listed with forward | backward
    · have names := TwoPortProjection.Discovery.mem_pairs.mp forward
      exact ⟨names.1,names.2.1⟩
    · obtain ⟨old,inList,rfl⟩ := List.mem_map.mp backward
      have names := TwoPortProjection.Discovery.mem_pairs.mp inList
      exact ⟨names.2.1,names.1⟩
  have notYes (same : Bool) := phase_cannot_accept live.1 live.2 same
  have notNo : atPair (tripod,initialise tripod) e ≠ some false := by
    intro no
    exact Bool.false_ne_true ((at_pair_exact live.1 live.2 no).mpr ⟨paint,painted⟩)
  have noPairYes : atPair (tripod,initialise tripod) e ≠ some true := by
    intro yes
    change combine (atPhase (tripod,initialise tripod) e true) (atPhase (tripod,initialise tripod) e false) = some true at yes
    have enumerated : ∀ a b,combine a b = some true → a = some true ∨ b = some true := by decide +kernel
    exact (enumerated _ _ yes).elim (notYes true) (notYes false)
  cases hit : atPair (tripod,initialise tripod) e with
  | none => rfl
  | some b => cases b
              · exact (notNo hit).elim
              · exact (noPairYes hit).elim

theorem tripod_undecided : solveGraph tripod = none := by
  have base := unseeded_colourable_undecided (g := tripod) (by decide +kernel) ⟨paint,painted⟩
  simp [solveGraph,base,tripod_scan_undecided]

end Barrier

end CanonicalResidual.ColourApexFold.ColourDomain
