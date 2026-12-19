import ResidualCommonBoundaryPacketOrientation

namespace CanonicalResidual.PrivateLinkComponents.Projection.CommonBoundary.RawPacketEntry

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open PacketSharing (Packet Input Independent)

abbrev Parts := CNF Nat × CNF Nat

def short (r : Clause Nat) : Bool := decide (r.length ≤ 2)

def splitRows (f : CNF Nat) : Parts := (f.filter short,f.filter fun r => !short r)

def allowed (b : CNF Nat) (v : Nat) : Bool := !b.vars.contains v

def candidates (b : CNF Nat) (r : Clause Nat) : Clause Nat :=
  r.filter fun l => allowed b l.1

def rowChart : Clause Nat → CNF Nat
  | [l] => [[(l.1,true)]]
  | [l,m] => [[(l.1,true),(m.1,true)],[(l.1,false),(m.1,false)]]
  | _ => [[]]

def chart (p : Parts) : CNF Nat := p.2.flatMap fun r => rowChart (candidates p.1 r)

def chosen (b : CNF Nat) (m : Nat → Bool) (v : Nat) : Bool := allowed b v && m v

def trim (pick : Nat → Bool) (r : Clause Nat) : Clause Nat :=
  r.filter fun l => !pick l.1

def side (w : CNF Nat) (pick : Nat → Bool) (v : Nat) (flag : Bool) : CNF Nat :=
  (w.filter fun r => r.contains (v,flag)).map (trim pick)

def packet (w : CNF Nat) (pick : Nat → Bool) (v : Nat) : Packet :=
  (side w pick v true,side w pick v false)

def organize (p : Parts) (m : Nat → Bool) : Input :=
  let pick := chosen p.1 m
  (p.1,(p.2.distinctVars.filter pick).map (packet p.2 pick))

def extract (p : Parts) (c : CNF Nat) : Input := organize p (TwoSAT.assignment c)

def run (f : CNF Nat) : Option Bool :=
  if f.all (fun r => decide (r.length ≤ 3)) then
    let p := splitRows f
    let c := chart p
    if TwoSAT.solve c then PacketOrientation.run (extract p c) else none
  else none

private theorem chart_clause (r : Clause Nat) (m : Nat → Bool) :
    (rowChart r).eval m = true ↔ r.length ≤ 2 ∧ (r.filter fun l => m l.1).length = 1 := by
  rcases r with _ | ⟨l,_ | ⟨k,_ | ⟨j,rs⟩⟩⟩
  · simp [rowChart]
  · cases hv : m l.1 <;> simp [rowChart,hv,Literal.eval]
  · cases hv : m l.1 <;> cases hw : m k.1 <;>
      simp [rowChart,hv,hw,Literal.eval]
  · simp [rowChart]

theorem chart_exact (p : Parts) (m : Nat → Bool) :
    (chart p).eval m = true ↔ ∀ r ∈ p.2,
      (candidates p.1 r).length ≤ 2 ∧ (r.filter fun l => chosen p.1 m l.1).length = 1 := by
  have all : (chart p).eval m = true ↔
      ∀ r ∈ p.2, (rowChart (candidates p.1 r)).eval m = true := by
    simp only [chart,CNF.eval_eq_true_iff,List.forall_mem_flatMap]
  rw [all]
  simp only [chart_clause,chosen,candidates,List.filter_filter,Bool.and_comm]

theorem chart_binary (p : Parts) : PacketSharing.Binary (chart p) := by
  intro r hr
  obtain ⟨s,_,hit⟩ := List.mem_flatMap.mp hr
  cases eq : candidates p.1 s with
  | nil =>
    simp [eq,rowChart] at hit
    subst r
    decide
  | cons l rest =>
    rcases rest with _ | ⟨k,_ | ⟨j,rs⟩⟩ <;> simp [eq,rowChart] at hit
    · subst r
      simp
    · rcases hit with rfl | rfl <;> simp
    · subst r
      decide

theorem directory_iff (p : Parts) : TwoSAT.solve (chart p) = true ↔
    ∃ m : Nat → Bool, ∀ r ∈ p.2, (candidates p.1 r).length ≤ 2 ∧
      (r.filter fun l => chosen p.1 m l.1).length = 1 := by
  rw [TwoSAT.solve_eq_true_iff]
  exact ⟨fun ⟨_,m,ok⟩ => ⟨m,(chart_exact p m).mp ok⟩,
    fun ⟨m,ok⟩ => ⟨chart_binary p,m,(chart_exact p m).mpr ok⟩⟩

private theorem trim_eq_of_agree {pick : Nat → Bool} {r : Clause Nat} {a b : Nat → Bool}
    (agree : ∀ v, pick v = false → a v = b v) : (trim pick r).eval a = (trim pick r).eval b := by
  apply Clause.eval_congr
  intro l hl
  have out := (List.mem_filter.mp hl).2
  exact agree l.1 (by simpa using out)

private theorem selected_eq {pick : Nat → Bool} {r : Clause Nat}
    (one : (r.filter fun l => pick l.1) = [l]) (inRow : k ∈ r) (sel : pick k.1 = true) : k = l :=
  List.mem_singleton.mp (one ▸ List.mem_filter.mpr ⟨inRow,sel⟩)

private theorem slice_eval {pick : Nat → Bool} {r : Clause Nat} {a : Nat → Bool}
    (one : (r.filter fun l => pick l.1) = [l]) :
    r.eval a = true ↔ l.eval a = true ∨ (trim pick r).eval a = true := by
  constructor
  · intro sat
    obtain ⟨k,hk,yes⟩ := (Clause.eval_eq_true_iff ..).mp sat
    by_cases selected : pick k.1 = true
    · obtain rfl := selected_eq one hk selected
      simpa [Literal.eval] using Or.inl (b := (trim pick r).eval a = true) yes
    · exact .inr ((Clause.eval_eq_true_iff ..).mpr
        ⟨k,List.mem_filter.mpr ⟨hk,by simpa using selected⟩,yes⟩)
  · have hl := List.mem_filter.mp (one.symm ▸ List.mem_singleton_self l)
    rintro (yes | yes)
    · exact (Clause.eval_eq_true_iff ..).mpr ⟨l,hl.1,by simpa [Literal.eval] using yes⟩
    · obtain ⟨k,hk,ok⟩ := (Clause.eval_eq_true_iff ..).mp yes
      exact (Clause.eval_eq_true_iff ..).mpr ⟨k,(List.mem_filter.mp hk).1,ok⟩

private theorem side_eval (w : CNF Nat) (pick : Nat → Bool) (v : Nat) (flag : Bool) (a : Nat → Bool) :
    (side w pick v flag).eval a = true ↔
      ∀ r ∈ w, (v,flag) ∈ r → (trim pick r).eval a = true := by
  simp only [side,CNF.eval_eq_true_iff,List.forall_mem_map,List.mem_filter,
    List.contains_iff_mem,and_imp]

private theorem side_binary {w : CNF Nat} {pick : Nat → Bool} {v : Nat} {flag : Bool}
    (width : ∀ r ∈ w, r.length ≤ 3) (one : ∀ r ∈ w, (r.filter fun l => pick l.1).length = 1) :
    PacketSharing.Binary (side w pick v flag) := by
  intro s hs
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hs
  have inW := (List.mem_filter.mp hr).1
  have bound := width r inW
  have size := List.length_eq_length_filter_add (l := r) (fun l => pick l.1)
  have selected := one r inW
  simp only [trim]
  omega

theorem organize_fits {p : Parts} {m : Nat → Bool} (base : PacketSharing.Binary p.1)
    (width : ∀ r ∈ p.2, r.length ≤ 3) (model : (chart p).eval m = true) :
    PacketSharing.fits (organize p m) = true := by
  refine (PacketSharing.fits_iff ..).mpr ⟨base,?_⟩
  intro g hg
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hg
  have count r hr := ((chart_exact p m).mp model r hr).2
  exact ⟨side_binary width count,side_binary width count⟩

theorem extracted_fits {f : CNF Nat} (width : ∀ r ∈ f, r.length ≤ 3)
    (hit : TwoSAT.solve (chart (splitRows f)) = true) :
    PacketSharing.fits (extract (splitRows f) (chart (splitRows f))) = true := by
  apply organize_fits
  · intro r hr
    exact of_decide_eq_true (List.mem_filter.mp hr).2
  · exact fun r hr => width r (List.mem_filter.mp hr).1
  · exact TwoSAT.eval_assignment_of_mem ((TwoSAT.solve_eq_true_iff_mem ..).mp hit)

theorem organize_sat {p : Parts} {m : Nat → Bool} (model : (chart p).eval m = true) :
    (p.1 ++ p.2).Satisfiable ↔ ∃ a, Independent (organize p m) a := by
  let pick := chosen p.1 m
  have count r hr := ((chart_exact p m).mp model r hr).2
  have noBase (v : Nat) (hv : v ∈ p.1.vars) : pick v = false := by
    simp [pick,chosen,allowed,hv]
  constructor
  · rintro ⟨a,h⟩
    simp only [CNF.eval_append,Bool.and_eq_true] at h
    refine ⟨a,h.1,fun g hg => ?_⟩
    obtain ⟨v,used,rfl⟩ := List.mem_map.mp hg
    have on := (List.mem_filter.mp used).2
    have lower (flag : Bool) (off : a v ≠ flag) :
        (side p.2 pick v flag).eval a = true := by
      apply (side_eval ..).mpr
      intro r hr pivot
      obtain ⟨l,only⟩ := List.length_eq_one_iff.mp (count r hr)
      have eq : (v,flag) = l := selected_eq only pivot on
      have sat := (CNF.eval_eq_true_iff ..).mp h.2 r hr
      exact ((slice_eval only).mp sat).resolve_left (by simpa [← eq,Literal.eval] using off)
    cases hv : a v
    · exact .inl (lower true (by simp [hv]))
    · exact .inr (lower false (by simp [hv]))
  · rintro ⟨a,base,groups⟩
    let b (v : Nat) : Bool :=
      if pick v then !((packet p.2 pick v).1.eval a) else a v
    have agree (v : Nat) (off : pick v = false) : b v = a v := by simp [b,off]
    refine ⟨b,?_⟩
    simp only [CNF.eval_append,Bool.and_eq_true]
    refine ⟨(CNF.eval_congr (fun v hv => agree v (noBase v hv))).trans base,?_⟩
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r hr
    obtain ⟨l,only⟩ := List.length_eq_one_iff.mp (count r hr)
    have hl := List.mem_filter.mp (only.symm ▸ List.mem_singleton_self l)
    have selected : pick l.1 = true := hl.2
    have names : l.1 ∈ p.2.vars := CNF.mem_vars.mpr ⟨r,hr,l.2,by simpa using hl.1⟩
    have packMem : packet p.2 pick l.1 ∈ (organize p m).2 :=
      List.mem_map.mpr ⟨l.1,List.mem_filter.mpr ⟨CNF.mem_distinctVars.mpr names,selected⟩,rfl⟩
    have either := groups _ packMem
    apply (slice_eval only).mpr
    by_cases on : l.eval b = true
    · exact .inl on
    · right
      rw [trim_eq_of_agree agree]
      have off : b l.1 ≠ l.2 := by simpa [Literal.eval] using on
      cases flag : l.2
      · have debt : ¬ (packet p.2 pick l.1).1.eval a = true := by
          intro ok
          exact off (by simp [b,selected,ok,flag])
        have paid := either.resolve_left debt
        exact (side_eval ..).mp paid r hr (by simpa [← flag] using hl.1)
      · have paid : (packet p.2 pick l.1).1.eval a = true := by
          by_contra debt
          exact off (by simp [b,selected,flag,Bool.eq_false_iff.mpr debt])
        exact (side_eval ..).mp paid r hr (by simpa [← flag] using hl.1)

theorem run_correct {f : CNF Nat} {result : Bool} (out : run f = some result) :
    result = true ↔ f.Satisfiable := by
  unfold run at out
  split at out
  · dsimp only at out
    split at out
    · rename_i yes
      have model := TwoSAT.eval_assignment_of_mem ((TwoSAT.solve_eq_true_iff_mem ..).mp yes)
      have equivalent := organize_sat model
      have partition : ((splitRows f).1 ++ (splitRows f).2).Perm f := List.filter_append_perm _ _
      have frame : ((splitRows f).1 ++ (splitRows f).2).Satisfiable ↔ f.Satisfiable := by
        simp only [CNF.Satisfiable,CNF.eval_eq_true_iff,partition.mem_iff]
      exact (PacketOrientation.run_correct out).trans (equivalent.symm.trans frame)
    · contradiction
  · contradiction

private abbrev N := encNat
private abbrev U := encUnary
private abbrev B := encBool
private abbrev L := encPair N B
private abbrev R := encList L
private abbrev C := encCNF
private abbrev P := encPair C C
private abbrev E := encPair P C
private abbrev Ev := encPair E N
private abbrev Evb := encPair Ev B
private abbrev Evbr := encPair Evb R
private abbrev I := PacketSharing.encInput
private abbrev G := encPair C C

attribute [local irreducible] ComputableInPolyTime

private theorem short_poly : ComputableInPolyTime short R B :=
  unary_le' (length_list L) (const 2)

private theorem split_poly : ComputableInPolyTime splitRows C P :=
  (filter short_poly).prod (filter (bool_not.comp short_poly))

private theorem allowed_poly :
    ComputableInPolyTime (fun p : CNF Nat × Nat => allowed p.1 p.2) (encPair C N) B :=
  bool_not.comp (contains (SAT.computableInPolyTime_vars.comp (fst C N)) (snd C N))

private theorem candidates_poly : ComputableInPolyTime
    (fun p : CNF Nat × Clause Nat => candidates p.1 p.2) (encPair C R) R :=
  filterWithInput (snd C R)
    (allowed_poly.comp ((fst (encPair C R) L).fst'.prod (snd (encPair C R) L).fst'))

private theorem rowChart_poly : ComputableInPolyTime rowChart R C := by
  let len := length_list L
  let atName := fun i => ((EUThreeSAT.computableInPolyTime_literalAt i).fst')
  let lit := fun i (b : Bool) => (atName i).prod (const (encOut := B) b)
  let one := cons' (cons' (lit 0 true) (const [])) (const [])
  let pos := cons' (lit 0 true) (cons' (lit 1 true) (const []))
  let neg := cons' (lit 0 false) (cons' (lit 1 false) (const []))
  let two := cons' pos (cons' neg (const []))
  exact ((decide_eq' len (const (encOut := U) 1)).ite one
    ((decide_eq' len (const (encOut := U) 2)).ite two (const [[]]))).of_enc_eq
    (fun r => by rcases r with _ | ⟨_,_ | ⟨_,_ | ⟨_,_⟩⟩⟩ <;> rfl)

theorem chart_poly : ComputableInPolyTime chart P C := by
  let ctx := fst P R
  have step : ComputableInPolyTime (fun p : Parts × Clause Nat =>
      rowChart (candidates p.1.1 p.2)) (encPair P R) C :=
    rowChart_poly.comp (candidates_poly.comp (ctx.fst'.prod (snd P R)))
  exact flatMapWithInput (f := fun p r => rowChart (candidates p.1 r)) (snd C C) step

private theorem chosen_poly : ComputableInPolyTime
    (fun p : ((CNF Nat × CNF Nat) × CNF Nat) × Nat => chosen p.1.1.1 (TwoSAT.assignment p.1.2) p.2)
    Ev B := by
  let ctx := fst E N
  let v := snd E N
  exact bool_and' (allowed_poly.comp (ctx.fst'.fst'.prod v))
    (TwoSAT.computableInPolyTime_assignment.comp (ctx.snd'.prod v))

private theorem trim_poly : ComputableInPolyTime
    (fun p : ((CNF Nat × CNF Nat) × CNF Nat) × Clause Nat =>
      trim (chosen p.1.1.1 (TwoSAT.assignment p.1.2)) p.2) (encPair E R) R := by
  let ctx := fst (encPair E R) L
  let v := (snd (encPair E R) L).fst'
  exact filterWithInput (snd E R) (bool_not.comp (chosen_poly.comp (ctx.fst'.prod v)))

private theorem side_poly : ComputableInPolyTime
    (fun p : (((CNF Nat × CNF Nat) × CNF Nat) × Nat) × Bool =>
      side p.1.1.1.2 (chosen p.1.1.1.1 (TwoSAT.assignment p.1.1.2)) p.1.2 p.2)
    Evb C := by
  let ctx := fst Evb R
  let row := snd Evb R
  let has := contains row (ctx.fst'.snd'.prod ctx.snd')
  let w := (fst Ev B).fst'.fst'.snd'
  let kept := filterWithInput (test := fun (p : ((Parts × CNF Nat) × Nat) × Bool) r =>
    r.contains (p.1.2,p.2)) w has
  let reduce := trim_poly.comp (ctx.fst'.fst'.prod row)
  exact mapWithInput (f := fun (p : ((Parts × CNF Nat) × Nat) × Bool) r =>
    trim (chosen p.1.1.1.1 (TwoSAT.assignment p.1.1.2)) r) kept reduce

theorem extract_poly : ComputableInPolyTime
    (fun p : Parts × CNF Nat => extract p.1 p.2) E I := by
  let names := SAT.computableInPolyTime_distinctVars.comp (fst P C).snd'
  let used := filterWithInput (test := fun (p : Parts × CNF Nat) v =>
    chosen p.1.1 (TwoSAT.assignment p.2) v) names chosen_poly
  have group := (side_poly.comp (id'.prod (const (encOut := B) true))).prod
    (side_poly.comp (id'.prod (const (encOut := B) false)))
  have collect := mapWithInput (f := fun (p : Parts × CNF Nat) v =>
    packet p.1.2 (chosen p.1.1 (TwoSAT.assignment p.2)) v) used group
  exact (fst P C).fst'.prod collect

set_option maxHeartbeats 1200000 in
theorem run_poly : ComputableInPolyTime run C (encOption B) := by
  have finish : ComputableInPolyTime (fun p : Parts × CNF Nat =>
      if TwoSAT.solve p.2 then PacketOrientation.run (extract p.1 p.2) else none) E (encOption B) :=
    (TwoSAT.computableInPolyTime_solve.comp (snd P C)).ite
      (PacketOrientation.run_poly.comp extract_poly) (const none)
  exact (computableInPolyTime_all_length_le 3).ite
    (finish.comp ((id'.prod chart_poly).comp split_poly)) (const none)

private def reversedRaw : CNF Nat :=
  [[(2,false)],[(0,true),(0,false)],
   [(3,true),(0,true),(2,true)],[(3,false),(0,false),(2,true)],
   [(4,true),(0,false),(2,true)],[(4,false),(0,true),(2,true)]]

private def unsatRaw : CNF Nat :=
  [[(0,false)],[(2,false)],[(3,true),(0,true),(2,true)],[(3,false),(0,true),(2,true)]]

private def unfencedRaw : CNF Nat := [[(0,true),(1,true),(2,true)]]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4500000 in
theorem raw_controls :
    TwoSAT.solve (chart (splitRows reversedRaw)) = true ∧
    PacketSharing.run (extract (splitRows reversedRaw) (chart (splitRows reversedRaw))) = none ∧
    run reversedRaw = some true ∧ run unsatRaw = some false ∧ run unfencedRaw = none := by
  exact ⟨by decide,by decide,by decide,by decide,by decide⟩

#print axioms chart_exact
#print axioms chart_binary
#print axioms directory_iff
#print axioms organize_fits
#print axioms extracted_fits
#print axioms organize_sat
#print axioms run_correct
#print axioms chart_poly
#print axioms extract_poly
#print axioms run_poly
#print axioms raw_controls

end CanonicalResidual.PrivateLinkComponents.Projection.CommonBoundary.RawPacketEntry
