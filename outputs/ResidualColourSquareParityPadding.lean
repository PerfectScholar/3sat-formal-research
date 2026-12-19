import ResidualColourSquareParityNative

/-! Separate every edge into a private piece without changing three-colourability. -/
namespace CanonicalResidual.ColourApexFold.SquareParityPadding

open Cslib.Logic.PL Cslib.Complexity

set_option maxHeartbeats 1800000

def original (g : Graph) (i : Nat) : Edge := g.2.getD i (0,0)

def corner (g : Graph) (i : Nat) : Nat := ApexLift.bound g + 3*i

def piece (g : Graph) (i : Nat) : List Edge :=
  let e := original g i
  let z := corner g i
  [(e.1,z+1),(e.1,z+2),(e.2,z),(z,z+1),(z,z+2),(z+1,z+2)]

def fresh (g : Graph) (i : Nat) : List Nat :=
  let z := corner g i
  [z,z+1,z+2]

def pad (g : Graph) : Graph :=
  (g.1 ++ (List.range g.2.length).flatMap (fresh g),(List.range g.2.length).flatMap (piece g))

def Loopless (g : Graph) : Prop := ∀ e ∈ g.2,e.1 ≠ e.2

abbrev Scoped := PairQuotient.ScopedEdges

private theorem original_mem {g : Graph} {i : Nat} (hi : i < g.2.length) : original g i ∈ g.2 := by
  rw [original,List.getD_eq_getElem _ _ hi]
  exact List.getElem_mem _

private theorem original_index {g : Graph} {e : Edge} (used : e ∈ g.2) :
    ∃ i < g.2.length, original g i = e := by
  obtain ⟨i,valid,equal⟩ := List.mem_iff_getElem.mp used
  exact ⟨i,valid,by rw [original,List.getD_eq_getElem _ _ valid,equal]⟩

private theorem old_mem {g : Graph} {v : Nat} (used : v ∈ g.1) : v ∈ (pad g).1 :=
  List.mem_append_left _ used

private theorem fresh_mem {g : Graph} {i : Nat} (hi : i < g.2.length) {x : Nat} (used : x ∈ fresh g i) :
    x ∈ (pad g).1 :=
  List.mem_append_right _ (List.mem_flatMap.mpr ⟨i,List.mem_range.mpr hi,used⟩)

private theorem piece_edge {g : Graph} {i : Nat} (hi : i < g.2.length) {e : Edge} (used : e ∈ piece g i) :
    e ∈ (pad g).2 := List.mem_flatMap.mpr ⟨i,List.mem_range.mpr hi,used⟩

private theorem edge_piece {g : Graph} {e : Edge} (used : e ∈ (pad g).2) :
    ∃ i < g.2.length,e ∈ piece g i := by
  obtain ⟨i,hi,edge⟩ := List.mem_flatMap.mp used
  exact ⟨i,List.mem_range.mp hi,edge⟩

theorem pad_dimensions (g : Graph) :
    (pad g).1.length = g.1.length+3*g.2.length ∧ (pad g).2.length = 6*g.2.length := by
  have card (xs : List Nat) {α : Type} (f : Nat → List α) (k : Nat)
      (lengths : ∀ i,(f i).length = k) : (xs.flatMap f).length = k*xs.length := by
    induction xs with
    | nil => simp
    | cons x xs ih => simp [ih,lengths,Nat.mul_succ,Nat.add_comm]
  have names := card (List.range g.2.length) (fresh g) 3 (fun _ => rfl)
  have edges := card (List.range g.2.length) (piece g) 6 (fun _ => rfl)
  simp only [pad,List.length_append,names,edges,List.length_range,and_self]

private theorem scoped_piece {g : Graph} (scope : Scoped g) {i : Nat} (hi : i < g.2.length)
    {e : Edge} (used : e ∈ piece g i) : e.1 ∈ (pad g).1 ∧ e.2 ∈ (pad g).1 := by
  let x := original g i
  let z := corner g i
  have hu := old_mem (scope _ (original_mem hi)).1
  have hv := old_mem (scope _ (original_mem hi)).2
  have h0 : z ∈ (pad g).1 := fresh_mem hi (by simp [fresh,z])
  have h1 : z+1 ∈ (pad g).1 := fresh_mem hi (by simp [fresh,z])
  have h2 : z+2 ∈ (pad g).1 := fresh_mem hi (by simp [fresh,z])
  change e ∈ [(x.1,z+1),(x.1,z+2),(x.2,z),(z,z+1),(z,z+2),(z+1,z+2)] at used
  simp only [List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨hu,h1⟩
  · exact ⟨hu,h2⟩
  · exact ⟨hv,h0⟩
  · exact ⟨h0,h1⟩
  · exact ⟨h0,h2⟩
  · exact ⟨h1,h2⟩

theorem pad_scoped {g : Graph} (scope : Scoped g) : Scoped (pad g) := by
  intro e used
  obtain ⟨i,hi,inside⟩ := edge_piece used
  exact scoped_piece scope hi inside

private theorem same_colour {a b c d : Fin 3}
    (ac : a ≠ c) (bc : b ≠ c) (ad : a ≠ d) (bd : b ≠ d) (cd : c ≠ d) : a = b := by
  revert ac bc ad bd cd
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> decide

private def colourOfTag (root : Fin 3) (tag : Nat) : Fin 3 :=
  if tag = 0 then root else if tag = 1 then root+1 else root+2

private theorem cycling_colours (a : Fin 3) :
    a ≠ colourOfTag a 1 ∧ a ≠ colourOfTag a 2 ∧ colourOfTag a 1 ≠ colourOfTag a 2 := by
  fin_cases a <;> decide

private def extend (g : Graph) (paint : Nat → Fin 3) (x : Nat) : Fin 3 :=
  if x < ApexLift.bound g then paint x
  else
    let z := x-ApexLift.bound g
    colourOfTag (paint (original g (z/3)).1) (z%3)

private theorem extend_old {g : Graph} (paint : Nat → Fin 3) {v : Nat} (used : v ∈ g.1) :
    extend g paint v = paint v := by
  simp only [extend,ite_eq_left (ApexLift.below_bound used)]

private theorem extend_tag (g : Graph) (paint : Nat → Fin 3) (i : Nat) {tag : Nat} (small : tag < 3) :
    extend g paint (corner g i + tag) = colourOfTag (paint (original g i).1) tag := by
  have no : ¬ corner g i + tag < ApexLift.bound g := by unfold corner; omega
  have index : (corner g i + tag - ApexLift.bound g)/3 = i := by unfold corner; omega
  have pos : (corner g i + tag - ApexLift.bound g)%3 = tag := by unfold corner; omega
  simp only [extend,ite_eq_right no,index,pos]

theorem pad_restrict {g : Graph} (scope : Scoped g) {paint : Nat → Fin 3}
    (fit : Proper (pad g) paint) : Proper g paint := by
    have ordered {u v : Nat} (e : (u,v) ∈ g.2) : paint u ≠ paint v := by
      obtain ⟨i,hi,origin⟩ := original_index e
      let x := original g i
      let z := corner g i
      have differs (l : Edge) (used : l ∈ piece g i) : paint l.1 ≠ paint l.2 := by
        have members := scoped_piece scope hi used
        exact fit _ members.1 _ members.2 (adjacent_iff.mpr (.inl (piece_edge hi used)))
      have same : paint x.1 = paint z := same_colour
        (differs (x.1,z+1) (by simp [piece,x,z])) (differs (z,z+1) (by simp [piece,z]))
        (differs (x.1,z+2) (by simp [piece,x,z])) (differs (z,z+2) (by simp [piece,z]))
        (differs (z+1,z+2) (by simp [piece,z]))
      have neg : paint x.1 ≠ paint x.2 := fun eq =>
        differs (x.2,z) (by simp [piece,x,z]) (eq.symm.trans same)
      simpa only [x,origin] using neg
    intro u _ v _ linked
    rcases adjacent_iff.mp linked with e | e
    · exact ordered e
    · exact (ordered e).symm

private theorem extend_proper {g : Graph} (scope : Scoped g) {paint : Nat → Fin 3}
    (fit : Proper g paint) : Proper (pad g) (extend g paint) := by
    have ordered {u v : Nat} (e : (u,v) ∈ (pad g).2) : extend g paint u ≠ extend g paint v := by
      obtain ⟨i,hi,used⟩ := edge_piece e
      let x := original g i
      let z := corner g i
      have source := original_mem hi
      have ⟨hu,hv⟩ := scope _ source
      have uv := fit _ hu _ hv (adjacent_iff.mpr (.inl source))
      have t0 : extend g paint z = paint x.1 := by
        simpa [z,x,colourOfTag] using (extend_tag g paint i (tag := 0) (by decide))
      have t1 : extend g paint (z+1) = colourOfTag (paint x.1) 1 := extend_tag g paint i (by decide)
      have t2 : extend g paint (z+2) = colourOfTag (paint x.1) 2 := extend_tag g paint i (by decide)
      have fresh := cycling_colours (paint x.1)
      change (u,v) ∈ [(x.1,z+1),(x.1,z+2),(x.2,z),(z,z+1),(z,z+2),(z+1,z+2)] at used
      simp only [List.mem_cons,List.not_mem_nil,or_false] at used
      rcases used with e1 | e2 | e3 | e4 | e5 | e6
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj e1
        rw [extend_old paint hu,t1]
        exact fresh.1
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj e2
        rw [extend_old paint hu,t2]
        exact fresh.2.1
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj e3
        rw [extend_old paint hv,t0]
        exact uv.symm
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj e4
        rw [t0,t1]
        exact fresh.1
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj e5
        rw [t0,t2]
        exact fresh.2.1
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj e6
        rw [t1,t2]
        exact fresh.2.2
    intro u _ v _ edge
    rcases adjacent_iff.mp edge with e | e
    · exact ordered e
    · exact (ordered e).symm

theorem pad_models_exact {g : Graph} (scope : Scoped g) (paint : Nat → Fin 3) :
    Proper g paint ↔ ∃ coloured : Nat → Fin 3,
      Proper (pad g) coloured ∧ ∀ v ∈ g.1,coloured v = paint v := by
  constructor
  · intro fit
    exact ⟨extend g paint,extend_proper scope fit,fun _ used => extend_old paint used⟩
  · rintro ⟨coloured,fit,unchanged⟩ u hu v hv edge
    rw [← unchanged u hu,← unchanged v hv]
    exact pad_restrict scope fit u hu v hv edge

theorem pad_exact {g : Graph} (scope : Scoped g) : Colourable (pad g) 3 ↔ Colourable g 3 := by
  constructor
  · rintro ⟨paint,fit⟩
    exact ⟨paint,pad_restrict scope fit⟩
  · rintro ⟨paint,fit⟩
    obtain ⟨coloured,good,_⟩ := (pad_models_exact scope paint).mp fit
    exact ⟨coloured,good⟩

def Tile (g : Graph) (i x : Nat) : Prop := corner g i ≤ x ∧ x < corner g i+3

def Port (g : Graph) (i x y : Nat) : Prop :=
  (x = (original g i).2 ∧ y = corner g i) ∨
    (x = (original g i).1 ∧ (y = corner g i+1 ∨ y = corner g i+2))

private theorem tile_high {g : Graph} {i x : Nat} (h : Tile g i x) : ApexLift.bound g ≤ x := by
  unfold Tile corner at h
  omega

private theorem tile_unique {g : Graph} {i j x : Nat} (first : Tile g i x) (other : Tile g j x) : i = j := by
  unfold Tile corner at first other
  omega

private theorem port_tile {g : Graph} {i x y : Nat} (port : Port g i x y) : Tile g i y := by
  rcases port with ⟨_,eq⟩ | ⟨_,eq | eq⟩ <;> unfold Tile <;> omega

private theorem port_root {g : Graph} (scope : Scoped g) {i x y : Nat} (hi : i < g.2.length)
    (port : Port g i x y) : x < ApexLift.bound g := by
  rcases port with ⟨rfl,_⟩ | ⟨rfl,_⟩
  · exact ApexLift.below_bound (scope _ (original_mem hi)).2
  · exact ApexLift.below_bound (scope _ (original_mem hi)).1

private theorem port_unique {g : Graph} {i a b x : Nat}
    (first : Port g i a x) (second : Port g i b x) : a = b := by
  rcases first with ⟨rm,kind⟩ | ⟨rm,kind | kind⟩ <;>
    rcases second with ⟨rn,side⟩ | ⟨rn,side | side⟩ <;> (first | exact rm.trans rn.symm | omega)

private theorem piece_cases {g : Graph} {i u v : Nat} (edge : (u,v) ∈ piece g i) :
    Port g i u v ∨ (Tile g i u ∧ Tile g i v) := by
  simp only [piece,List.mem_cons,List.not_mem_nil,or_false] at edge
  rcases edge with e | e | e | e | e | e <;> obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
  · exact Or.inl (Or.inr ⟨rfl,Or.inl rfl⟩)
  · exact Or.inl (Or.inr ⟨rfl,Or.inr rfl⟩)
  · exact Or.inl (Or.inl ⟨rfl,rfl⟩)
  all_goals exact Or.inr (by unfold Tile; omega)

private theorem links {g : Graph} {x y : Nat} (adj : adjacent (pad g) x y = true) :
    ∃ i < g.2.length,Port g i x y ∨ Port g i y x ∨ (Tile g i x ∧ Tile g i y) := by
  rcases adjacent_iff.mp adj with e | e
  · obtain ⟨i,hi,used⟩ := edge_piece e
    exact ⟨i,hi,(piece_cases used).imp id Or.inr⟩
  · obtain ⟨i,hi,used⟩ := edge_piece e
    exact ⟨i,hi,Or.inr ((piece_cases used).imp id And.symm)⟩

private theorem root_link {g : Graph} {a b : Nat} (low : a < ApexLift.bound g)
    (edge : adjacent (pad g) a b = true) : ∃ i < g.2.length,Port g i a b := by
  obtain ⟨i,hi,p | p | ⟨first,_⟩⟩ := links edge
  · exact ⟨i,hi,p⟩
  · exact (Nat.not_lt_of_ge (tile_high (port_tile p)) low).elim
  · exact (Nat.not_lt_of_ge (tile_high first) low).elim

private theorem internal_link {g : Graph} (scope : Scoped g) {a b : Nat}
    (ha : ApexLift.bound g ≤ a) (hb : ApexLift.bound g ≤ b)
    (edge : adjacent (pad g) a b = true) : ∃ i < g.2.length,Tile g i a ∧ Tile g i b := by
  obtain ⟨i,hi,p | p | p⟩ := links edge
  · exact (Nat.not_lt_of_ge ha (port_root scope hi p)).elim
  · exact (Nat.not_lt_of_ge hb (port_root scope hi p)).elim
  · exact ⟨i,hi,p⟩

private theorem square_order {g : Graph} {a b c d : Nat} (inList : (a,b,c,d) ∈ SquareParity.squares g) :
    a < b ∧ a < c ∧ a < d ∧ b < d ∧ b ≠ c ∧ c ≠ d := by
  obtain ⟨u,_,rest⟩ := List.mem_flatMap.mp inList
  obtain ⟨v,hv,rest⟩ := List.mem_flatMap.mp rest
  obtain ⟨w,hw,rest⟩ := List.mem_flatMap.mp rest
  obtain ⟨x,hx,eq⟩ := List.mem_map.mp rest
  simp only [Prod.mk.injEq] at eq
  obtain ⟨rfl,rfl,rfl,rfl⟩ := eq
  have ⟨dx,last⟩ := List.mem_filter.mp hx
  have ub := (List.mem_filter.mp hv).2
  have uc := (List.mem_filter.mp hw).2
  have ud := (List.mem_filter.mp dx).2
  simp only [SquareParity.closes,Bool.and_eq_true_iff,bne_iff_ne,decide_eq_true_eq] at last
  exact ⟨of_decide_eq_true ub,of_decide_eq_true uc,of_decide_eq_true ud,last.1.1.1,last.1.1.2,last.1.2⟩

theorem square_inside_piece {g : Graph} (scope : Scoped g) (loopless : Loopless g)
    {a b c d : Nat} (inList : (a,b,c,d) ∈ SquareParity.squares (pad g)) :
    ∃ i < g.2.length,
      a = (original g i).1 ∧ b = corner g i+1 ∧ c = corner g i ∧ d = corner g i+2 := by
  obtain ⟨ab,ac,ad,bd,bc,cd⟩ := square_order inList
  obtain ⟨_,_,_,_,eab,ebc,ecd,eda⟩ := SquareParity.square_facts inList
  have alow : a < ApexLift.bound g := by
    by_contra no
    have ahigh : ApexLift.bound g ≤ a := Nat.le_of_not_gt no
    obtain ⟨i,_,ta,tb⟩ := internal_link scope ahigh (by omega) eab
    obtain ⟨j,_,tb',tc⟩ := internal_link scope (by omega) (by omega) ebc
    obtain ⟨k,_,tc',td⟩ := internal_link scope (by omega) (by omega) ecd
    obtain rfl := tile_unique tb tb'
    obtain rfl := tile_unique tc tc'
    unfold Tile at ta tb tc td
    omega
  obtain ⟨i,hi,pb⟩ := root_link alow eab
  obtain ⟨j,hj,pd⟩ := root_link alow ((adjacent_symm (pad g) a d).trans eda)
  have hb := tile_high (port_tile pb)
  have hd := tile_high (port_tile pd)
  have hc : ApexLift.bound g ≤ c := by
    by_contra no
    obtain ⟨k,_,pc⟩ := root_link (Nat.lt_of_not_ge no) ((adjacent_symm (pad g) c b).trans ebc)
    obtain rfl := tile_unique (port_tile pb) (port_tile pc)
    exact (Nat.ne_of_lt ac) (port_unique pb pc)
  obtain ⟨k,_,tb,tc⟩ := internal_link scope hb hc ebc
  obtain rfl := tile_unique (port_tile pb) tb
  obtain ⟨l,_,tc',td⟩ := internal_link scope hc hd ecd
  obtain rfl := tile_unique tc tc'
  obtain rfl := tile_unique td (port_tile pd)
  have different := loopless _ (original_mem hi)
  unfold Tile at tc
  refine ⟨i,hi,?_⟩
  rcases pb with ⟨root,bPos⟩ | ⟨root,bPos | bPos⟩ <;>
    rcases pd with ⟨root',dPos⟩ | ⟨root',dPos | dPos⟩
  all_goals try exact (different (root'.symm.trans root)).elim
  all_goals try exact (different (root.symm.trans root')).elim
  all_goals first | exact ⟨root,bPos,by omega,dPos⟩ | omega

theorem padded_row_false {g : Graph} (scope : Scoped g) (loopless : Loopless g)
    {r : AffineEquation Nat} (used : r ∈ SquareParity.system (pad g)) : r.rhs = false := by
  obtain ⟨⟨a,b,c,d⟩,listed,rfl⟩ := List.mem_map.mp used
  obtain ⟨i,hi,rfl,rfl,rfl,rfl⟩ := square_inside_piece scope loopless listed
  have low := ApexLift.below_bound (scope _ (original_mem hi)).1
  have ab : ¬ corner g i+1 < (original g i).1 := by unfold corner; omega
  have bc : corner g i < corner g i+1 := by omega
  have cd : ¬ corner g i+2 < corner g i := by omega
  have da : (original g i).1 < corner g i+2 := by unfold corner; omega
  simp only [SquareParity.row,decide_eq_false_iff_not.mpr ab,decide_eq_true_eq.mpr bc,
    decide_eq_false_iff_not.mpr cd,decide_eq_true_eq.mpr da]
  rfl

theorem padded_parity_passes {g : Graph} (scope : Scoped g) (loopless : Loopless g) :
    SquareParity.rejects (pad g) = false := by
  have feasible : XORSAT.Satisfiable (SquareParity.system (pad g)) := by
    refine ⟨fun _ => false,fun e used => ?_⟩
    have rhs := padded_row_false scope loopless used
    change (e.vars.map (fun _ => false)).sum = e.rhs
    rw [rhs]
    generalize e.vars = names
    induction names with
    | nil => rfl
    | cons x xs ih => simp only [List.map_cons,List.sum_cons,ih]; rfl
  simp only [SquareParity.rejects,(XORSAT.solve_eq_true_iff _).mpr feasible,Bool.not_true]

end CanonicalResidual.ColourApexFold.SquareParityPadding
