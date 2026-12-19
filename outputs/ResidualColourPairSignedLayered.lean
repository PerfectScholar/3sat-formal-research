import ResidualColourPairSignedRealize

/-! A path of two-vertex layers shares exponentially many inconsistent signed paths. -/
namespace CanonicalResidual.ColourApexFold.TerminalPadding.PairBank.Choice.Realize.Layered

open Cslib.Logic.PL
open Erase (erase inspect)

def layer (i : Nat) (b : Bool) : Nat := 2*i + (if b then 3 else 2)

def left : Nat := node 0

def right : Nat := node 1

def point (i : Nat) (b : Bool) : Nat := node (layer i b)

def bits : List Bool := [false,true]

def border (e i : Nat) : List Edge := bits.map fun b => (e,layer i b)

def stepPairs (i : Nat) : List Edge :=
  bits.flatMap fun b => bits.map fun c => (layer i b,layer (i+1) c)

def names (d : Nat) : List Nat := 0 :: 1 :: (List.range (d+1)).flatMap fun i => bits.map (layer i)

def rails (d : Nat) : List Edge := border 0 0 ++ (List.range d).flatMap stepPairs ++ border 1 d

def exterior (d : Nat) : Graph := (names d,[(0,1)])

def source (d : Nat) : Graph := make (exterior d) (rails d)

def pattern (d : Nat) : Erase.Pattern := view (exterior d) (rails d)

theorem point_injective {i j : Nat} {a b : Bool} (eq : point i a = point j b) : i = j ∧ a = b := by
  unfold point at eq
  have same := node_injective eq
  cases a <;> cases b <;> simp [layer] at same ⊢ <;> omega

theorem point_ne_left (i : Nat) (b : Bool) : point i b ≠ left := by
  intro eq
  have now : layer i b = 0 := node_injective eq
  cases b <;> simp [layer] at now

theorem point_ne_right (i : Nat) (b : Bool) : point i b ≠ right := by
  intro eq
  have now : layer i b = 1 := node_injective eq
  cases b <;> simp [layer] at now

theorem left_ne_right : left ≠ right := by decide

theorem rail_cases (d : Nat) (e : Edge) :
    e ∈ rails d ↔
      (∃ b : Bool,e = (0,layer 0 b)) ∨
      (∃ i < d,∃ b c : Bool,e = (layer i b,layer (i+1) c)) ∨
      (∃ b : Bool,e = (1,layer d b)) := by
  simp only [rails,border,stepPairs,List.mem_append,List.mem_flatMap,List.mem_map,List.mem_range]
  have all (b : Bool) : b ∈ bits := by cases b <;> decide
  constructor
  · rintro ((⟨b,_,h⟩ | ⟨i,hi,b,_,c,_,h⟩) | ⟨b,_,h⟩)
    · exact .inl ⟨b,h.symm⟩
    · exact .inr (.inl ⟨i,hi,b,c,h.symm⟩)
    · exact .inr (.inr ⟨b,h.symm⟩)
  · rintro (⟨b,h⟩ | ⟨i,hi,b,c,h⟩ | ⟨b,h⟩)
    · exact .inl (.inl ⟨b,all b,h.symm⟩)
    · exact .inl (.inr ⟨i,hi,b,all b,c,all c,h.symm⟩)
    · exact .inr ⟨b,all b,h.symm⟩

private theorem layer_in_names {i d : Nat} (hi : i ≤ d) (b : Bool) : layer i b ∈ names d := by
  have all : b ∈ bits := by cases b <;> decide
  exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_flatMap.mpr
    ⟨i,List.mem_range.mpr (by omega),List.mem_map_of_mem all⟩))

theorem rails_ordered (d : Nat) : OrderedSupport (exterior d) (rails d) := by
  intro e he
  rcases (rail_cases d e).mp he with ⟨b,rfl⟩ | ⟨i,hi,b,c,rfl⟩ | ⟨b,rfl⟩
  · exact ⟨List.mem_cons_self,layer_in_names (Nat.zero_le d) b,by cases b <;> decide⟩
  · exact ⟨layer_in_names (by omega) b,layer_in_names (by omega) c,by cases b <;> cases c <;> simp [layer]; omega⟩
  · exact ⟨List.mem_cons_of_mem _ List.mem_cons_self,layer_in_names le_rfl b,by cases b <;> simp [layer]⟩

theorem source_has_hub (d : Nat) : 0 ∈ (source d).1 := List.mem_cons_self

theorem source_shape (d : Nat) : shape (inspect (source d,0)) = true := view_shape (rails_ordered d)

private theorem exterior_scoped (d : Nat) : PairQuotient.ScopedEdges (exterior d) := by
  intro e he
  obtain rfl := List.mem_singleton.mp he
  exact ⟨List.mem_cons_self,List.mem_cons_of_mem _ List.mem_cons_self⟩

theorem sole_odd (d : Nat) (e : Edge) : e ∈ (erase (pattern d)).2 ↔ e = (left,right) := by
  rw [pattern,view_edges (exterior_scoped d)]
  exact List.mem_singleton

theorem support_exact (d : Nat) (e : Edge) :
    e ∈ table (pattern d) ↔
      (∃ b : Bool,e = (left,point 0 b)) ∨
      (∃ i < d,∃ b c : Bool,e = (point i b,point (i+1) c)) ∨
      (∃ b : Bool,e = (right,point d b)) := by
  rw [pattern,view_table (rails_ordered d),List.mem_map]
  constructor
  · rintro ⟨x,hx,rfl⟩
    rcases (rail_cases d x).mp hx with ⟨b,rfl⟩ | ⟨i,hi,b,c,rfl⟩ | ⟨b,rfl⟩
    · exact .inl ⟨b,rfl⟩
    · exact .inr (.inl ⟨i,hi,b,c,rfl⟩)
    · exact .inr (.inr ⟨b,rfl⟩)
  · rintro (⟨b,rfl⟩ | ⟨i,hi,b,c,rfl⟩ | ⟨b,rfl⟩)
    · exact ⟨_,(rail_cases ..).mpr (.inl ⟨b,rfl⟩),rfl⟩
    · exact ⟨_,(rail_cases ..).mpr (.inr (.inl ⟨i,hi,b,c,rfl⟩)),rfl⟩
    · exact ⟨_,(rail_cases ..).mpr (.inr (.inr ⟨b,rfl⟩)),rfl⟩

theorem no_active (d : Nat) : active (pattern d) = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro e used
  obtain ⟨supported,adj⟩ := List.mem_filter.mp used
  have apart : e ≠ (left,right) ∧ e ≠ (right,left) := by
    rcases (support_exact d e).mp supported with ⟨b,rfl⟩ | ⟨i,_,b,c,rfl⟩ | ⟨b,rfl⟩
    · exact ⟨fun h => point_ne_right 0 b (Prod.mk.inj h).2,fun h => left_ne_right (Prod.mk.inj h).1⟩
    · exact ⟨fun h => point_ne_left i b (Prod.mk.inj h).1,fun h => point_ne_right i b (Prod.mk.inj h).1⟩
    · exact ⟨fun h => left_ne_right (Prod.mk.inj h).1.symm,fun h => point_ne_left d b (Prod.mk.inj h).2⟩
  rcases adjacent_iff.mp adj with fw | bw
  · exact apart.1 ((sole_odd d e).mp fw)
  · have eq := (sole_odd d (e.2,e.1)).mp bw
    exact apart.2 (Prod.ext (Prod.mk.inj eq).2 (Prod.mk.inj eq).1)

theorem binary_exact (d : Nat) (z : Nat → Bool) :
    (frame (pattern d)).eval z = true ↔ z left = false ∨ z right = false := by
  rw [frame_exact,no_active]
  constructor
  · intro h
    exact h.1 _ ((sole_odd d _).mpr rfl)
  · intro h
    exact ⟨fun e used => ((sole_odd d e).mp used).symm ▸ h,by simp⟩

private def cutTint (cut v : Nat) : Bool :=
  if v = right then true else decide (point cut true < v)

private theorem tint_left (j : Nat) : cutTint j left = false := by
  have below : ¬ point j true < left := by simp [point,left,node,layer]
  simp [cutTint,left_ne_right,below]

private theorem tint_right (j : Nat) : cutTint j right = true := by simp [cutTint]

private theorem tint_point (j i : Nat) (b : Bool) : cutTint j (point i b) = decide (j < i) := by
  rw [cutTint,ite_eq_right (point_ne_right i b)]
  congr 1
  apply propext
  cases b <;> simp [point,node,layer]; omega

def Cut (d : Nat) (z : Nat → Bool) : Prop :=
  z left = true ∨ z right = true ∨ ∃ i ≤ d, z (point i false) = true ∧ z (point i true) = true

private theorem cut_yields_signs {d : Nat} {z : Nat → Bool} (cut : Cut d z) :
    ∃ tint,ResidualSigns (pattern d) z tint := by
  rcases cut with start | finish | ⟨i,range,both⟩
  · refine ⟨fun _ => false,?_,by simp⟩
    intro e used a _
    obtain rfl := (sole_odd d e).mp used
    exact (Bool.false_ne_true (a.symm.trans start)).elim
  · refine ⟨fun _ => false,?_,by simp⟩
    intro e used _ b
    obtain rfl := (sole_odd d e).mp used
    exact (Bool.false_ne_true (b.symm.trans finish)).elim
  · refine ⟨cutTint i,?_,?_⟩
    · intro e used _ _
      obtain rfl := (sole_odd d e).mp used
      simp [tint_left,tint_right]
    · intro e used a b
      have layerOn (k : Bool) : z (point i k) = true := by cases k <;> tauto
      rcases (support_exact d e).mp used with ⟨u,rfl⟩ | ⟨j,_,u,v,rfl⟩ | ⟨u,rfl⟩
      · simp [tint_left,tint_point]
      · change cutTint i (point j u) = cutTint i (point (j+1) v)
        rw [tint_point,tint_point]
        by_cases early : i < j
        · simp [early,show i < j+1 by omega]
        by_cases late : i < j+1
        · have same : j = i := by omega
          subst j
          exact (Bool.false_ne_true (a.symm.trans (layerOn u))).elim
        · simp [early,late]
      · change cutTint i right = cutTint i (point d u)
        rw [tint_right,tint_point]
        by_cases before : i < d
        · simp [before]
        · have same : d = i := by omega
          subst d
          exact (Bool.false_ne_true (b.symm.trans (layerOn u))).elim

private theorem signs_force_cut {d : Nat} {z tint : Nat → Bool} (fits : ResidualSigns (pattern d) z tint) :
    Cut d z := by
  by_contra missing
  unfold Cut at missing
  push Not at missing
  have leftOff : z left = false := Bool.eq_false_iff.mpr missing.1
  have rightOff : z right = false := Bool.eq_false_iff.mpr missing.2.1
  let choose (i : Nat) : Bool := z (point i false)
  have available (i : Nat) (hi : i ≤ d) : z (point i (choose i)) = false := by
    cases h : z (point i false) with
    | false => simp [choose,h]
    | true =>
      have other : z (point i true) = false := Bool.eq_false_iff.mpr (fun yes => missing.2.2 i hi h yes)
      simpa [choose,h] using other
  have path (i : Nat) (hi : i ≤ d) : tint left = tint (point i (choose i)) := by
    induction i with
    | zero =>
      exact fits.2 (left,point 0 (choose 0)) ((support_exact ..).mpr (.inl ⟨_,rfl⟩))
        leftOff (available 0 hi)
    | succ i ih =>
      have step := fits.2 (point i (choose i),point (i+1) (choose (i+1)))
        ((support_exact ..).mpr (.inr (.inl ⟨i,by omega,_,_,rfl⟩)))
        (available i (by omega)) (available (i+1) hi)
      exact (ih (by omega)).trans step
  have last := fits.2 (right,point d (choose d)) ((support_exact ..).mpr (.inr (.inr ⟨_,rfl⟩)))
    rightOff (available d le_rfl)
  have contradiction := fits.1 (left,right) ((sole_odd ..).mpr rfl) leftOff rightOff
  exact contradiction ((path d le_rfl).trans last.symm)

def Feasible (d : Nat) (z : Nat → Bool) : Prop :=
  (frame (pattern d)).eval z = true ∧ ∃ tint,ResidualSigns (pattern d) z tint

theorem feasible_exact (d : Nat) (z : Nat → Bool) :
    Feasible d z ↔ (z left = false ∨ z right = false) ∧ Cut d z := by
  constructor
  · rintro ⟨yes,tint,fit⟩
    exact ⟨(binary_exact ..).mp yes,signs_force_cut fit⟩
  · rintro ⟨frame,cut⟩
    exact ⟨(binary_exact ..).mpr frame,cut_yields_signs cut⟩

private theorem remainder_exact (h a b : Fin 3) (ha : a ≠ h) (hb : b ≠ h) :
    remainingBit h a = remainingBit h b ↔ a = b := by
  revert h a b
  decide +kernel

theorem membership_projection (d : Nat) (z : Nat → Bool) :
    Feasible d z ↔ ∃ (f : Nat → Fin 3) (h : Fin 3),Proper (erase (pattern d)) f ∧
      (∀ e ∈ table (pattern d),PairBoundary.allows f e h) ∧
      ∀ v ∈ (erase (pattern d)).1,membership f h v = z v := by
  constructor
  · rintro ⟨binary,tint,signs⟩
    refine ⟨paint z tint,0,paint_proper binary signs,paint_supports signs,?_⟩
    intro v _
    cases hi : z v <;> cases hj : tint v <;> simp [membership,paint,hi,hj]
  · rintro ⟨f,h,proper,supports,agree⟩
    have frameHolds := model_frame proper supports
    have terminals := exterior_edge_names ((sole_odd d (left,right)).mpr rfl)
    have side := (binary_exact d _).mp frameHolds
    rw [agree left terminals.1,agree right terminals.2] at side
    have off {v : Nat} (live : v ∈ (erase (pattern d)).1) (out : z v = false) : f v ≠ h :=
      of_decide_eq_false ((agree v live).trans out)
    refine ⟨(binary_exact d z).mpr side,remainingBit h ∘ f,?_,?_⟩
    · intro e used a b same
      obtain ⟨liveA,liveB⟩ := exterior_edge_names used
      have equal := (remainder_exact h _ _ (off liveA a) (off liveB b)).mp same
      exact proper e.1 liveA e.2 liveB (adjacent_iff.mpr (.inl used)) equal
    · intro e used a b
      obtain ⟨liveA,liveB⟩ := table_names used
      rcases supports e used with equal | collides | collides
      · exact congrArg (remainingBit h) equal
      · exact (off liveA a collides.symm).elim
      · exact (off liveB b collides.symm).elim

theorem source_size (d : Nat) :
    (source d).1.length = 6*d+10 ∧ (source d).2.length = 12*d+14 := by
  simp [source,make,bank,exterior,names,rails,border,stepPairs,links,bits,List.length_flatMap,Nat.mul_comm]
  omega

end CanonicalResidual.ColourApexFold.TerminalPadding.PairBank.Choice.Realize.Layered
