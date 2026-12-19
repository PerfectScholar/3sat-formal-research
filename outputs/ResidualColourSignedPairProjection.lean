import ResidualColourSignedPairs
import ResidualColourApexLift
import ResidualPhaseAffineProjection

/-! Eliminate pair orientations before any palette has been chosen. -/
namespace CanonicalResidual.ColourApexFold.SignedPairs

open Cslib.Logic.PL Cslib.Complexity PhaseJoin

def stride (p : Cover) : Nat := ApexLift.bound (p.1,[])

theorem below_stride {p : Cover} {v : Nat} (here : v ∈ p.1) : v < stride p :=
  ApexLift.below_bound (g := (p.1,[])) here

def direction (v : Nat) : Nat := 2*v

def pairIndex (width x y : Nat) : Nat := min x y * width + max x y

def query (width x y : Nat) : Nat := 2 * pairIndex width x y + 1

theorem query_symmetric (w x y : Nat) : query w x y = query w y x := by
  simp only [query,pairIndex,min_comm x y,max_comm x y]

def equation (w : Nat) (edge : Link) : AffineEquation Nat :=
  ⟨[direction edge.1,direction edge.2.1,query w edge.1 edge.2.1],edge.2.2⟩

def equations (p : Cover) : AffineRows.Equations := (openLinks p).map (equation (stride p))

def hidden (p : Cover) (ports : List Nat) : List Nat :=
  (p.1.filter fun v => !ports.contains v).map direction

def projection (p : Cover) (ports : List Nat) : AffineRows.Equations :=
  AffineRows.project (equations p) (hidden p ports)

def valuation (w : Nat) (m : Palette) (o : Orient) (symbol : Nat) : Bool :=
  if symbol % 2 == 0 then o (symbol/2) else
    let slot := symbol/2
    decide (m (slot/w) = m (slot%w))

theorem direction_value (w : Nat) (m : Palette) (o : Orient) (v : Nat) :
    valuation w m o (direction v) = o v := by
  have even : (2*v)%2 = 0 := by omega
  have site : (2*v)/2 = v := by omega
  simp only [valuation,direction,even,beq_self_eq_true,ite_true,site]

theorem query_value {w u v : Nat} (hu : u < w) (hv : v < w) (m : Palette) (o : Orient) :
    valuation w m o (query w u v) = decide (m u = m v) := by
  let i := pairIndex w u v
  have parity : (2*i+1)%2 = 1 := by omega
  have slot : (2*i+1)/2 = i := by omega
  have small : max u v < w := max_lt hu hv
  have pos : 0 < w := Nat.zero_lt_of_lt hu
  have fst : i / w = min u v := by
    unfold i pairIndex
    rw [Nat.add_comm,Nat.add_mul_div_right _ _ pos,Nat.div_eq_of_lt small,Nat.zero_add]
  have snd : i % w = max u v := by
    unfold i pairIndex
    rw [Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt small]
  have odd : ((2*i+1)%2 == 0) ≠ true := by rw [parity]; decide
  change valuation w m o (2*i+1) = _
  simp only [valuation,ite_eq_right odd,slot,fst,snd]
  rcases le_total u v with h | h
  · rw [min_eq_left h,max_eq_right h]
  · simp only [min_eq_right h,max_eq_left h,eq_comm (a := m v) (b := m u)]

private theorem hidden_exact {p : Cover} {ports : List Nat} {v : Nat} :
    direction v ∈ hidden p ports ↔ v ∈ p.1 ∧ v ∉ ports := by
  constructor
  · intro found
    obtain ⟨u,listed,same⟩ := List.mem_map.mp found
    have equal : u = v := by unfold direction at same; omega
    subst u
    obtain ⟨used,off⟩ := List.mem_filter.mp listed
    refine ⟨used,fun atPort => ?_⟩
    rw [List.contains_iff_mem.mpr atPort] at off
    exact Bool.false_ne_true off
  · rintro ⟨listed,outside⟩
    exact List.mem_map.mpr ⟨v,List.mem_filter.mpr ⟨listed,by
      have off := Bool.eq_false_iff.mpr (fun h => outside (List.contains_iff_mem.mp h))
      rw [off]
      decide⟩,rfl⟩

private theorem hidden_even {p : Cover} {ports : List Nat} {v : Nat} (h : v ∈ hidden p ports) :
    v % 2 = 0 := by
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp h
  unfold direction
  omega

private theorem combine (a b c k : Bool) : a + (b+c) = k ↔ ((a^^b)^^c) = k := by
  cases a <;> cases b <;> cases c <;> cases k <;> decide

private theorem equation_holds (w : Nat) (edge : Link) (a : Nat → Bool) :
    (equation w edge).Holds a ↔
      ((a (direction edge.1) ^^ a (direction edge.2.1)) ^^ a (query w edge.1 edge.2.1)) = edge.2.2 := by
  unfold equation AffineEquation.Holds
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
  exact combine _ _ _ _

theorem equations_exact (p : Cover) (m : Palette) (o : Orient) :
    (equations p).Holds (valuation (stride p) m o) ↔ Fits p m o := by
  unfold equations AffineSystem.Holds Fits
  constructor
  · intro valid e used
    have ⟨_,left,right⟩ := open_link.mp used
    have h := (equation_holds _ _ _).mp (valid _ (List.mem_map_of_mem used))
    simpa only [direction_value,query_value (below_stride left) (below_stride right)] using h
  · intro valid row listed
    obtain ⟨e,used,rfl⟩ := List.mem_map.mp listed
    have ⟨_,left,right⟩ := open_link.mp used
    apply (equation_holds _ _ _).mpr
    simpa only [direction_value,query_value (below_stride left) (below_stride right)] using valid e used

theorem projection_exact (p : Cover) (ports : List Nat) (m : Palette) (b : Orient) :
    (projection p ports).Holds (valuation (stride p) m b) ↔
      ∃ o,Fits p m o ∧ ∀ v ∈ ports,o v = b v := by
  rw [projection,AffineRows.project_exact]
  constructor
  · rintro ⟨full,agrees,model⟩
    let o (v : Nat) := full (direction v)
    refine ⟨o,?_,?_⟩
    · intro e used
      have ⟨_,left,right⟩ := open_link.mp used
      have legal := (equation_holds _ _ _).mp (model _ (List.mem_map_of_mem used))
      have off : query (stride p) e.1 e.2.1 ∉ hidden p ports := by
        intro h
        have parity := hidden_even h
        unfold query at parity
        omega
      rw [agrees _ off,query_value (below_stride left) (below_stride right)] at legal
      exact legal
    · intro v onPort
      exact (agrees _ (fun h => (hidden_exact.mp h).2 onPort)).trans (direction_value ..)
  · rintro ⟨o,legal,pins⟩
    let full (v : Nat) := if p.1.contains v then o v else b v
    have original {v : Nat} (h : v ∈ p.1) : full v = o v := by
      exact ite_eq_left (List.contains_iff_mem.mpr h)
    refine ⟨valuation (stride p) m full,?_,(equations_exact ..).mpr ?_⟩
    · intro u notHidden
      by_cases h : u % 2 == 0
      · have same : u = direction (u/2) := by
          have even : u%2 = 0 := beq_iff_eq.mp h
          unfold direction
          omega
        have retainedOrientation : full (u/2) = b (u/2) := by
          by_cases live : u/2 ∈ p.1
          · rw [original live]
            have atPort : u/2 ∈ ports := by
              by_contra missing
              apply notHidden
              rw [same]
              exact hidden_exact.mpr ⟨live,missing⟩
            exact pins _ atPort
          · exact ite_eq_right (fun seen => live (List.contains_iff_mem.mp seen))
        simp only [valuation,ite_eq_left h,retainedOrientation]
      · simp only [valuation,ite_eq_right h]
    · intro e used
      have touch := (open_link.mp used).2
      rw [original touch.1,original touch.2]
      exact legal e used

theorem projection_size (p : Cover) (ports : List Nat) :
    (projection p ports).length ≤ (openLinks p).length := by
  simpa only [projection,equations,List.length_map] using AffineRows.project_length (equations p) (hidden p ports)

theorem projection_forgets {p : Cover} {ports : List Nat} {v : Nat} (here : v ∈ p.1) (off : v ∉ ports) :
    ∀ row ∈ projection p ports,direction v ∉ row.vars :=
  AffineRows.project_omits _ _ (hidden_exact.mpr ⟨here,off⟩)

theorem projection_labels {p : Cover} {ports : List Nat} {row : AffineEquation Nat}
    (listed : row ∈ projection p ports) {x : Nat} (used : x ∈ row.vars) :
    (∃ v ∈ ports,x = direction v) ∨
      ∃ e ∈ openLinks p,x = query (stride p) e.1 e.2.1 := by
  have label : x ∈ XORSAT.labels (equations p) :=
    (AffineRows.project_board (equations p) (hidden p ports) row listed).subset used
  obtain ⟨source,sourceIn,hit⟩ := XORSAT.mem_labels.mp label
  obtain ⟨e,edgeIn,rfl⟩ := List.mem_map.mp sourceIn
  have ⟨_,a,b⟩ := open_link.mp edgeIn
  have allowed (v : Nat) (live : v ∈ p.1) (same : x = direction v) : v ∈ ports := by
    by_contra off
    exact projection_forgets live off row listed (same ▸ used)
  rcases (show x = direction e.1 ∨ x = direction e.2.1 ∨ x = query (stride p) e.1 e.2.1 from by
    simpa only [equation,List.mem_cons,List.not_mem_nil,or_false] using hit) with h | h | h
  · exact .inl ⟨e.1,allowed e.1 a h,h⟩
  · exact .inl ⟨e.2.1,allowed e.2.1 b h,h⟩
  · exact .inr ⟨e,edgeIn,h⟩

theorem palettes_exact (p : Cover) : Colourable (build p) 3 ↔
    ∃ m,(projection p []).Holds (valuation (stride p) m (fun _ => false)) := by
  rw [colourable_exact]
  constructor
  · rintro ⟨m,o,fit⟩
    exact ⟨m,(projection_exact ..).mpr ⟨o,fit,by simp⟩⟩
  · rintro ⟨m,ok⟩
    obtain ⟨o,fit,_⟩ := (projection_exact ..).mp ok
    exact ⟨m,o,fit⟩

end CanonicalResidual.ColourApexFold.SignedPairs
