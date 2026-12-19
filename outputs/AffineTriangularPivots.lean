import ResidualAffineClauseVolume
import FlipNormalization

/-! Use independent coordinate reads of a homogeneous XOR system. A coordinate
is kept exactly when a model can change it while leaving every earlier read zero. -/
namespace CanonicalResidual.AffineTriangularPivots

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin.AffineRows (Equations)
open PhaseJoin.Cofactor (Assignment)
open PhaseJoin.AffineClauseLearning (pin)
open PhaseJoin.AffineClauseVolume (cons_holds pin_holds)

abbrev Names := List Nat

def Homogeneous (F : Equations) : Prop := ∀ e ∈ F, e.rhs = false

def sameAt (ns : Names) (a b : Assignment) : Prop := ∀ v ∈ ns, a v = b v

def cold (ns : Names) : Equations := ns.map fun v => pin (v,false)

def openAt (F : Equations) (past : Names) (v : Nat) : Bool :=
  XORSAT.solve (pin (v,true) :: (cold past ++ F))

theorem cold_exact (ns : Names) (d : Assignment) :
    (cold ns).Holds d ↔ sameAt ns d (fun _ => false) := by
  simp only [cold,AffineSystem.Holds,List.forall_mem_map,pin_holds,sameAt]

theorem append_holds (F G : Equations) (d : Assignment) :
    AffineSystem.Holds (F ++ G) d ↔ F.Holds d ∧ G.Holds d := by
  simp only [AffineSystem.Holds,List.forall_mem_append]

theorem openAt_exact (F : Equations) (past : Names) (v : Nat) :
    openAt F past v = true ↔ ∃ d : Assignment, F.Holds d ∧ sameAt past d (fun _ => false) ∧ d v = true := by
  rw [openAt,XORSAT.solve_eq_true_iff]
  apply exists_congr
  intro d
  rw [cons_holds,append_holds,cold_exact]
  tauto

theorem xor_twice (a d : Assignment) : FlipNormalization.xor (FlipNormalization.xor a d) d = a := by
  funext v
  change ((a v ^^ d v) ^^ d v) = a v
  cases a v <;> cases d v <;> rfl

theorem xor_assoc (a b d : Assignment) :
    FlipNormalization.xor (FlipNormalization.xor a b) d =
      FlipNormalization.xor a (FlipNormalization.xor b d) := by
  funext v
  exact Bool.xor_assoc (a v) (b v) (d v)

theorem xor_board {F : Equations} {a d : Assignment} (ha : F.Holds a)
    (zero : ∀ e ∈ F, ((e.vars.map d).sum : Bool) = false) :
    F.Holds (FlipNormalization.xor a d) := by
  intro e he
  change ((e.vars.map fun v => a v + d v).sum : Bool) = e.rhs
  rw [List.sum_map_add,zero e he]
  exact (add_zero _).trans (ha e he)

theorem xor_model {F : Equations} (linear : Homogeneous F) {a d : Assignment}
    (ha : F.Holds a) (hd : F.Holds d) : F.Holds (FlipNormalization.xor a d) :=
  xor_board ha fun e he => (hd e he).trans (linear e he)

theorem zero_model {F : Equations} (linear : Homogeneous F) : F.Holds (fun _ => false) := by
  have onRow (vs : Names) : ((vs.map fun _ => false).sum : Bool) = false := by
    induction vs with
    | nil => rfl
    | cons v vs ih => simp only [List.map_cons,List.sum_cons,ih]; rfl
  exact fun e he => (onRow e.vars).trans (linear e he).symm

def scan (F : Equations) (past : Names) : Names → Names
  | [] => []
  | v::vs =>
    let rest := scan F (past ++ [v]) vs
    if openAt F past v then v::rest else rest

def pivotsWith (F : Equations) (past ns : Names) : Names :=
  ((ns.zipIdx.filter fun p => openAt F (past ++ ns.take p.2) p.1).map Prod.fst)

theorem pivotsWith_scan (F : Equations) (past ns : Names) : pivotsWith F past ns = scan F past ns := by
  induction ns generalizing past with
  | nil => rfl
  | cons n ns ih =>
    have same : (List.map Prod.fst (List.filter
        (fun p : Nat × Nat => openAt F (past ++ n :: ns.take p.2) p.1) ns.zipIdx)) =
        scan F (past ++ [n]) ns := by
      simpa only [pivotsWith,List.append_assoc,List.singleton_append] using ih (past ++ [n])
    cases h : openAt F past n
    · simp only [pivotsWith,List.zipIdx_cons',List.filter_cons,List.filter_map,List.take_zero,
        List.append_nil,h,Bool.false_eq_true,ite_false,List.map_map,scan]
      exact same
    · simp only [pivotsWith,List.zipIdx_cons',List.filter_cons,List.filter_map,List.take_zero,
        List.append_nil,h,scan]
      change n :: List.map Prod.fst (List.map (Prod.map id (· + 1)) (List.filter
        (fun p : Nat × Nat => openAt F (past ++ (n::ns).take (p.2+1)) p.1) ns.zipIdx)) =
          n :: scan F (past ++ [n]) ns
      rw [List.map_map]
      exact congrArg (n :: ·) same

def pivots (F : Equations) (ns : Names) : Names := pivotsWith F [] ns

theorem scan_sublist (F : Equations) (past ns : Names) : (scan F past ns).Sublist ns := by
  induction ns generalizing past with
  | nil => simp [scan]
  | cons v ns ih =>
    have tail := ih (past ++ [v])
    by_cases selected : openAt F past v = true
    · simpa [scan,selected] using tail.cons_cons v
    · simpa [scan,selected] using tail.cons v

theorem pivots_sublist (F : Equations) (ns : Names) : (pivots F ns).Sublist ns := by
  rw [pivots,pivotsWith_scan]
  exact scan_sublist F [] ns

theorem models_with_reads {F : Equations} (linear : Homogeneous F) (past ns : Names)
    (b wanted : Assignment) (base : F.Holds b) :
    ∃ d : Assignment, F.Holds d ∧ sameAt past d b ∧ sameAt (scan F past ns) d wanted := by
  induction ns generalizing past b with
  | nil => exact ⟨b,base,fun _ _ => rfl,by simp [scan,sameAt]⟩
  | cons v ns ih =>
    by_cases chosen : openAt F past v = true
    · obtain ⟨m,valid,old,active⟩ := (openAt_exact F past v).mp chosen
      let a := if b v = wanted v then b else FlipNormalization.xor b m
      have holds : F.Holds a := by
        dsimp only [a]
        split
        · exact base
        · exact xor_model linear base valid
      have earlier : sameAt past a b := by
        intro u hu
        have zero := old u hu
        by_cases eq : b v = wanted v <;> simp [a,eq,FlipNormalization.xor,zero]
      have fixed : a v = wanted v := by
        by_cases eq : b v = wanted v
        · simp [a,eq]
        · cases hx : b v <;> cases hy : wanted v <;> simp_all [a,FlipNormalization.xor]
      obtain ⟨d,model,stable,later⟩ := ih (past ++ [v]) a holds
      refine ⟨d,model,fun u hu => (stable u (List.mem_append_left _ hu)).trans (earlier u hu),?_⟩
      have scanEq : scan F past (v::ns) = v :: scan F (past ++ [v]) ns := by simp [scan,chosen]
      rw [scanEq]
      intro u hu
      rcases List.mem_cons.mp hu with atHead | laterMem
      · subst u
        exact (stable v (List.mem_append_right _ (by simp))).trans fixed
      · exact later u laterMem
    · obtain ⟨d,model,stable,later⟩ := ih (past ++ [v]) b base
      exact ⟨d,model,fun u hu => stable u (List.mem_append_left _ hu),by simpa [scan,chosen] using later⟩

theorem scan_forces {F : Equations} {d : Assignment} (hd : F.Holds d) (past ns : Names)
    (earlier : sameAt past d (fun _ => false)) (chosen : sameAt (scan F past ns) d (fun _ => false)) :
    sameAt ns d (fun _ => false) := by
  induction ns generalizing past with
  | nil => simp [sameAt]
  | cons v ns ih =>
    have z : d v = false := by
      by_cases found : openAt F past v = true
      · exact chosen v (by simp [scan,found])
      · apply Bool.eq_false_iff.mpr
        intro one
        exact found ((openAt_exact F past v).mpr ⟨d,hd,earlier,one⟩)
    have unchanged : sameAt (past ++ [v]) d (fun _ => false) := by
      intro u hu
      rcases List.mem_append.mp hu with left | right
      · exact earlier u left
      · have same := List.mem_singleton.mp right
        exact same.symm ▸ z
    have sub : sameAt (scan F (past ++ [v]) ns) d (fun _ => false) := by
      intro u hu
      exact chosen u (by by_cases h : openAt F past v = true <;> simp [scan,h,hu])
    intro u hu
    rcases List.mem_cons.mp hu with rfl | rest
    · exact z
    · exact ih (past ++ [v]) unchanged sub u rest

theorem models_match_pivots {F : Equations} (linear : Homogeneous F) (ns : Names) (wanted : Assignment) :
    ∃ d : Assignment, F.Holds d ∧ sameAt (pivots F ns) d wanted := by
  obtain ⟨d,hd,_,found⟩ := models_with_reads linear [] ns (fun _ => false) wanted (zero_model linear)
  exact ⟨d,hd,by simpa only [pivots,pivotsWith_scan] using found⟩

theorem models_equal_on_names {F : Equations} (linear : Homogeneous F) (ns : Names) {a b : Assignment}
    (ha : F.Holds a) (hb : F.Holds b) (equal : sameAt (pivots F ns) a b) : sameAt ns a b := by
  let d := FlipNormalization.xor a b
  have past : sameAt [] d (fun _ => false) := by simp [sameAt]
  have piv : sameAt (scan F [] ns) d (fun _ => false) := by
    intro v hv
    rw [pivots,pivotsWith_scan] at equal
    simp [d,FlipNormalization.xor,equal v hv]
  have vanish := scan_forces (xor_model linear ha hb) [] ns past piv
  intro v hv
  have zero := vanish v hv
  change (a v ^^ b v) = false at zero
  cases hx : a v <;> cases hy : b v <;> simp_all

def Visible (F : Equations) (ns : Names) :=
  {p : (↑ns.toFinset → Bool) // ∃ a : Assignment, F.Holds a ∧ ∀ v : ↑ns.toFinset, p v = a v.val}

def observePivots (F : Equations) (ns : Names) (p : Visible F ns) : ↑(pivots F ns).toFinset → Bool :=
  fun v => p.val ⟨v.val,List.mem_toFinset.mpr ((pivots_sublist F ns).subset (List.mem_toFinset.mp v.property))⟩

theorem observe_bijective {F : Equations} (linear : Homogeneous F) (ns : Names) :
    Function.Bijective (observePivots F ns) := by
  constructor
  · intro x y same
    obtain ⟨a,ha,hx⟩ := x.property
    obtain ⟨b,hb,hy⟩ := y.property
    have atPivots : sameAt (pivots F ns) a b := by
      intro v hv
      let j : ↑(pivots F ns).toFinset := ⟨v,List.mem_toFinset.mpr hv⟩
      have got := congrFun same j
      simpa only [observePivots,hx,hy,j] using got
    have all := models_equal_on_names linear ns ha hb atPivots
    apply Subtype.ext
    funext v
    exact (hx v).trans ((all v.val (List.mem_toFinset.mp v.property)).trans (hy v).symm)
  · intro bits
    let a : Assignment := fun v => if found : v ∈ (pivots F ns).toFinset then bits ⟨v,found⟩ else false
    obtain ⟨d,hd,reads⟩ := models_match_pivots linear ns a
    refine ⟨⟨fun v => d v.val,⟨d,hd,fun _ => rfl⟩⟩,?_⟩
    funext v
    change d v.val = bits v
    have here := reads v.val (List.mem_toFinset.mp v.property)
    exact here.trans (dite_eq_left v.property)

theorem visible_count {F : Equations} (linear : Homogeneous F) (ns : Names) :
    Nat.card (Visible F ns) = 2 ^ (pivots F ns).toFinset.card := by
  classical
  rw [Nat.card_congr (Equiv.ofBijective _ (observe_bijective linear ns)),Nat.card_eq_fintype_card,
    Fintype.card_fun,Fintype.card_bool,Fintype.card_coe]

end CanonicalResidual.AffineTriangularPivots

#print axioms CanonicalResidual.AffineTriangularPivots.models_match_pivots
#print axioms CanonicalResidual.AffineTriangularPivots.models_equal_on_names
