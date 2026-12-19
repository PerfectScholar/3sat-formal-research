import ResidualNAEQuadraticCliqueSymmetricPairCountAlgebra

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.ClassCounts

open TernaryProfile (Spin toSpin)
open DensePairs.SoftLock.PairBand (endpoints)
open Iteration (Feasible)

set_option maxHeartbeats 1450000

def observed (es : List Coupling) (ps : List Key) : List Coupling :=
  (pairs ps).map fun pq => uniformRow (bias es pq.1 pq.2) (pq.1.1,pq.2.1)

def first (xs : List Key) : Key := xs.getD 0 (0,0)
def second (xs : List Key) : Key := xs.getD 1 (0,0)

def sameClass (es ds : List Coupling) (ps : List Key) (p : Key) : Bool :=
  (penalty es (first ps) == penalty es p) && TwoClasses.twins ds (ps.map Prod.fst) (first ps).1 p.1

def split (es : List Coupling) (ps : List Key) : Classes :=
  let test := sameClass es (observed es ps) ps
  (ps.filter test,ps.filter (fun p => !test p))

def rates (es ds : List Coupling) (xs ys : List Key) : Rates :=
  let a := first xs
  let b := first ys
  ((penalty es a,penalty es b),
    TwoClasses.lookupWeight ds a.1 (second xs).1,
    TwoClasses.lookupWeight ds b.1 (second ys).1,
    TwoClasses.lookupWeight ds a.1 b.1)

def discover (es : List Coupling) (ps : List Key) : Model :=
  let groups := split es ps
  (groups,rates es (observed es ps) groups.1 groups.2)

def fits (es : List Coupling) (ps : List Key) (m : Model) : Bool :=
  (ps.all fun p => penalty es p == diagonal m p) &&
    ((pairs ps).all fun pq => bias es pq.1 pq.2 == interaction m pq.1 pq.2)

theorem discover_perm (es : List Coupling) (ps : List Key) :
    ps.Perm ((discover es ps).1.1++(discover es ps).1.2) :=
  (List.filter_append_perm _ _).symm

theorem discover_disjoint (es : List Coupling) (ps : List Key) :
    (discover es ps).1.1.Disjoint (discover es ps).1.2 := by
  apply List.disjoint_left.mpr
  intro p hp hq
  have ok := (List.mem_filter.mp hp).2
  have no := (List.mem_filter.mp hq).2
  rw [ok] at no
  cases no

def read (a : Nat → Bool) (p : Key) : Spin := toSpin (difference a p)

private theorem read_signed (a : Nat → Bool) (p : Key) : TernaryProfile.signed (read a p) = difference a p := by
  rcases difference_values a p with h | h | h <;> norm_num [read,toSpin,TernaryProfile.signed,h]

theorem defect_score {es : List Coupling} {ps : List Key} {m : Model}
    (perm : ps.Perm (m.1.1++m.1.2)) (apart : m.1.1.Disjoint m.1.2)
    (ok : fits es ps m = true) (a : Nat → Bool) :
    defectEnergy es ps a = score m (counts (m.1.1.map (read a))) (counts (m.1.2.map (read a))) := by
  obtain ⟨diag,off⟩ := Bool.and_eq_true_iff.mp ok
  have unary : (ps.map fun p => -2*lock es p*(difference a p)^2) =
      ps.map (fun p => diagonal m p*(TernaryProfile.signed (read a p))^2) := by
    apply List.map_congr_left
    intro p hp
    have w := beq_iff_eq.mp (List.all_eq_true.mp diag p hp)
    rw [read_signed,← w]
    rfl
  have pairsEq : (((pairs ps).map fun pq => 2*bias es pq.1 pq.2*difference a pq.1*difference a pq.2).sum) =
      pairSum (fun p q => 2*interaction m p q*TernaryProfile.signed (read a p)*TernaryProfile.signed (read a q)) ps := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro pq hp
    dsimp only
    rw [read_signed,read_signed,beq_iff_eq.mp (List.all_eq_true.mp off pq hp)]
  rw [defectEnergy,unary,pairsEq]
  exact quadratic_score perm apart (read a)

def choices (n : Nat) : List Counts :=
  (List.range (n+1)).flatMap fun p => (List.range (n+1-p)).map (p,·)

theorem seen_choice (n : Nat) (c : Counts) : c ∈ choices n ↔ c.1+c.2 ≤ n := by
  obtain ⟨p,q⟩ := c
  constructor
  · intro h
    obtain ⟨i,hi,member⟩ := List.mem_flatMap.mp h
    obtain ⟨j,hj,eq⟩ := List.mem_map.mp member
    cases eq
    have hj' := List.mem_range.mp hj
    omega
  · intro h
    exact List.mem_flatMap.mpr ⟨p,List.mem_range.mpr (by omega),
      List.mem_map.mpr ⟨q,List.mem_range.mpr (by omega),rfl⟩⟩

private def word (n : Nat) (c : Counts) : List Spin :=
  List.replicate c.1 1 ++ List.replicate c.2 2 ++ List.replicate (n-c.1-c.2) 0

private theorem word_length {n : Nat} {c : Counts} (h : c.1+c.2 ≤ n) : (word n c).length = n := by
  simp only [word,List.length_append,List.length_replicate]
  omega

private theorem word_counts (n : Nat) (c : Counts) : counts (word n c) = c := by
  obtain ⟨x,y⟩ := c
  simp [counts,word,List.countP_replicate]

private def marks (picks : List (Key × Spin)) : List (Nat × Bool) :=
  picks.flatMap fun (p,s) => [(p.1,s == 1),(p.2,s == 2)]

private def coloring (picks : List (Key × Spin)) (k : Nat) : Bool :=
  (((marks picks).find? (fun x => x.1 == k)).map Prod.snd).getD false

private theorem color_read {picks : List (Key × Spin)}
    (nd : (endpoints (picks.map Prod.fst)).Nodup) {p : Key} {s : Spin} (h : (p,s) ∈ picks) :
    read (coloring picks) p = s := by
  have names : ((marks picks).map Prod.fst).Nodup := by
    simpa only [marks,List.map_flatMap,List.map_cons,List.map_nil,endpoints,List.flatMap_map] using nd
  have hl : (p.1,s == 1) ∈ marks picks := List.mem_flatMap.mpr ⟨(p,s),h,by simp⟩
  have hr : (p.2,s == 2) ∈ marks picks := List.mem_flatMap.mpr ⟨(p,s),h,by simp⟩
  unfold read difference coloring
  rw [Recover.find_key (key := Prod.fst) names hl,Recover.find_key (key := Prod.fst) names hr]
  fin_cases s <;> rfl

theorem independent_counts {xs ys : List Key} (nd : (endpoints (xs++ys)).Nodup)
    {a b : Counts} (ha : a.1+a.2 ≤ xs.length) (hb : b.1+b.2 ≤ ys.length) :
    ∃ f : Nat → Bool, counts (xs.map (read f)) = a ∧ counts (ys.map (read f)) = b := by
  let l := word xs.length a
  let r := word ys.length b
  have ll : l.length = xs.length := word_length ha
  have lr : r.length = ys.length := word_length hb
  let u := xs.zip l
  let v := ys.zip r
  let picks := u++v
  let f := coloring picks
  have fsts : picks.map Prod.fst = xs++ys := by
    simp only [picks,u,v,List.map_append,List.map_fst_zip ll.ge,List.map_fst_zip lr.ge]
  have nd' : (endpoints (picks.map Prod.fst)).Nodup := by rwa [fsts]
  have project (rs : List (Key × Spin)) (sub : rs ⊆ picks) :
      (rs.map Prod.fst).map (read f) = rs.map Prod.snd := by
    rw [List.map_map]
    apply List.map_congr_left
    intro x hx
    exact color_read nd' (sub hx)
  have left : xs.map (read f) = l := by
    simpa only [u,List.map_fst_zip ll.ge,List.map_snd_zip ll.le] using project u (List.subset_append_left ..)
  have right : ys.map (read f) = r := by
    simpa only [v,List.map_fst_zip lr.ge,List.map_snd_zip lr.le] using project v (List.subset_append_right ..)
  exact ⟨f,by rw [left,word_counts],by rw [right,word_counts]⟩

def reaches (m : Model) (t : Int) : Bool :=
  (choices m.1.1.length).any fun a => (choices m.1.2.length).any fun b => decide (score m a b ≤ t)

theorem reaches_exact {es : List Coupling} {ps : List Key} {m : Model}
    (nd : (endpoints ps).Nodup) (perm : ps.Perm (m.1.1++m.1.2)) (apart : m.1.1.Disjoint m.1.2)
    (ok : fits es ps m = true) (t : Int) :
    reaches m t = true ↔ ∃ a, defectEnergy es ps a ≤ t := by
  constructor
  · intro hit
    obtain ⟨a,ha,getB⟩ := List.any_eq_true.mp hit
    obtain ⟨b,hb,yes⟩ := List.any_eq_true.mp getB
    have nd' : (endpoints (m.1.1++m.1.2)).Nodup :=
      ((perm.flatMap_right fun (p : Key) => [p.1,p.2]).nodup_iff).mp nd
    obtain ⟨f,hl,hr⟩ := independent_counts nd' ((seen_choice ..).mp ha) ((seen_choice ..).mp hb)
    refine ⟨f,?_⟩
    rw [defect_score perm apart ok f,hl,hr]
    exact of_decide_eq_true yes
  · rintro ⟨f,hf⟩
    rw [defect_score perm apart ok f] at hf
    have ls := counts_fit (m.1.1.map (read f))
    have rs := counts_fit (m.1.2.map (read f))
    simp only [List.length_map] at ls rs
    exact List.any_eq_true.mpr ⟨_, (seen_choice ..).mpr ls,
      List.any_eq_true.mpr ⟨_,(seen_choice ..).mpr rs,decide_eq_true hf⟩⟩

def classCheck (es : List Coupling) (ps : List Key) : Bool :=
  let m := discover es ps
  fits es ps m && !reaches m (-1)

theorem class_check_exact {es : List Coupling} {ps : List Key} (nd : (endpoints ps).Nodup)
    (ok : fits es ps (discover es ps) = true) :
    classCheck es ps = true ↔ ∀ a, 0 ≤ defectEnergy es ps a := by
  have equivalence := reaches_exact nd (discover_perm es ps) (discover_disjoint es ps) ok (-1)
  change (fits es ps (discover es ps) && !reaches (discover es ps) (-1)) = true ↔ _
  rw [ok,Bool.true_and,Bool.not_eq_true',← Bool.not_eq_true, equivalence]
  constructor
  · intro no a
    by_contra h
    exact no ⟨a,by omega⟩
  · rintro nonneg ⟨a,ha⟩
    have bound := nonneg a
    omega

theorem class_check_sound {es : List Coupling} {ps : List Key} (nd : (endpoints ps).Nodup)
    (hit : classCheck es ps = true) : ∀ a, 0 ≤ defectEnergy es ps a :=
  (class_check_exact nd (Bool.and_eq_true_iff.mp hit).1).mp hit

def combined (es : List Coupling) (ps : List Key) : Bool :=
  classCheck es ps || TernaryProfile.combinedCheck es ps

def recognizeWithCounts := recognizeWith combined

theorem recognize_with_counts_exact {e q : Energy} (h : recognizeWithCounts e = some q) :
    Feasible q ↔ Feasible e := by
  apply recognize_with_exact _ h
  intro es ps nd safe a
  rcases Bool.or_eq_true_iff.mp safe with new | old
  · exact class_check_sound nd new a
  · rcases Bool.or_eq_true_iff.mp old with first | current
    · exact RootDebit.Peel.iterated_check_sound es ps nd first a
    · exact TernaryProfile.profile_check_sound nd current a

#print axioms defect_score
#print axioms independent_counts
#print axioms reaches_exact
#print axioms class_check_exact
#print axioms recognize_with_counts_exact

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.ClassCounts
