import RealKFull.Cover
namespace RealKFull
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def Cell.pt (A : Cell) : Z := (A.x₀,A.y₀)
def Cell.low (A : Cell) : Z := (A.l,A.y)
def Cell.high (A : Cell) : Z := (A.r,A.y+1)

def edge (D : Nat) (C : Chart) (A B : Cell) : Bool :=
  let f := mul D (unit D)
  let l := f A.low
  let r := f A.high
  let i := (l.1-B.r)/C.n+1
  let j := (l.2-(B.y+1))/C.n+1
  decide (r.1-B.l ≤ i*C.n ∨ r.2-B.y ≤ j*C.n ∨ B.rank < A.rank ∨
    (B.rank = A.rank ∧ r.1-B.l ≤ (i+1)*C.n ∧ r.2-B.y ≤ (j+1)*C.n ∧
     rest (f A.pt) C.H (i,j) = B.pt))

def structural (D : Nat) (C : Chart) : Bool :=
  let u := unit D
  decide (0 < C.n ∧ 0 < C.H ∧ 0 < u.1 ∧ 0 < u.2 ∧
          3 ≤ tr D u ∧ (N D u = 1 ∨ N D u = -1)) &&
  C.boxes.all fun A =>
    decide (0 ≤ A.y₀ ∧ A.y₀ ≤ C.H ∧ (N D (rest A.pt C.H (A.i,A.j))).natAbs = C.K.toNat ∧
      0 < C.K) && C.boxes.all (edge D C A)

theorem transitions : entries.all (fun e => structural e.D (chart e.D)) = true :=
  by decide +kernel

theorem coordinateStep (a b p q r s n w x y j : Int)
    (ha : 0 < a) (hb : 0 ≤ b) (hw : 0 < w)
    (hx : p*w ≤ n*x ∧ n*x < q*w) (hy : r*w ≤ n*y ∧ n*y < s*w)
    (l h : Int) (hz : l*w ≤ n*(a*x+b*y-w*j) ∧ n*(a*x+b*y-w*j) < h*w) :
    a*p+b*r-h < j*n ∧ j*n < a*q+b*s-l := by
  have f := Int.mul_le_mul_of_nonneg_left hx.1 (Int.le_of_lt ha)
  have g := Int.mul_le_mul_of_nonneg_left hy.1 hb
  have u := Int.mul_lt_mul_of_pos_left hx.2 ha
  have v := Int.mul_le_mul_of_nonneg_left (Int.le_of_lt hy.2) hb
  constructor <;> apply Int.lt_of_mul_lt_mul_right _ (Int.le_of_lt hw) <;> expandInt

theorem nextRank (D : Nat) (C : Chart) (A B : Cell) (x z : Z) (w : Int) (hw : 0 < w)
    (st : structural D C) (hA : A ∈ C.boxes) (hB : B ∈ C.boxes)
    (ha : loc C w x A) (hb : loc C w (rest (mul D (unit D) x) w z) B) :
    B.rank < A.rank ∨ B.rank = A.rank ∧ rest (mul D (unit D) A.pt) C.H z = B.pt := by
  simp only [structural,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at st
  obtain ⟨⟨hn,_,hp,hr,_⟩,tab⟩ := st
  have ok := (tab A hA).2 B hB
  let e := unit D
  let c : Int := (D/4:Nat)
  let t : Int := (D%2:Nat)
  have cc : 0 ≤ c*e.2 := Int.mul_nonneg (by dsimp [c]; omega) (by exact Int.le_of_lt hr)
  have tt : 0 ≤ e.1+t*e.2 := Int.le_trans (Int.le_of_lt hp)
    (Int.le_add_of_nonneg_right (Int.mul_nonneg (by dsimp [t]; omega) (Int.le_of_lt hr)))
  have P (u : Z) : mul D (unit D) u =
      (e.1*u.1+c*e.2*u.2,e.2*u.1+(e.1+t*e.2)*u.2) := by
    dsimp only [mul,e,c,t]; apply Prod.ext <;> dsimp only <;> expandInt
  rw [P] at hb
  have X := coordinateStep _ _ _ _ _ _ _ _ _ _ z.1 hp cc hw ⟨ha.1,ha.2.1⟩ ha.2.2 _ _
    ⟨hb.1,hb.2.1⟩
  have Y := coordinateStep _ _ _ _ _ _ _ _ _ _ z.2 hr tt hw ⟨ha.1,ha.2.1⟩ ha.2.2 _ _ hb.2.2
  have bound (l h j : Int) (v : l < j*C.n ∧ j*C.n < h) :
      (l/C.n+1)*C.n < h ∧ (h ≤ (l/C.n+1+1)*C.n → l/C.n+1 = j) := by
    have le : l/C.n+1 ≤ j := (Int.ediv_lt_iff_lt_mul hn).mpr v.1
    have m := Int.mul_le_mul_of_nonneg_right le (Int.le_of_lt hn)
    refine ⟨by omega,fun he => ?_⟩
    have := Int.lt_of_mul_lt_mul_right (Int.lt_of_lt_of_le v.2 he) (Int.le_of_lt hn)
    omega
  obtain ⟨xl,xe⟩ := bound _ _ _ X
  obtain ⟨yl,ye⟩ := bound _ _ _ Y
  simp only [edge,decide_eq_true_eq,P,Cell.low,Cell.high] at ok
  rcases ok with f|f|h|⟨h,f,g,r⟩
  · exact False.elim (Int.not_le.mpr xl f)
  · exact False.elim (Int.not_le.mpr yl f)
  · exact .inl h
  · rw [xe f,ye g] at r
    rw [P]
    exact .inr ⟨h,r⟩

def offset (H w : Int) (x c : Z) : Z := (H*x.1-w*c.1,H*x.2-w*c.2)
theorem offsetStep (D : Nat) (u x c z : Z) (H w : Int) :
    offset H w (rest (mul D u x) w z) (rest (mul D u c) H z) =
    mul D u (offset H w x c) := by
  apply Prod.ext <;> dsimp only [offset,rest,mul] <;> expandInt

theorem moveBack (D : Nat) (u v x z : Z) (w : Int) (hu : mul D v u = (1,0)) :
    mul D v (rest (mul D u x) w z) = rest x w (mul D v z) := by
  have assoc : mul D v (rest (mul D u x) w z) =
      rest (mul D (mul D v u) x) w (mul D v z) := by
    apply Prod.ext <;> dsimp only [rest,mul] <;> expandInt
  rw [assoc,hu]
  simp [mul,rest]

def inverseUnit (D : Nat) := if N D (unit D) = 1 then conj D (unit D) else neg (conj D (unit D))

theorem inverseTable : entries.all (fun e =>
    let v := inverseUnit e.D
    decide (mul e.D v (unit e.D) = (1,0) ∧ (N e.D v = 1 ∨ N e.D v = -1))) = true :=
  by decide +kernel

theorem moveHit (e : Entry) (he : e ∈ entries) (C : Chart) (w : Int) (x z : Z)
    (h : hit C e.D w (rest (mul e.D (unit e.D) x) w z)) : hit C e.D w x := by
  obtain ⟨u,h⟩ := h
  let v := inverseUnit e.D
  have iv : mul e.D v (unit e.D) = (1,0) ∧ (N e.D v = 1 ∨ N e.D v = -1) :=
    of_decide_eq_true (List.all_eq_true.mp inverseTable e he)
  refine ⟨mul e.D v (add z u),?_⟩
  unfold close at h ⊢
  have sub (y : Z) : rest (rest y w z) w u = rest y w (add z u) := by
    apply Prod.ext <;> dsimp only [rest,add] <;> expandInt
  rw [sub] at h
  rw [← moveBack _ _ _ _ _ _ iv.1,normStep]
  rcases iv.2 with hv|hv <;> rw [hv] <;> simp only [Int.one_mul,Int.neg_mul] <;> omega
end RealKFull
