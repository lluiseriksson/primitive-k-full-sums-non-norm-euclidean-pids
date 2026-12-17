import RealKFull.Units
import RealKFull.Trees
namespace RealKFull
set_option maxHeartbeats 60000000

def near (a b : Int) := max 0 (max a (-b))
def far (a b : Int) := max (-a) b

def fits (C : Chart) (d t a b n : Int) (z : Z) : Bool :=
  let v := b-n*z.2
  let u := 2*(a-n*z.1)+t*v
  decide ((far u (u+2+t)^2 - d*near v (v+1)^2 )*C.H^2 < 4*C.K*n^2 ∧
          (d*far v (v+1)^2 - near u (u+2+t)^2 )*C.H^2 < 4*C.K*n^2)

def cover (C : Chart) (d t a b n : Int) : SquareTree → Bool
  | .leaf i j => fits C d t a b n (i,j)
  | .hole => n == C.n && C.boxes.any (fun B => decide (B.l ≤ a ∧ a+1 ≤ B.r ∧ b = B.y))
  | .node ll lh hl hh =>
    cover C d t (2*a) (2*b) (2*n) ll &&
    cover C d t (2*a) (2*b+1) (2*n) lh &&
    cover C d t (2*a+1) (2*b) (2*n) hl &&
    cover C d t (2*a+1) (2*b+1) (2*n) hh


theorem checkedCover :
    entries.all (fun e => cover (chart e.D) e.D (e.D%2:Nat) 0 0 1 (tree e.D)) = true :=
  by decide +kernel

def close (C : Chart) (D : Nat) (w : Int) (z : Z) :=
  -(C.K*w^2) ≤ N D z * C.H^2 ∧ N D z * C.H^2 ≤ C.K*w^2

def rest (x : Z) (w : Int) (z : Z) : Z := (x.1-w*z.1,x.2-w*z.2)
def hit (C : Chart) (D : Nat) (w : Int) (x : Z) := ∃ z, close C D w (rest x w z)
def loc (C : Chart) (w : Int) (x : Z) (B : Cell) :=
  B.l*w ≤ C.n*x.1 ∧ C.n*x.1 < B.r*w ∧
  B.y*w ≤ C.n*x.2 ∧ C.n*x.2 < (B.y+1)*w

theorem squareTrap (l r x h : Int) (hh : 0 < h) (hl : l*h ≤ x) (hr : x ≤ r*h) :
    (near l r)^2*h^2 ≤ x^2 ∧ x^2 ≤ (far l r)^2*h^2 := by
  have mm (a b : Int) : max a b*h = max (a*h) (b*h) := by
    rcases Int.le_total a b with w|w
    · rw [Int.max_eq_right w, Int.max_eq_right (Int.mul_le_mul_of_nonneg_right w (by omega))]
    · rw [Int.max_eq_left w, Int.max_eq_left (Int.mul_le_mul_of_nonneg_right w (by omega))]
  let ax := max x (-x)
  have lo : near l r*h ≤ ax := by
    unfold near
    dsimp [ax]
    rw [mm,mm]
    simp only [Int.zero_mul,Int.neg_mul]
    omega
  have hi : ax ≤ far l r*h := by
    unfold far
    dsimp [ax]
    rw [mm, Int.neg_mul]
    omega
  have e : ax^2 = x^2 := by
    dsimp [ax]
    cases Int.le_total x (-x) with
    | inl he => rw [Int.max_eq_right he]; expandInt
    | inr he => rw [Int.max_eq_left he]
  have z : 0 ≤ near l r*h := Int.mul_nonneg (by unfold near; omega) (by omega)
  have q (m n : Int) (hm : 0 ≤ m) (hmn : m ≤ n) : m^2 ≤ n^2 := by
    have u := Int.mul_le_mul_of_nonneg_left hmn hm
    have v := Int.mul_le_mul_of_nonneg_right hmn (Int.le_trans hm hmn)
    simp only [Int.pow_succ,Int.pow_zero,Int.one_mul]
    omega
  have s := q _ _ z lo
  have w := q _ _ (Int.le_trans z lo) hi
  rw [e] at s w
  rw [← Int.mul_pow, ← Int.mul_pow]
  exact ⟨s,w⟩

def remainderForm (d t x y h : Int) (z : Z) :=
  (2*(x-z.1*h)+t*(y-z.2*h))^2 - d*(y-z.2*h)^2

theorem fits_sound (C : Chart) (d t a b n x y h : Int) (z : Z)
    (hd : 0 ≤ d) (ht : 0 ≤ t) (hn : 0 < n) (hh : 0 < h)
    (ha : a*h ≤ n*x ∧ n*x < (a+1)*h) (hb : b*h ≤ n*y ∧ n*y < (b+1)*h)
    (ok : fits C d t a b n z = true) :
    -(4*C.K*h^2) < remainderForm d t x y h z*C.H^2 ∧
       remainderForm d t x y h z*C.H^2 < 4*C.K*h^2 := by
  let v := b-n*z.2
  let u := 2*(a-n*z.1)+t*v
  let Y := n*(y-z.2*h)
  let X := n*(2*(x-z.1*h)+t*(y-z.2*h))
  have vl : v*h ≤ Y := by unfold v Y; expandInt
  have vr : Y ≤ (v+1)*h := by unfold v Y; expandInt
  have ul : u*h ≤ X := by
    have := Int.mul_le_mul_of_nonneg_left vl ht
    unfold X u
    unfold Y at this
    expandInt
  have ur : X ≤ (u+2+t)*h := by
    have := Int.mul_le_mul_of_nonneg_left vr ht
    unfold X u
    unfold Y at this
    expandInt
  obtain ⟨lx,rx⟩ := squareTrap _ _ X h hh ul ur
  obtain ⟨ly,ry⟩ := squareTrap _ _ Y h hh vl vr
  have dy := Int.mul_le_mul_of_nonneg_left ly hd
  have ey := Int.mul_le_mul_of_nonneg_left ry hd
  have hp (a : Int) (h : 0 < a) : 0 < a^2 := by
    rw [Int.pow_succ,Int.pow_one]; exact Int.mul_pos h h
  have ok' : (far u (u+2+t)^2 - d*near v (v+1)^2)*C.H^2 < 4*C.K*n^2 ∧
          (d*far v (v+1)^2 - near u (u+2+t)^2)*C.H^2 < 4*C.K*n^2 := of_decide_eq_true ok
  have f := Int.mul_lt_mul_of_pos_right ok'.1 (hp h hh)
  have g := Int.mul_lt_mul_of_pos_right ok'.2 (hp h hh)
  have e : X^2-d*Y^2 = n^2*remainderForm d t x y h z := by
    unfold X Y remainderForm; expandInt
  have hh2 : 0 ≤ C.H^2 := Int.sq_nonneg _
  have low := Int.mul_le_mul_of_nonneg_right lx hh2
  have high := Int.mul_le_mul_of_nonneg_right rx hh2
  have dy' := Int.mul_le_mul_of_nonneg_right dy hh2
  have ey' := Int.mul_le_mul_of_nonneg_right ey hh2
  constructor
  · apply Int.lt_of_mul_lt_mul_left _ (Int.le_of_lt (hp n hn))
    rw [← Int.mul_assoc (n^2),← e]
    expandInt
  · apply Int.lt_of_mul_lt_mul_left _ (Int.le_of_lt (hp n hn))
    rw [← Int.mul_assoc (n^2),← e]
    expandInt

theorem cover_sound (C : Chart) (d t x y h : Int)
    (hd : 0 ≤ d) (ht : 0 ≤ t) (hh : 0 < h)
    (cert : SquareTree) (a b n : Int) (hn : 0 < n)
    (ha : a*h ≤ n*x ∧ n*x < (a+1)*h) (hb : b*h ≤ n*y ∧ n*y < (b+1)*h)
    (ok : cover C d t a b n cert = true) :
    (∃ z : Z, -(4*C.K*h^2) < remainderForm d t x y h z*C.H^2 ∧
      remainderForm d t x y h z*C.H^2 < 4*C.K*h^2) ∨ ∃ B ∈ C.boxes, loc C h (x,y) B := by
  induction cert generalizing a b n with
  | leaf i j =>
    exact .inl ⟨(i,j),fits_sound C _ _ _ _ _ _ _ _ (i,j) hd ht hn hh ha hb ok⟩
  | hole =>
    simp only [cover,Bool.and_eq_true,beq_iff_eq,List.any_eq_true,decide_eq_true_eq] at ok
    obtain ⟨rfl',B,hB,l,r,e⟩ := ok
    rw [rfl'] at ha hb
    rw [e] at hb
    have := Int.mul_le_mul_of_nonneg_right l (Int.le_of_lt hh)
    have := Int.mul_le_mul_of_nonneg_right r (Int.le_of_lt hh)
    exact .inr ⟨B,hB,by dsimp [loc]; omega⟩
  | node _ _ _ _ ll lh hl rh =>
    simp only [cover,Bool.and_eq_true] at ok
    obtain ⟨⟨⟨f,g⟩,j⟩,k⟩ := ok
    by_cases p : 2*n*x < (2*a+1)*h <;> by_cases q : 2*n*y < (2*b+1)*h
    · apply ll _ _ _ _ _ _ f <;> expandInt
    · apply lh _ _ _ _ _ _ g <;> expandInt
    · apply hl _ _ _ _ _ _ j <;> expandInt
    · apply rh _ _ _ _ _ _ k <;> expandInt


theorem normForm (e : Entry) (he : e ∈ entries) (x y w : Int) (z : Z) :
    remainderForm e.D (e.D%2:Nat) x y w z = 4*N e.D (rest (x,y) w z) := by
  have eq : (e.D:Int) = ((e.D%2:Nat):Int)^2 + (2+2)*((e.D/4:Nat):Int) := by
    simp [entries] at he
    rcases he with rfl | rfl | rfl | rfl | rfl <;> decide
  unfold remainderForm
  rw [eq,show (4:Int) = 2+2 by decide]
  dsimp only [N,binaryNorm,rest]
  expandInt

theorem locate (e : Entry) (he : e ∈ entries) (x y w : Int) (hw : 0 < w)
    (hx : 0 ≤ x ∧ x < w) (hy : 0 ≤ y ∧ y < w) (bad : ¬hit (chart e.D) e.D w (x,y)) :
    ∃ B ∈ (chart e.D).boxes, loc (chart e.D) w (x,y) B := by
  have ht := List.all_eq_true.mp checkedCover e he
  apply Or.resolve_left (cover_sound _ _ _ x y w (by omega) (by omega) hw
    (tree e.D) 0 0 1 (by decide) (by simpa) (by simpa) ht)
  rintro ⟨z,l,r⟩
  have f := normForm e he x y w z
  rw [f,Int.mul_assoc,Int.mul_assoc 4] at l r
  exact bad ⟨z,by unfold close; omega⟩

end RealKFull
