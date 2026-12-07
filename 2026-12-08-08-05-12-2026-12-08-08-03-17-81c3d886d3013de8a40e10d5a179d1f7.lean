import Std

/-!
A conditional transfer result about worst-case step bounds. All logarithms in
the integer model are binary. The published DLP algorithm, its contraction
hypothesis, and the Hasse theorem are external mathematical inputs. A classical deterministic multitape step is defined below; the DLP machine
and its proved runtime bound are not constructed here.
-/
namespace ClassicalTimeOrder

/-- Ceiling binary logarithm for p ≥ 2. -/
def bits (p : Nat) : Nat := (p - 1).log2 + 1

/-- An integer lower approximation to sqrt(log₂(log₂ b)) for b ≥ 4. -/
def denom (b : Nat) : Nat := max 1 (b.log2.log2.sqrt)

/-- Integer upper envelope; front factor 2^A and exponent coefficient C. -/
def envelope (A C b : Nat) : Nat := 2^(A + (C*b) / denom b)

/-- A consequence of Hasse's interval, rounded outwards using floor sqrt. -/
def HasseInterval (p n : Nat) : Prop :=
  p + 1 ≤ n + 2*(p.sqrt + 1) ∧ n ≤ p + 1 + 2*(p.sqrt + 1)

/-- Sufficient cutoff in field bit length, not an optimal crossover. -/
def bitCutoff (A C b₀ k r : Nat) : Nat :=
  max b₀ (max (2*(k*A+r+2)) (2^(2^((2*k*C)^2))))

/-- Sufficient cutoff in the order of the whole group. -/
def orderCutoff (A C b₀ k r : Nat) : Nat :=
  4 * 2^(max 6 (bitCutoff A C b₀ k r)) + 1

private theorem le_sqrt_of_sq_le {u v : Nat} (h : u*u ≤ v) : u ≤ v.sqrt := by
  apply Nat.le_of_not_gt
  intro hn
  have hh := Nat.mul_le_mul (show v.sqrt+1 ≤ u by omega) (show v.sqrt+1 ≤ u by omega)
  exact (Nat.not_lt_of_ge (Nat.le_trans hh h)) (Nat.lt_succ_sqrt v)

theorem denom_at_least {u b : Nat} (h : 2^(2^(u^2)) ≤ b) : u ≤ denom b := by
  have hp : 0 < 2^(2^(u^2)) := Nat.pow_pos (by decide)
  have h₁ := (Nat.le_log2 (show b ≠ 0 by omega)).2 h
  have hp' : 0 < 2^(u^2) := Nat.pow_pos (by decide)
  have h₂ := (Nat.le_log2 (show b.log2 ≠ 0 by omega)).2 h₁
  exact Nat.le_trans (le_sqrt_of_sq_le (by simpa [Nat.pow_two] using h₂))
    (Nat.le_max_right _ _)

private theorem field_lower {p n : Nat} (hp : 36 ≤ p) (hh : HasseInterval p n) :
    2^(bits p - 2) ≤ n := by
  have hs : 5 ≤ p.sqrt := le_sqrt_of_sq_le (by omega)
  have hs' := Nat.mul_le_mul_right p.sqrt hs
  have hsq := Nat.sqrt_le p
  obtain ⟨hlo, _⟩ := hh
  have hhalf : p ≤ 2*n := by omega
  have hlog := Nat.log2_self_le (show p-1 ≠ 0 by omega)
  have hb : 1 ≤ (p-1).log2 := (Nat.le_log2 (by omega)).2 (by omega)
  have hx : bits p - 2 + 1 = (p-1).log2 := by unfold bits; omega
  rw [← hx, Nat.pow_succ] at hlog
  omega

private theorem order_forces_bits {p n B : Nat} (hp : 3 < p)
    (hh : HasseInterval p n) (hn : 4 * 2^(max 6 B) + 1 ≤ n) :
    36 ≤ p ∧ B ≤ bits p := by
  have hs : p.sqrt ≤ p := by
    have h := Nat.sqrt_le p
    by_cases hz : p.sqrt = 0
    · omega
    · have h' := Nat.mul_le_mul_right p.sqrt (show 1 ≤ p.sqrt by omega)
      omega
  have hn' := hh.2
  have h36 := Nat.pow_le_pow_right (n := 2) (by decide) (Nat.le_max_left 6 B)
  have hB := Nat.pow_le_pow_right (n := 2) (by decide) (Nat.le_max_right 6 B)
  have hlow : 2^B ≤ p-1 := by omega
  have hb := (Nat.le_log2 (show p-1 ≠ 0 by omega)).2 hlow
  exact ⟨by omega, by unfold bits; omega⟩

private theorem log_mono {x y : Nat} (h : x ≤ y) : x.log2 ≤ y.log2 := by
  by_cases hx : x = 0
  · simp [hx]
  exact (Nat.le_log2 (by omega)).2 (Nat.le_trans (Nat.log2_self_le hx) h)

private theorem denom_mono {x y : Nat} (h : x ≤ y) : denom x ≤ denom y := by
  have hs : x.log2.log2.sqrt ≤ y.log2.log2.sqrt :=
    le_sqrt_of_sq_le (Nat.le_trans (Nat.sqrt_le _) (log_mono (log_mono h)))
  unfold denom
  omega

/-- Exact integer envelope written using the group order alone. -/
theorem order_envelope {p n A C t : Nat} (hp : 36 ≤ p) (hh : HasseInterval p n)
    (ht : t ≤ envelope A C (bits p)) :
    t ≤ 2^(A + C*(n.log2+2) / denom (n.log2-2)) := by
  have hlow := field_lower hp hh
  have nb : n ≠ 0 := Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) hlow)
  have hbUpper := (Nat.le_log2 nb).2 hlow
  have pp : p ≤ 2^(bits p) := by
    have h := Nat.lt_log2_self (n := p-1)
    unfold bits
    omega
  have hroot : p.sqrt ≤ p := by
    by_cases hz : p.sqrt = 0
    · omega
    · have hh' := Nat.mul_le_mul_right p.sqrt (show 1 ≤ p.sqrt by omega)
      have := Nat.sqrt_le p
      omega
  have hx := hh.2
  have hn : n ≤ 2^(bits p+2) := by
    rw [Nat.pow_add]
    omega
  have hg : n.log2 ≤ bits p+2 := by
    simpa only [Nat.log2_two_pow] using log_mono hn
  have hd := denom_mono (show n.log2-2 ≤ bits p by omega)
  have hd0 : 0 < denom (n.log2-2) :=
    Nat.lt_of_lt_of_le (by decide : 0 < 1) (Nat.le_max_left ..)
  have hfrac : C*bits p / denom (bits p) ≤ C*(n.log2+2) / denom (n.log2-2) :=
    Nat.le_trans (Nat.div_le_div_left hd hd0)
      (Nat.div_le_div_right (Nat.mul_le_mul_left _ (by omega)))
  exact Nat.le_trans ht (Nat.pow_le_pow_right (by decide) (Nat.add_le_add_left hfrac A))

/-- Finite comparison with arbitrary exponent k and arbitrarily many slack
bits r. The only time hypothesis bounds the total step count t. -/
theorem bit_comparison {p n t A C b₀ k r : Nat} (hp36 : 36 ≤ p)
    (hC : 0 < C) (hh : HasseInterval p n)
    (ht : b₀ ≤ bits p → t ≤ envelope A C (bits p))
    (hb : bitCutoff A C b₀ k r ≤ bits p) : 2^r * t^k ≤ n := by
  let b := bits p
  change bitCutoff A C b₀ k r ≤ b at hb
  have hb₀ : b₀ ≤ b := Nat.le_trans (Nat.le_max_left ..) hb
  have hb' := Nat.le_trans (Nat.le_max_right ..) hb
  have hlinear : 2*(k*A+r+2) ≤ b := Nat.le_trans (Nat.le_max_left ..) hb'
  have hlog : 2^(2^((2*k*C)^2)) ≤ b := Nat.le_trans (Nat.le_max_right ..) hb'
  have hd := denom_at_least hlog
  let e := C*b / denom b
  have hmul : e * (2*k*C) ≤ C*b := Nat.le_trans
    (Nat.mul_le_mul_left e hd) (Nat.div_mul_le_self _ _)
  have hc : C*(2*(k*e)) ≤ C*b := by
    simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using hmul
  have he := Nat.le_of_mul_le_mul_left hc hC
  have hexp : r + (A+e)*k ≤ b-2 := by
    rw [Nat.add_mul, Nat.mul_comm A k, Nat.mul_comm e k]
    omega
  calc
    2^r * t^k ≤ 2^r * (2^(A+e))^k :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (ht hb₀) _)
    _ = 2^(r+(A+e)*k) := by rw [← Nat.pow_mul, ← Nat.pow_add]
    _ ≤ 2^(b-2) := Nat.pow_le_pow_right (by decide) hexp
    _ ≤ n := field_lower hp36 hh

/-- The same inequality using only a group-order cutoff. -/
theorem finite_comparison {p n t A C b₀ k r : Nat} (hp : 3 < p)
    (hC : 0 < C) (hh : HasseInterval p n)
    (ht : b₀ ≤ bits p → t ≤ envelope A C (bits p))
    (hn : orderCutoff A C b₀ k r ≤ n) : 2^r * t^k ≤ n := by
  obtain ⟨hp36,hb⟩ := order_forces_bits hp hh hn
  exact bit_comparison hp36 hC hh ht hb

/-- The quantified integer meaning of a subpower upper bound in n. -/
def Subpower {ι : Type} (n t : ι → Nat) : Prop :=
  ∀ k : Nat, 0 < k → ∃ N : Nat, ∀ i, N ≤ n i → t i ^ k ≤ n i

/-- Integer formulation of t / sqrt(n) → 0 along n → ∞. -/
def LittleOSqrt {ι : Type} (n t : ι → Nat) : Prop :=
  ∀ d : Nat, 0 < d → ∃ N : Nat, ∀ i, N ≤ n i → (d*t i)^2 ≤ n i

/-- Uniform family conclusion. The constants do not depend on the input i. -/
theorem classical_order {ι : Type} (p n t : ι → Nat) {A C b₀ : Nat}
    (hC : 0 < C) (hp : ∀ i, 3 < p i) (hh : ∀ i, HasseInterval (p i) (n i))
    (ht : ∀ i, b₀ ≤ bits (p i) → t i ≤ envelope A C (bits (p i))) :
    Subpower n t ∧ LittleOSqrt n t := by
  constructor
  · intro k _hk
    refine ⟨orderCutoff A C b₀ k 0, fun i hi => ?_⟩
    simpa using finite_comparison (hp i) hC (hh i) (ht i) hi
  · intro d hd
    let r := d^2
    refine ⟨orderCutoff A C b₀ 2 r, fun i hi => ?_⟩
    have h := finite_comparison (hp i) hC (hh i) (ht i) hi
    have hr : d^2 ≤ 2^r := Nat.le_of_lt Nat.lt_two_pow_self
    rw [Nat.mul_pow]
    exact Nat.le_trans (Nat.mul_le_mul_right _ hr) h

/-- A two-way tape. The integers represent locations; they are semantic
addresses, not operations the program can execute. -/
structure Config (q σ h : Nat) where
  state : Fin q
  head : Fin h → Int
  tape : Fin h → Int → Fin σ

inductive Move where
  | left | stay | right

def Move.offset : Move → Int
  | .left => -1
  | .stay => 0
  | .right => 1

/-- One fixed finite transition table. In a step each tape contributes its
scanned symbol; the machine writes once there and moves at most one cell. -/
structure DTM (q σ h : Nat) where
  transition : Fin q → (Fin h → Fin σ) →
    Option (Fin q × (Fin h → Fin σ) × (Fin h → Move))

def DTM.step {q σ h : Nat} (M : DTM q σ h) (x : Config q σ h) :
    Option (Config q σ h) :=
  (M.transition x.state (fun j => x.tape j (x.head j))).map fun (q', write, move) =>
    { state := q'
      head := fun j => x.head j + (move j).offset
      tape := fun j z => if z = x.head j then write j else x.tape j z }

/-- Binary input on one tape starting at cell zero. All other cells are
blank. The alphabet contains distinguished blank, false and true symbols
0, 1 and 2. No advice tape is populated. -/
def binaryInput {q σ h : Nat} (start : Fin q) (port : Fin h) (word : List Bool) :
    Config q (σ+3) h where
  state := start
  head := fun _ => 0
  tape := fun j z =>
    if j = port ∧ 0 ≤ z then
      match word[z.toNat]? with
      | some false => ⟨1, by omega⟩
      | some true => ⟨2, by omega⟩
      | none => ⟨0, by omega⟩
    else ⟨0, by omega⟩

/-- Exactly t nonhalting transitions, followed by a halting configuration. -/
inductive HaltsIn {q σ h : Nat} (M : DTM q σ h) : Config q σ h → Nat → Prop where
  | stop {x} : M.step x = none → HaltsIn M x 0
  | next {x y t} : M.step x = some y → HaltsIn M y t → HaltsIn M x (t+1)

/-- Classical-machine corollary for a fixed machine and encoding.
The premise is its external total-time guarantee for all inputs. -/
theorem multitape_order {ι : Type} {q σ h A C b₀ : Nat} (M : DTM q (σ+3) h)
    (start : Fin q) (port : Fin h) (encode : ι → List Bool) (p n : ι → Nat) (hC : 0 < C)
    (hp : ∀ i, 3 < p i) (hh : ∀ i, HasseInterval (p i) (n i))
    (runtime : ∀ i, ∃ t, HaltsIn M (binaryInput start port (encode i)) t ∧
      (b₀ ≤ bits (p i) → t ≤ envelope A C (bits (p i)))) :
    ∃ T : ι → Nat, (∀ i, HaltsIn M (binaryInput start port (encode i)) (T i)) ∧
      Subpower n T ∧ LittleOSqrt n T := by
  let T := fun i => Classical.choose (runtime i)
  have hT (i : ι) := Classical.choose_spec (runtime i)
  exact ⟨T, fun i => (hT i).1,
    classical_order p n T hC hp hh (fun i => (hT i).2)⟩

end ClassicalTimeOrder
