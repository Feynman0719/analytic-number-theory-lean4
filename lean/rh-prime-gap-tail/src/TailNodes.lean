import TailGrid
import TailTrig
open Real
namespace PrimeTail
noncomputable section

def A : ℤ := 965239147
def B : ℤ := 1000000000
def Q : ℤ := 10000000000

def mon (k : ℕ) : ℤ := (A^2)^k * (B^2)^(216-k)

def integerSum (cs : List ℤ) (f : ℕ → ℤ) (n : ℕ) : ℤ :=
  match cs with
  | [] => 0
  | a::as => a*f n + integerSum as f (n+1)

def distIndex (j k : ℕ) := (j-k)+(k-j)

def nodeNum (j : ℕ) := integerSum primalTrig (fun k => mon (distIndex j k)+mon (j+k)) 0

def testNode (j : ℕ) : Bool :=
  if j ≤ 12 then decide (Q*(B^2+A^2)*(B^2)^216 ≤ A*B*nodeNum j)
  else decide (0 ≤ nodeNum j)

theorem mon_cast (k : ℕ) (hk : k ≤ 216) :
    (mon k : ℝ) = ((B:ℝ)^2)^216 * (primalR^2)^k := by
  have he : 216 = k+(216-k) := by omega
  unfold mon primalR A B
  push_cast
  conv_rhs => rw [he, pow_add]
  rw [div_pow,div_pow]
  field_simp
  ring

theorem integerSum_cast (cs : List ℤ) (g : ℕ → ℤ) (f : ℕ → ℝ) (d : ℝ) (n : ℕ)
    (h : ∀ i, n ≤ i → i < n+cs.length → (g i:ℝ) = d*f i) :
    (integerSum cs g n : ℝ) = d*weighted cs f n := by
  induction cs generalizing n with
  | nil => simp [integerSum,weighted]
  | cons c cs ih =>
    simp only [integerSum,weighted,Int.cast_add,Int.cast_mul]
    rw [ih (n+1) (fun i hl hu => h _ (by omega) (by simp; omega)), h n le_rfl (by simp)]
    ring

theorem node_cast (j : ℕ) (hj : j ≤ 108) :
    (nodeNum j : ℝ) = ((B:ℝ)^2)^216 * weighted primalTrig
      (fun k => (primalR^2)^distIndex j k + (primalR^2)^(j+k)) 0 := by
  apply integerSum_cast
  intro k _ hk
  have hlen : primalTrig.length = 109 := by decide
  rw [hlen] at hk
  push_cast
  rw [mon_cast _ (by unfold distIndex; omega),mon_cast _ (by omega)]
  ring
end
end PrimeTail
