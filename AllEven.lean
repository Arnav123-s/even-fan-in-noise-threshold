import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FunProp
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.LinearCombination

/-!
# Reliable computation by formulas of arbitrary even fan-in

The main theorem is Noisy.All.all_even_threshold. Start with Noisy.Tree,
Noisy.prob, Noisy.fault_law, Noisy.uniform, Noisy.bounded, Noisy.All.Root.
Every node has a separate fault. A leaf is an exact variable or a constant.

The upper bound compares a gate with a count threshold in two stages.
First enlarge the velocities to 4p(1-p) after clamping. Then show the
near-maximal relaxed cutoff stays optimal at the true velocities. Only
the two central cutoffs can reach the bound. Their analysis is uniform in
the arity. The scalar polynomial inequalities below are sums of nonnegative
terms verified by algebra. There is no enumeration of Boolean functions.

This standalone proof needs no earlier project theorem. Some general
probability, calculus and formula arguments were adapted from an earlier
four-input proof and the separate six-input proof. See NOTICE.
-/

/-! ## 1. Channel and calculus -/
section Part1
noncomputable section
namespace Noisy
open Set
def flip (r x : ℝ) := 1/2 + r * (x-1/2)
def noise (r : ℝ) := (1-r)/2
def InUnit (x : ℝ) := 0 ≤ x ∧ x ≤ 1
lemma compare_der {f g df dg : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ∀ x ∈ Icc a b, HasDerivAt f (df x) x)
    (hg : ∀ x ∈ Icc a b, HasDerivAt g (dg x) x)
    (ha : f a ≤ g a) (hle : ∀ x ∈ Icc a b, df x ≤ dg x) : f b ≤ g b :=
  image_le_of_deriv_right_le_deriv_boundary
    (fun x hx => (hf x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hf x (Ico_subset_Icc_self hx)).hasDerivWithinAt)
    ha (fun x hx => (hg x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hg x (Ico_subset_Icc_self hx)).hasDerivWithinAt)
    (fun x hx => hle x (Ico_subset_Icc_self hx)) (right_mem_Icc.mpr hab)

lemma incr {f df : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ∀ x ∈ Icc a b, HasDerivAt f (df x) x)
    (hle : ∀ x ∈ Icc a b, 0 ≤ df x) : f a ≤ f b :=
  compare_der (f := fun _ => f a) (df := fun _ => 0) hab
    (fun x _ => hasDerivAt_const x _) hf le_rfl hle

end Noisy
end
end Part1

/-! ## 2. Product measure and directional derivative -/
section Part2
noncomputable section
open Set
namespace Noisy

/- Probability and directional derivative, including deterministic arguments. -/
abbrev Word (n : ℕ) := Fin n → Bool
abbrev Rule (n : ℕ) := Word n → Bool
abbrev VectorR (n : ℕ) := Fin n → ℝ

variable {n : ℕ}
def mass (x : ℝ) (b : Bool) := if b then x else 1-x
def mu (x : VectorR n) (b : Word n) := ∏ i, mass (x i) (b i)
def row (f : Rule n) (x : VectorR n) (b : Word n) := if f b then mu x b else 0
def avg (f : Rule n) (x : VectorR n) := ∑ b, row f x b
def sgn (b : Bool) : ℝ := if b then 1 else -1
def rowD (x d : VectorR n) (b : Word n) :=
  ∑ i, (∏ j ∈ Finset.univ.erase i, mass (x j) (b j)) * (sgn (b i)*d i)
def vel (f : Rule n) (x d : VectorR n) := ∑ b, if f b then rowD x d b else 0
def count (b : Word n) := ∑ i, (b i).toNat
def cut (n j : ℕ) : Rule n := fun b => decide (j ≤ count b)
def dual (f : Rule n) : Rule n := fun b => !(f (fun i => !(b i)))
def ray (x d : VectorR n) (t : ℝ) : VectorR n := fun i => x i + t*d i

lemma mu_sum (x : VectorR n) : ∑ b, mu x b = 1 := by
  have h (i : Fin n) : ∑ b : Bool, mass (x i) b = 1 := by
    rw [Fintype.sum_bool];simp [mass]
  unfold mu
  rw [← Fintype.prod_sum (κ := fun _ : Fin n => Bool) (fun i b => mass (x i) b)]
  simp only [h,Finset.prod_const_one]

lemma mu_pos {x : VectorR n} (hx : ∀ i, InUnit (x i)) (b : Word n) : 0 ≤ mu x b := by
  apply Finset.prod_nonneg
  intro i _
  obtain ⟨l,h⟩ := hx i
  unfold mass
  split <;> linarith

lemma avg_unit {x : VectorR n} (f : Rule n) (hx : ∀ i, InUnit (x i)) : InUnit (avg f x) := by
  constructor
  · exact Finset.sum_nonneg fun b _ => by unfold row;split;exact mu_pos hx b;exact le_rfl
  · rw [← mu_sum x]
    exact Finset.sum_le_sum fun b _ => by unfold row;split;exact le_rfl;exact mu_pos hx b

lemma der_mass {z : ℝ → ℝ} {d t : ℝ} (b : Bool) (h : HasDerivAt z d t) :
    HasDerivAt (fun s => mass (z s) b) (sgn b*d) t := by
  cases b
  · simpa [mass,sgn] using h.const_sub (1:ℝ)
  · simpa [mass,sgn] using h

lemma der_avg (f : Rule n) {z : Fin n → ℝ → ℝ} {d : VectorR n} {t : ℝ}
    (hd : ∀ i, HasDerivAt (z i) (d i) t) :
    HasDerivAt (fun s => avg f (fun i => z i s)) (vel f (fun i => z i t) d) t := by
  apply HasDerivAt.sum (A := fun b s => row f (fun i => z i s) b)
  intro b _
  unfold row
  cases f b
  · simp [hasDerivAt_const]
  · simpa only [mu,rowD,smul_eq_mul,if_true] using
      (HasDerivAt.finset_prod (u := Finset.univ) (f := fun i s => mass (z i s) (b i))
        (f' := fun i => sgn (b i)*d i) fun i _ => der_mass (b i) (hd i))

lemma der_ray (f : Rule n) (x d : VectorR n) :
    HasDerivAt (fun s => avg f (ray x d s)) (vel f x d) 0 := by
  have hh (i : Fin n) : HasDerivAt (fun t : ℝ => x i + t*d i) (d i) 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).mul_const (d i)).const_add (x i))
  simpa [ray] using der_avg f hh

lemma cont_avg (f : Rule n) : Continuous (avg f) := by
  unfold avg row mu mass
  apply continuous_finset_sum
  intro b _
  split
  · apply continuous_finset_prod
    intro i _
    split <;> fun_prop
  · fun_prop

lemma cont_vel (f : Rule n) : Continuous (fun q : VectorR n × VectorR n => vel f q.1 q.2) := by
  unfold vel rowD mass
  apply continuous_finset_sum
  intro b _
  split
  · apply continuous_finset_sum
    intro i _
    apply Continuous.mul
    · apply continuous_finset_prod
      intro j _
      split <;> fun_prop
    · fun_prop
  · fun_prop

lemma mu_cons (p : ℝ) (x : VectorR n) (a : Bool) (b : Word n) :
    mu (Fin.cons p x) (Fin.cons a b) = mass p a * mu x b := by
  simp [mu,Fin.prod_univ_succ]

lemma count_cons (a : Bool) (b : Word n) :
    count (Fin.cons a b) = a.toNat + count b := by
  simp [count,Fin.sum_univ_succ]

def child (f : Rule (n+1)) (a : Bool) : Rule n := fun b => f (Fin.cons a b)

lemma avg_cons (f : Rule (n+1)) (p : ℝ) (x : VectorR n) :
    avg f (Fin.cons p x) = p*avg (child f true) x + (1-p)*avg (child f false) x := by
  unfold avg
  rw [← Equiv.sum_comp (Fin.consEquiv fun _ : Fin (n+1) => Bool),
    Fintype.sum_prod_type,Fintype.sum_bool]
  simp only [Finset.mul_sum,row,child,Fin.consEquiv,Equiv.coe_fn_mk,mu_cons,
    mul_ite,mul_zero]
  simp [mass]

lemma ray_cons (p u : ℝ) (x d : VectorR n) (s : ℝ) :
    ray (Fin.cons p x) (Fin.cons u d) s = Fin.cons (p+s*u) (ray x d s) := by
  funext i
  cases i using Fin.cases <;> simp [ray]

lemma vel_cons (f : Rule (n+1)) (p u : ℝ) (x d : VectorR n) :
    vel f (Fin.cons p x) (Fin.cons u d) =
      u*(avg (child f true) x-avg (child f false) x) +
      p*vel (child f true) x d + (1-p)*vel (child f false) x d := by
  have h := der_ray f (Fin.cons p x) (Fin.cons u d)
  simp only [ray_cons,avg_cons] at h
  have t : HasDerivAt (fun s : ℝ => p+s*u) u 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).mul_const u).const_add p)
  have e := h.unique ((t.mul (der_ray (child f true) x d)).add
    ((t.const_sub 1).mul (der_ray (child f false) x d)))
  simp only [show ray x d 0 = x by ext i;simp [ray],zero_mul,add_zero] at e
  linarith

lemma avg_perm (σ : Equiv.Perm (Fin n)) (f : Rule n) (x : VectorR n) :
    avg (fun b => f (b ∘ σ.symm)) (x ∘ σ) = avg f x := by
  let e : Word n ≃ Word n := ⟨fun b => b ∘ σ,fun b => b ∘ σ.symm,
    by intro b;funext i;simp,by intro b;funext i;simp⟩
  unfold avg
  rw [← Equiv.sum_comp e]
  apply Finset.sum_congr rfl
  intro b _
  have e1 : e b ∘ σ.symm = b := by funext i;simp [e]
  have e2 : mu (x ∘ σ) (e b) = mu x b := Equiv.prod_comp σ (fun i => mass (x i) (b i))
  simp only [row,e1,e2]

lemma vel_perm (σ : Equiv.Perm (Fin n)) (f : Rule n) (x d : VectorR n) :
    vel (fun b => f (b ∘ σ.symm)) (x ∘ σ) (d ∘ σ) = vel f x d := by
  have h := der_ray (fun b => f (b ∘ σ.symm)) (x ∘ σ) (d ∘ σ)
  rw [show (fun s => avg (fun b => f (b ∘ σ.symm)) (ray (x ∘ σ) (d ∘ σ) s)) =
    (fun s => avg f (ray x d s)) by funext s;exact avg_perm σ f (ray x d s)] at h
  exact h.unique (der_ray f x d)

lemma cut_perm (σ : Equiv.Perm (Fin n)) (j : ℕ) :
    (fun b => cut n j (b ∘ σ)) = cut n j := by
  funext b
  have h : count (b ∘ σ) = count b := Equiv.sum_comp σ (fun i => (b i).toNat)
  simp [cut,h]

lemma avg_dual (f : Rule n) (x : VectorR n) :
    avg (dual f) x = 1-avg f (fun i => 1-x i) := by
  let e : Word n ≃ Word n := ⟨fun b i => !(b i),fun b i => !(b i),
    by intro b;funext i;simp,by intro b;funext i;simp⟩
  unfold avg
  let y : VectorR n := fun i => 1-x i
  change _ = 1-∑ b, row f y b
  rw [← mu_sum y,← Finset.sum_sub_distrib,← Equiv.sum_comp e]
  apply Finset.sum_congr rfl
  intro b _
  have he : mu x (e b) = mu (fun i => 1-x i) b := by
    apply Finset.prod_congr rfl
    intro i _
    change mass (x i) (!(b i)) = mass (1-x i) (b i)
    cases b i <;> simp [mass]
  have hb : dual f (e b) = !(f b) := by simp [dual,e]
  cases hh : f b <;> simp [row,hb,hh,he,y]
end Noisy
end
end Part2

/-! ## 3. Threshold support -/
section Part3
noncomputable section
namespace Noisy
open Set
variable {n : ℕ}
def common (c : ℝ) (x : VectorR n) : VectorR n := fun i => c*x i*(1-x i)
def center (x : VectorR n) : ℝ := ∑ i, x i
def moment (f : Rule n) (x : VectorR n) := ∑ b, row f x b * count b
lemma count_le (b : Word n) : count b ≤ n := by
  have h (i : Fin n) : (b i).toNat ≤ 1 := by cases b i <;> decide
  simpa [count] using Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)

lemma common_row (x : VectorR n) (b : Word n) (c : ℝ) :
    rowD x (common c x) b = mu x b * (c*((count b:ℝ)-center x)) := by
  unfold count center rowD
  rw [Nat.cast_sum,← Finset.sum_sub_distrib,Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have h : mu x b = (∏ j ∈ Finset.univ.erase i, mass (x j) (b j)) * mass (x i) (b i) :=
    (Finset.prod_erase_mul _ _ (Finset.mem_univ i)).symm
  rw [h]
  cases b i <;> simp [common,sgn,mass] <;> ring

lemma common_vel (f : Rule n) (x : VectorR n) (c : ℝ) :
    vel f x (common c x) = c * (moment f x - center x * avg f x) := by
  unfold vel avg moment
  rw [Finset.mul_sum,← Finset.sum_sub_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  cases h : f b <;> simp [h,row,common_row]
  ring

lemma locate (n : ℕ) (z : ℝ) : ∃ j : ℕ, j ≤ n+1 ∧
    (∀ k : ℕ, k ≤ n → j ≤ k → z ≤ (k:ℝ)) ∧
    (∀ k : ℕ, k < j → (k:ℝ) ≤ z) := by
  classical
  have h : ∃ j : ℕ, j = n+1 ∨ z ≤ (j:ℝ) := ⟨n+1,Or.inl rfl⟩
  refine ⟨Nat.find h,Nat.find_min' h (Or.inl rfl),?_,?_⟩
  · intro k kn jk
    rcases Nat.find_spec h with e|e
    · omega
    · exact e.trans (Nat.cast_le.mpr jk)
  · intro k kj
    exact le_of_not_gt fun lt => Nat.find_min h kj (Or.inr lt.le)

end Noisy
end
end Part3

/-! ## 4. Trees -/
section Part4
noncomputable section
namespace Noisy
/- Same independent occurrence semantics as the earlier formula model,
now for arbitrary arity. -/
abbrev Asn (ι : Type) := ι → Bool
def bit (b : Bool) : ℝ := if b then 1 else 0
def channel {k : ℕ} (r : ℝ) (f : Rule k) (x : VectorR k) := flip r (avg f x)
def only {ι : Type} (j : ι) (a b : Asn ι) := ∀ i, i ≠ j → a i = b i
def relevant {ι : Type} (f : Asn ι → Bool) (j : ι) :=
  ∃ a b, only j a b ∧ f a ≠ f b
def separated {ι : Type} (f : Asn ι → Bool) (p : Asn ι → ℝ) (Δ : ℝ) :=
  ∀ a b, f a ≠ f b → Δ ≤ |p b - p a|
/-- A leaf is a variable or a deterministic constant. A node uses a channel
correlation r and an arbitrary k-bit truth table. Padding is by ignored inputs. -/
inductive Tree (k : ℕ) (ι : Type) where
| var (i : ι)
| const (b : Bool)
| node (r : ℝ) (f : Rule k) (xs : Fin k → Tree k ι)

variable {k : ℕ} {ι : Type}
def prob (a : Asn ι) : Tree k ι → ℝ
| .var i => bit (a i)
| .const b => bit b
| .node r f xs => channel r f (fun i => prob a (xs i))

def respects (P : ℝ → Prop) : Tree k ι → Prop
| .var _ | .const _ => True
| .node r _ xs => P r ∧ ∀ i, respects P (xs i)

def view (a : Asn ι) : Tree k ι → Bool → Bool
| .var i => fun _ => a i
| .const b => fun _ => b
| .node _ _ _ => id
def innerP (a : Asn ι) : Tree k ι → ℝ
| .var _ | .const _ => 1/2
| .node r f xs => prob a (.node r f xs)
def direct (t : Tree k ι) : Finset ι :=
  match t with
  | .var i => {i}
  | _ => ∅

lemma one_mass (a : Asn ι) (t : Tree k ι) (b : Bool) :
    mass (prob a t) b = ∑ z : Bool, if view a t z = b then mass (innerP a t) z else 0 := by
  rw [Fintype.sum_bool]
  cases t with
  | var i => cases h : a i <;> cases b <;> norm_num [prob,view,innerP,mass,bit,h]
  | const c => cases c <;> cases b <;> norm_num [prob,view,innerP,mass,bit]
  | node r f xs => cases b <;> simp [view,innerP,mass]

def feed (a : Asn ι) (xs : Fin k → Tree k ι) (z : Word k) : Word k := fun i => view a (xs i) (z i)
lemma push (a : Asn ι) (xs : Fin k → Tree k ι) (b : Word k) :
    mu (fun i => prob a (xs i)) b =
      ∑ z : Word k, if feed a xs z = b then mu (fun i => innerP a (xs i)) z else 0 := by
  classical
  unfold mu
  simp only [one_mass]
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro z _
  split
  · rename_i h
    exact Finset.prod_congr rfl fun i _ => if_pos (congrFun h i)
  · rename_i h
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    exact if_neg hi

lemma clamp (a : Asn ι) (f : Rule k) (xs : Fin k → Tree k ι) :
    avg f (fun i => prob a (xs i)) = avg (f ∘ feed a xs) (fun i => innerP a (xs i)) := by
  classical
  unfold avg row
  simp only [push]
  trans ∑ b, ∑ z, if f b then (if feed a xs z = b then mu (fun i => innerP a (xs i)) z else 0) else 0
  · apply Finset.sum_congr rfl
    intro b _
    cases f b <;> simp
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z _
  rw [Finset.sum_eq_single (feed a xs z)]
  · simp
  · intro b _ hb; simp [Ne.symm hb]
  · simp
end Noisy
end
end Part4

/-! ## 5. Occurrence faults -/
section Part5
/- Each occurrence has its own component in a finite product of flip assignments.
There is no distribution on the input variables. They are fixed throughout. -/
noncomputable section
namespace Noisy
variable {k : ℕ} {ι : Type}
def World : Tree k ι → Type
| .var _ => Unit
| .const _ => Unit
| .node _ _ xs => Bool × ((i : Fin k) → World (xs i))

instance worldFinite : (t : Tree k ι) → Fintype (World t)
| .var _ => inferInstanceAs (Fintype Unit)
| .const _ => inferInstanceAs (Fintype Unit)
| .node _ _ xs =>
  letI : ∀ i, Fintype (World (xs i)) := fun i => worldFinite (xs i)
  inferInstanceAs (Fintype (Bool × ((i : Fin k) → World (xs i))))

def observe (a : Asn ι) : (t : Tree k ι) → World t → Bool
| .var i, _ => a i
| .const b, _ => b
| .node _ f xs, z => xor (f (fun i => observe a (xs i) (z.2 i))) z.1

def weight : (t : Tree k ι) → World t → ℝ
| .var _, _ => 1
| .const _, _ => 1
| .node r _ xs, z => mass ((1-r)/2) z.1 * ∏ i, weight (xs i) (z.2 i)

section
variable {Ω : Fin k → Type} [∀ i, Fintype (Ω i)]
variable (g : (i : Fin k) → Ω i → Bool) (m : (i : Fin k) → Ω i → ℝ)
def seen (w : ∀ i, Ω i) : Word k := fun i => g i (w i)
def joint (w : ∀ i, Ω i) := ∏ i, m i (w i)
variable {x : VectorR k}
lemma joint_law (h : ∀ i b, (∑ w, if g i w = b then m i w else 0) = mass (x i) b)
    (b : Word k) : mu x b = ∑ w, if seen g w = b then joint m w else 0 := by
  unfold mu
  simp only [← h]
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro w _
  split
  · rename_i e
    exact Finset.prod_congr rfl fun i _ => if_pos (congrFun e i)
  · rename_i e
    obtain ⟨i,ne⟩ := Function.ne_iff.mp e
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg ne)

lemma gate_law (r : ℝ) (f : Rule k)
    (h : ∀ i b, (∑ w, if g i w = b then m i w else 0) = mass (x i) b) (q : Bool) :
    (∑ w : Bool × ((i : Fin k) → Ω i), if xor (f (seen g w.2)) w.1 = q then
        mass ((1-r)/2) w.1 * joint m w.2 else 0) = mass (channel r f x) q := by
  let C (b : Word k) := ∑ z : Bool, if xor (f b) z = q then mass ((1-r)/2) z else 0
  rw [Fintype.sum_prod_type,Finset.sum_comm]
  trans ∑ w, C (seen g w) * joint m w
  · apply Finset.sum_congr rfl
    intro w _
    unfold C
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro z _
    split <;> simp
  trans ∑ b, C b * mu x b
  · simp only [joint_law g m h,Finset.mul_sum,mul_ite,mul_zero]
    rw [Finset.sum_comm (s := (Finset.univ : Finset (Word k)))]
    apply Finset.sum_congr rfl
    intro w _
    rw [Finset.sum_eq_single (seen g w)]
    · simp
    · intro b _ ne;exact if_neg (Ne.symm ne)
    · simp
  have line (b : Word k) : C b * mu x b =
      (if q then (1-r)/2 else (1+r)/2)*mu x b + (if q then r else -r)*row f x b := by
    cases e : f b <;> cases q <;> simp [C,e,Fintype.sum_bool,mass,row] <;> ring_nf
    simp
  simp only [line,Finset.sum_add_distrib,← Finset.mul_sum,mu_sum]
  cases q <;> simp [mass,channel,flip,avg] <;> ring
end

theorem fault_law (a : Asn ι) (t : Tree k ι) (q : Bool) :
    (∑ w : World t, if observe a t w = q then weight t w else 0) = mass (prob a t) q := by
  induction t generalizing q with
  | var i =>
    change (∑ _ : Unit, if a i = q then (1:ℝ) else 0) = mass (bit (a i)) q
    cases ha : a i <;> cases q <;> simp [mass,bit,ha]
  | const b =>
    change (∑ _ : Unit, if b = q then (1:ℝ) else 0) = mass (bit b) q
    cases b <;> cases q <;> simp [mass,bit]
  | node r f xs ih =>
    exact gate_law (Ω := fun i => World (xs i)) (fun i => observe a (xs i))
      (fun i => weight (xs i)) r f ih q

theorem normalized (t : Tree k ι) : ∑ w : World t, weight t w = 1 := by
  let a : Asn ι := fun _ => false
  have e (w : World t) : weight t w =
      (if observe a t w = false then weight t w else 0) +
      (if observe a t w = true then weight t w else 0) := by
    cases observe a t w <;> simp
  calc
    _ = ∑ w : World t, ((if observe a t w = false then weight t w else 0) +
          (if observe a t w = true then weight t w else 0)) := Finset.sum_congr rfl (fun w _ => e w)
    _ = 1 := by rw [Finset.sum_add_distrib,fault_law,fault_law];simp [mass]

theorem weights_nonneg (t : Tree k ι) (ht : respects (fun r => -1 ≤ r ∧ r ≤ 1) t)
    (w : World t) : 0 ≤ weight t w := by
  induction t with
  | var _ | const _ => exact zero_le_one
  | node r f xs ih =>
    apply mul_nonneg
    · obtain ⟨l,h⟩ := ht.1
      change 0 ≤ mass ((1-r)/2) w.1
      cases w.1 <;> simp [mass] <;> linarith
    · exact Finset.prod_nonneg (fun i _ => ih i (ht.2 i) _)
end Noisy
end
end Part5

/-! ## 6. Reliability and separation -/
section Part6
noncomputable section
namespace Noisy
open Set
variable {ι : Type}
lemma prob_unit {k : ℕ} (a : Asn ι) (t : Tree k ι)
    (ht : respects (fun r => 0 ≤ r ∧ r ≤ 1) t) : InUnit (prob a t) := by
  induction t with
  | var i => cases h : a i <;> norm_num [prob,bit,InUnit,h]
  | const d => cases d <;> norm_num [prob,bit,InUnit]
  | node r f xs ih =>
    obtain ⟨l,h⟩ := avg_unit f (fun i => ih i (ht.2 i))
    obtain ⟨rl,rh⟩ := ht.1
    unfold prob channel flip
    exact ⟨by nlinarith,by nlinarith⟩

def uniform (k : ℕ) (e : ℝ) :=
  ∃ η : ℝ, 0 < η ∧ ∀ (ι : Type) [Finite ι] (f : Asn ι → Bool),
    ∃ t : Tree k ι, respects (· = 1-2*e) t ∧
      ∀ a, if f a then 1/2+η < prob a t else prob a t < 1/2-η

def bounded (k : ℕ) (b : ℝ) :=
  ∀ Δ : ℝ, 0 < Δ → ∃ N : ℕ, ∀ (ι : Type) (t : Tree k ι) (f : Asn ι → Bool),
    respects (fun r => 0 ≤ r ∧ r ≤ 1-2*b) t →
    separated f (fun a => prob a t) Δ →
    ∃ s : Finset ι, s.card ≤ N ∧ ∀ j, relevant f j → j ∈ s

lemma mono_respects {k : ℕ} {P Q : ℝ → Prop} (h : ∀ r, P r → Q r)
    (t : Tree k ι) (ht : respects P t) : respects Q t := by
  induction t with
  | var _ | const _ => trivial
  | node r _ _ ih => exact ⟨h r ht.1,fun i => ih i (ht.2 i)⟩

theorem upper_excludes {k : ℕ} {b e : ℝ} (hb : bounded k b) (he : e ≤ 1/2) (le : b ≤ e) :
    ¬ uniform k e := by
  rintro ⟨η,pos,all⟩
  obtain ⟨N,hN⟩ := hb η pos
  let f : Asn (Fin (N+1)) → Bool := fun a => decide (∀ j, a j = true)
  obtain ⟨t,ht,hf⟩ := all (Fin (N+1)) f
  have ht' : respects (fun r => 0 ≤ r ∧ r ≤ 1-2*b) t := by
    apply mono_respects _ t ht
    intro r hr
    change r = 1-2*e at hr
    constructor <;> linarith
  have sep : separated f (fun a => prob a t) η := by
    intro a d ne
    have h1 := hf a
    have h2 := hf d
    rw [le_abs]
    cases ha : f a <;> cases hd : f d <;> simp [ha,hd] at ne h1 h2
    · left;linarith
    · right;linarith
  obtain ⟨s,sz,sub⟩ := hN _ t f ht' sep
  have every : Finset.univ ⊆ s := by
    intro j _
    apply sub
    refine ⟨fun _ => true,fun i => decide (i ≠ j),?_,?_⟩
    · intro i ne;simp [ne]
    · simp [f]
  have h := (Finset.card_le_card every).trans sz
  simp at h

end Noisy
end
end Part6

/-! ## 7. BCside00 -/
section Part7
noncomputable section
namespace Noisy.All.Bern

set_option maxHeartbeats 4000000 in
private lemma side00_0 (h x : ℝ) (hp : 0 ≤ h) (hq : h ≤ 1/4)
    (lp : 0 ≤ x) (up : x ≤ 1/4) :
    0 ≤ 4*(1+3*h/2)*(3/8-h/10000-(2*x*(1-x)+h*(2*x^4-4*x^3))-(4*x-1)*(x-1/2))+(4*x-1)^2 := by
  have qx := sub_nonneg.mpr up
  have qh := sub_nonneg.mpr hq
  have e : 4*(1+3*h/2)*(3/8-h/10000-(2*x*(1-x)+h*(2*x^4-4*x^3))-(4*x-1)*(x-1/2))+(4*x-1)^2 =
      (
        (1/4-h)^2*(2048*(1/4-x)^4 + 4096*x*(1/4-x)^3 + 2048*x^2*(1/4-x)^2) +
        h*(1/4-h)*(2079744/625*(1/4-x)^4 + 4158976/625*x*(1/4-x)^3 + 2078464/625*x^2*(1/4-x)^2 + 158976/625*x^3*(1/4-x) + 139744/625*x^4) +
        h^2*(799648/625*(1/4-x)^4 + 1598592/625*x*(1/4-x)^3 + 797888/625*x^2*(1/4-x)^2 + 218592/625*x^3*(1/4-x) + 192148/625*x^4)) := by ring
  rw [e]
  positivity

set_option maxHeartbeats 4000000 in
private lemma side00_1 (h x : ℝ) (hp : 0 ≤ h) (hq : h ≤ 1/4)
    (lp : 1/4 ≤ x) (up : x ≤ 1/2) :
    0 ≤ 4*(1+3*h/2)*(3/8-h/10000-(2*x*(1-x)+h*(2*x^4-4*x^3))-(4*x-1)*(x-1/2))+(4*x-1)^2 := by
  have qx := sub_nonneg.mpr up
  have qh := sub_nonneg.mpr hq
  have ql := sub_nonneg.mpr lp
  have e : 4*(1+3*h/2)*(3/8-h/10000-(2*x*(1-x)+h*(2*x^4-4*x^3))-(4*x-1)*(x-1/2))+(4*x-1)^2 =
      (
        (1/4-h)^2*(2048*(x-1/4)^2*(1/2-x)^2 + 4096*(x-1/4)^3*(1/2-x) + 2048*(x-1/4)^4) +
        h*(1/4-h)*(139744/625*(1/2-x)^4 + 958976/625*(x-1/4)*(1/2-x)^3 + 4478464/625*(x-1/4)^2*(1/2-x)^2 + 6718976/625*(x-1/4)^3*(1/2-x) + 3039744/625*(x-1/4)^4) +
        h^2*(192148/625*(1/2-x)^4 + 1318592/625*(x-1/4)*(1/2-x)^3 + 4097888/625*(x-1/4)^2*(1/2-x)^2 + 5118592/625*(x-1/4)^3*(1/2-x) + 2119648/625*(x-1/4)^4)) := by ring
  rw [e]
  positivity

set_option maxHeartbeats 4000000 in
private lemma side00_2 (h x : ℝ) (hp : 0 ≤ h) (hq : h ≤ 1/4)
    (lp : 1/2 ≤ x) (up : x ≤ 1) :
    0 ≤ 4*(1+3*h/2)*(3/8-h/10000-(2*x*(1-x)+h*(2*x^4-4*x^3))-(4*x-1)*(x-1/2))+(4*x-1)^2 := by
  have qx := sub_nonneg.mpr up
  have qh := sub_nonneg.mpr hq
  have ql := sub_nonneg.mpr lp
  have e : 4*(1+3*h/2)*(3/8-h/10000-(2*x*(1-x)+h*(2*x^4-4*x^3))-(4*x-1)*(x-1/2))+(4*x-1)^2 =
      (
        (1/4-h)^2*(128*(1-x)^4 + 1024*(x-1/2)*(1-x)^3 + 2816*(x-1/2)^2*(1-x)^2 + 3072*(x-1/2)^3*(1-x) + 1152*(x-1/2)^4) +
        h*(1/4-h)*(189984/625*(1-x)^4 + 1439936/625*(x-1/2)*(1-x)^3 + 3819904/625*(x-1/2)^2*(1-x)^2 + 4079936/625*(x-1/2)^3*(1-x) + 1489984/625*(x-1/2)^4) +
        h^2*(132478/625*(1-x)^4 + 949912/625*(x-1/2)*(1-x)^3 + 2419868/625*(x-1/2)^2*(1-x)^2 + 2519912/625*(x-1/2)^3*(1-x) + 889978/625*(x-1/2)^4)) := by ring
  rw [e]
  positivity

theorem side00 (h x : ℝ) (hp : 0 ≤ h) (hq : h ≤ 1/4)
    (lp : 0 ≤ x) (up : x ≤ 1) :
    0 ≤ 4*(1+3*h/2)*(3/8-h/10000-(2*x*(1-x)+h*(2*x^4-4*x^3))-(4*x-1)*(x-1/2))+(4*x-1)^2 := by
  rcases le_total x (1/4) with u|l0
  · exact side00_0 h x hp hq lp u
  clear lp
  have lp := l0
  rcases le_total x (1/2) with u|l1
  · exact side00_1 h x hp hq lp u
  clear lp
  have lp := l1
  exact side00_2 h x hp hq lp up

end Noisy.All.Bern
end
end Part7

/-! ## 8. BCside01 -/
section Part8
noncomputable section
namespace Noisy.All.Bern

set_option maxHeartbeats 4000000 in
private lemma side01_0 (h x : ℝ) (hp : 0 ≤ h) (hq : h ≤ 1/4)
    (lp : 0 ≤ x) (up : x ≤ 1/4) :
    0 ≤ 4*(1+3*h/2)*(3/8-h/10000-(2*x*(1-x)+h*(2*x^4-4*x^3))-(4*x-1)*(x-1/2+h*x^2))+(4*x-1)^2 := by
  have qx := sub_nonneg.mpr up
  have qh := sub_nonneg.mpr hq
  have e : 4*(1+3*h/2)*(3/8-h/10000-(2*x*(1-x)+h*(2*x^4-4*x^3))-(4*x-1)*(x-1/2+h*x^2))+(4*x-1)^2 =
      (
        (1/4-h)^2*(2048*(1/4-x)^4 + 4096*x*(1/4-x)^3 + 2048*x^2*(1/4-x)^2) +
        h*(1/4-h)*(2079744/625*(1/4-x)^4 + 4158976/625*x*(1/4-x)^3 + 2238464/625*x^2*(1/4-x)^2 + 318976/625*x^3*(1/4-x) + 139744/625*x^4) +
        h^2*(799648/625*(1/4-x)^4 + 1598592/625*x*(1/4-x)^3 + 1017888/625*x^2*(1/4-x)^2 + 438592/625*x^3*(1/4-x) + 192148/625*x^4)) := by ring
  rw [e]
  positivity

set_option maxHeartbeats 4000000 in
private lemma side01_1 (h x : ℝ) (hp : 0 ≤ h) (hq : h ≤ 1/4)
    (lp : 1/4 ≤ x) (up : x ≤ 1/2) :
    0 ≤ 4*(1+3*h/2)*(3/8-h/10000-(2*x*(1-x)+h*(2*x^4-4*x^3))-(4*x-1)*(x-1/2+h*x^2))+(4*x-1)^2 := by
  have qx := sub_nonneg.mpr up
  have qh := sub_nonneg.mpr hq
  have ql := sub_nonneg.mpr lp
  have e : 4*(1+3*h/2)*(3/8-h/10000-(2*x*(1-x)+h*(2*x^4-4*x^3))-(4*x-1)*(x-1/2+h*x^2))+(4*x-1)^2 =
      (
        (1/4-h)^2*(2048*(x-1/4)^2*(1/2-x)^2 + 4096*(x-1/4)^3*(1/2-x) + 2048*(x-1/4)^4) +
        h*(1/4-h)*(139744/625*(1/2-x)^4 + 798976/625*(x-1/4)*(1/2-x)^3 + 3678464/625*(x-1/4)^2*(1/2-x)^2 + 5438976/625*(x-1/4)^3*(1/2-x) + 2399744/625*(x-1/4)^4) +
        h^2*(192148/625*(1/2-x)^4 + 1098592/625*(x-1/4)*(1/2-x)^3 + 2997888/625*(x-1/4)^2*(1/2-x)^2 + 3358592/625*(x-1/4)^3*(1/2-x) + 1239648/625*(x-1/4)^4)) := by ring
  rw [e]
  positivity

set_option maxHeartbeats 4000000 in
private lemma side01_2 (h x : ℝ) (hp : 0 ≤ h) (hq : h ≤ 1/4)
    (lp : 1/2 ≤ x) (up : x ≤ 1) :
    0 ≤ 4*(1+3*h/2)*(3/8-h/10000-(2*x*(1-x)+h*(2*x^4-4*x^3))-(4*x-1)*(x-1/2+h*x^2))+(4*x-1)^2 := by
  have qx := sub_nonneg.mpr up
  have qh := sub_nonneg.mpr hq
  have ql := sub_nonneg.mpr lp
  have e : 4*(1+3*h/2)*(3/8-h/10000-(2*x*(1-x)+h*(2*x^4-4*x^3))-(4*x-1)*(x-1/2+h*x^2))+(4*x-1)^2 =
      (
        (1/4-h)^2*(128*(1-x)^4 + 1024*(x-1/2)*(1-x)^3 + 2816*(x-1/2)^2*(1-x)^2 + 3072*(x-1/2)^3*(1-x) + 1152*(x-1/2)^4) +
        h*(1/4-h)*(149984/625*(1-x)^4 + 1119936/625*(x-1/2)*(1-x)^3 + 2899904/625*(x-1/2)^2*(1-x)^2 + 2959936/625*(x-1/2)^3*(1-x) + 1009984/625*(x-1/2)^4) +
        h^2*(77478/625*(1-x)^4 + 509912/625*(x-1/2)*(1-x)^3 + 1154868/625*(x-1/2)^2*(1-x)^2 + 979912/625*(x-1/2)^3*(1-x) + 229978/625*(x-1/2)^4)) := by ring
  rw [e]
  positivity

theorem side01 (h x : ℝ) (hp : 0 ≤ h) (hq : h ≤ 1/4)
    (lp : 0 ≤ x) (up : x ≤ 1) :
    0 ≤ 4*(1+3*h/2)*(3/8-h/10000-(2*x*(1-x)+h*(2*x^4-4*x^3))-(4*x-1)*(x-1/2+h*x^2))+(4*x-1)^2 := by
  rcases le_total x (1/4) with u|l0
  · exact side01_0 h x hp hq lp u
  clear lp
  have lp := l0
  rcases le_total x (1/2) with u|l1
  · exact side01_1 h x hp hq lp u
  clear lp
  have lp := l1
  exact side01_2 h x hp hq lp up

end Noisy.All.Bern
end
end Part8

/-! ## 9. BCside10 -/
section Part9
noncomputable section
namespace Noisy.All.Bern

set_option maxHeartbeats 4000000 in
private lemma side10_0 (h x : ℝ) (hp : 0 ≤ h) (hq : h ≤ 1/4)
    (lp : 0 ≤ x) (up : x ≤ 1/4) :
    0 ≤ 4*(1+3*h/2)*(3/8-h/10000-(2*x*(1-x)+h*(2*x^4-4*x^3))-(4*x-3+2*h)*(x-1/2))+(4*x-3+2*h)^2 := by
  have qx := sub_nonneg.mpr up
  have qh := sub_nonneg.mpr hq
  have e : 4*(1+3*h/2)*(3/8-h/10000-(2*x*(1-x)+h*(2*x^4-4*x^3))-(4*x-3+2*h)*(x-1/2))+(4*x-3+2*h)^2 =
      (
        (1/4-h)^2*(18432*(1/4-x)^4 + 61440*x*(1/4-x)^3 + 75776*x^2*(1/4-x)^2 + 40960*x^3*(1/4-x) + 8192*x^4) +
        h*(1/4-h)*(13599744/625*(1/4-x)^4 + 43198976/625*x*(1/4-x)^3 + 50078464/625*x^2*(1/4-x)^2 + 25118976/625*x^3*(1/4-x) + 4619744/625*x^4) +
        h^2*(3679648/625*(1/4-x)^4 + 10718592/625*x*(1/4-x)^3 + 10877888/625*x^2*(1/4-x)^2 + 4538592/625*x^3*(1/4-x) + 672148/625*x^4)) := by ring
  rw [e]
  positivity

set_option maxHeartbeats 4000000 in
private lemma side10_1 (h x : ℝ) (hp : 0 ≤ h) (hq : h ≤ 1/4)
    (lp : 1/4 ≤ x) (up : x ≤ 3/8) :
    0 ≤ 4*(1+3*h/2)*(3/8-h/10000-(2*x*(1-x)+h*(2*x^4-4*x^3))-(4*x-3+2*h)*(x-1/2))+(4*x-3+2*h)^2 := by
  have qx := sub_nonneg.mpr up
  have qh := sub_nonneg.mpr hq
  have ql := sub_nonneg.mpr lp
  have e : 4*(1+3*h/2)*(3/8-h/10000-(2*x*(1-x)+h*(2*x^4-4*x^3))-(4*x-3+2*h)*(x-1/2))+(4*x-3+2*h)^2 =
      (
        (1/4-h)^2*(131072*(3/8-x)^4 + 458752*(x-1/4)*(3/8-x)^3 + 598016*(x-1/4)^2*(3/8-x)^2 + 344064*(x-1/4)^3*(3/8-x) + 73728*(x-1/4)^4) +
        h*(1/4-h)*(73915904/625*(3/8-x)^4 + 242543616/625*(x-1/4)*(3/8-x)^3 + 293895424/625*(x-1/4)^2*(3/8-x)^2 + 155983616/625*(x-1/4)^3*(3/8-x) + 30695904/625*(x-1/4)^4) +
        h^2*(10754368/625*(3/8-x)^4 + 28217472/625*(x-1/4)*(3/8-x)^3 + 25306208/625*(x-1/4)^2*(3/8-x)^2 + 9197472/625*(x-1/4)^3*(3/8-x) + 1326868/625*(x-1/4)^4)) := by ring
  rw [e]
  positivity

set_option maxHeartbeats 4000000 in
private lemma side10_2 (h x : ℝ) (hp : 0 ≤ h) (hq : h ≤ 1/4)
    (lp : 3/8 ≤ x) (up : x ≤ 1/2) :
    0 ≤ 4*(1+3*h/2)*(3/8-h/10000-(2*x*(1-x)+h*(2*x^4-4*x^3))-(4*x-3+2*h)*(x-1/2))+(4*x-3+2*h)^2 := by
  have qx := sub_nonneg.mpr up
  have qh := sub_nonneg.mpr hq
  have ql := sub_nonneg.mpr lp
  have e : 4*(1+3*h/2)*(3/8-h/10000-(2*x*(1-x)+h*(2*x^4-4*x^3))-(4*x-3+2*h)*(x-1/2))+(4*x-3+2*h)^2 =
      (
        (1/4-h)^2*(73728*(1/2-x)^4 + 245760*(x-3/8)*(1/2-x)^3 + 303104*(x-3/8)^2*(1/2-x)^2 + 163840*(x-3/8)^3*(1/2-x) + 32768*(x-3/8)^4) +
        h*(1/4-h)*(30695904/625*(1/2-x)^4 + 89583616/625*(x-3/8)*(1/2-x)^3 + 94695424/625*(x-3/8)^2*(1/2-x)^2 + 43503616/625*(x-3/8)^3*(1/2-x) + 7675904/625*(x-3/8)^4) +
        h^2*(1326868/625*(1/2-x)^4 + 1417472/625*(x-3/8)*(1/2-x)^3 + 1966208/625*(x-3/8)^2*(1/2-x)^2 + 5097472/625*(x-3/8)^3*(1/2-x) + 3194368/625*(x-3/8)^4)) := by ring
  rw [e]
  positivity

set_option maxHeartbeats 4000000 in
private lemma side10_3 (h x : ℝ) (hp : 0 ≤ h) (hq : h ≤ 1/4)
    (lp : 1/2 ≤ x) (up : x ≤ 3/4) :
    0 ≤ 4*(1+3*h/2)*(3/8-h/10000-(2*x*(1-x)+h*(2*x^4-4*x^3))-(4*x-3+2*h)*(x-1/2))+(4*x-3+2*h)^2 := by
  have qx := sub_nonneg.mpr up
  have qh := sub_nonneg.mpr hq
  have ql := sub_nonneg.mpr lp
  have e : 4*(1+3*h/2)*(3/8-h/10000-(2*x*(1-x)+h*(2*x^4-4*x^3))-(4*x-3+2*h)*(x-1/2))+(4*x-3+2*h)^2 =
      (
        (1/4-h)^2*(2048*(3/4-x)^4 + 4096*(x-1/2)*(3/4-x)^3 + 2048*(x-1/2)^2*(3/4-x)^2) +
        h*(1/4-h)*(479744/625*(3/4-x)^4 + 318976/625*(x-1/2)*(3/4-x)^3 + 638464/625*(x-1/2)^2*(3/4-x)^2 + 2238976/625*(x-1/2)^3*(3/4-x) + 1419744/625*(x-1/2)^4) +
        h^2*(199648/625*(3/4-x)^4 + 1758592/625*(x-1/2)*(3/4-x)^3 + 5537888/625*(x-1/2)^2*(3/4-x)^2 + 6598592/625*(x-1/2)^3*(3/4-x) + 2592148/625*(x-1/2)^4)) := by ring
  rw [e]
  positivity

set_option maxHeartbeats 4000000 in
private lemma side10_4 (h x : ℝ) (hp : 0 ≤ h) (hq : h ≤ 1/4)
    (lp : 3/4 ≤ x) (up : x ≤ 1) :
    0 ≤ 4*(1+3*h/2)*(3/8-h/10000-(2*x*(1-x)+h*(2*x^4-4*x^3))-(4*x-3+2*h)*(x-1/2))+(4*x-3+2*h)^2 := by
  have qx := sub_nonneg.mpr up
  have qh := sub_nonneg.mpr hq
  have ql := sub_nonneg.mpr lp
  have e : 4*(1+3*h/2)*(3/8-h/10000-(2*x*(1-x)+h*(2*x^4-4*x^3))-(4*x-3+2*h)*(x-1/2))+(4*x-3+2*h)^2 =
      (
        (1/4-h)^2*(2048*(x-3/4)^2*(1-x)^2 + 4096*(x-3/4)^3*(1-x) + 2048*(x-3/4)^4) +
        h*(1/4-h)*(1419744/625*(1-x)^4 + 9118976/625*(x-3/4)*(1-x)^3 + 21278464/625*(x-3/4)^2*(1-x)^2 + 20798976/625*(x-3/4)^3*(1-x) + 7199744/625*(x-3/4)^4) +
        h^2*(2592148/625*(1-x)^4 + 14138592/625*(x-3/4)*(1-x)^3 + 28157888/625*(x-3/4)^2*(1-x)^2 + 24158592/625*(x-3/4)^3*(1-x) + 7519648/625*(x-3/4)^4)) := by ring
  rw [e]
  positivity

theorem side10 (h x : ℝ) (hp : 0 ≤ h) (hq : h ≤ 1/4)
    (lp : 0 ≤ x) (up : x ≤ 1) :
    0 ≤ 4*(1+3*h/2)*(3/8-h/10000-(2*x*(1-x)+h*(2*x^4-4*x^3))-(4*x-3+2*h)*(x-1/2))+(4*x-3+2*h)^2 := by
  rcases le_total x (1/4) with u|l0
  · exact side10_0 h x hp hq lp u
  clear lp
  have lp := l0
  rcases le_total x (3/8) with u|l1
  · exact side10_1 h x hp hq lp u
  clear lp
  have lp := l1
  rcases le_total x (1/2) with u|l2
  · exact side10_2 h x hp hq lp u
  clear lp
  have lp := l2
  rcases le_total x (3/4) with u|l3
  · exact side10_3 h x hp hq lp u
  clear lp
  have lp := l3
  exact side10_4 h x hp hq lp up

end Noisy.All.Bern
end
end Part9

/-! ## 10. BCside11 -/
section Part10
noncomputable section
namespace Noisy.All.Bern

set_option maxHeartbeats 4000000 in
private lemma side11_0 (h x : ℝ) (hp : 0 ≤ h) (hq : h ≤ 1/4)
    (lp : 0 ≤ x) (up : x ≤ 1/2) :
    0 ≤ 4*(1+3*h/2)*(3/8-h/10000-(2*x*(1-x)+h*(2*x^4-4*x^3))-(4*x-3+2*h)*(x-1/2+h*x^2))+(4*x-3+2*h)^2 := by
  have qx := sub_nonneg.mpr up
  have qh := sub_nonneg.mpr hq
  have e : 4*(1+3*h/2)*(3/8-h/10000-(2*x*(1-x)+h*(2*x^4-4*x^3))-(4*x-3+2*h)*(x-1/2+h*x^2))+(4*x-3+2*h)^2 =
      (
        (1/4-h)^3*(4608*(1/2-x)^4 + 12288*x*(1/2-x)^3 + 11264*x^2*(1/2-x)^2 + 4096*x^3*(1/2-x) + 512*x^4) +
        h*(1/4-h)^2*(6279936/625*(1/2-x)^4 + 15679744/625*x*(1/2-x)^3 + 13199616/625*x^2*(1/2-x)^2 + 4479744/625*x^3*(1/2-x) + 599936/625*x^4) +
        h^2*(1/4-h)*(4319848/625*(1/2-x)^4 + 9679392/625*x*(1/2-x)^3 + 7059088/625*x^2*(1/2-x)^2 + 2359392/625*x^3*(1/2-x) + 469848/625*x^4) +
        h^3*(919912/625*(1/2-x)^4 + 1679648/625*x*(1/2-x)^3 + 869472/625*x^2*(1/2-x)^2 + 379648/625*x^3*(1/2-x) + 159912/625*x^4)) := by ring
  rw [e]
  positivity

set_option maxHeartbeats 4000000 in
private lemma side11_1 (h x : ℝ) (hp : 0 ≤ h) (hq : h ≤ 1/4)
    (lp : 1/2 ≤ x) (up : x ≤ 3/4) :
    0 ≤ 4*(1+3*h/2)*(3/8-h/10000-(2*x*(1-x)+h*(2*x^4-4*x^3))-(4*x-3+2*h)*(x-1/2+h*x^2))+(4*x-3+2*h)^2 := by
  have qx := sub_nonneg.mpr up
  have qh := sub_nonneg.mpr hq
  have ql := sub_nonneg.mpr lp
  have e : 4*(1+3*h/2)*(3/8-h/10000-(2*x*(1-x)+h*(2*x^4-4*x^3))-(4*x-3+2*h)*(x-1/2+h*x^2))+(4*x-3+2*h)^2 =
      (
        (1/4-h)^3*(8192*(3/4-x)^4 + 16384*(x-1/2)*(3/4-x)^3 + 8192*(x-1/2)^2*(3/4-x)^2) +
        h*(1/4-h)^2*(9598976/625*(3/4-x)^4 + 21755904/625*(x-1/2)*(3/4-x)^3 + 21113856/625*(x-1/2)^2*(3/4-x)^2 + 14715904/625*(x-1/2)^3*(3/4-x) + 5678976/625*(x-1/2)^4) +
        h^2*(1/4-h)*(7517568/625*(3/4-x)^4 + 26230272/625*(x-1/2)*(3/4-x)^3 + 44785408/625*(x-1/2)^2*(3/4-x)^2 + 39430272/625*(x-1/2)^3*(3/4-x) + 13167568/625*(x-1/2)^4) +
        h^3*(2558592/625*(3/4-x)^4 + 12314368/625*(x-1/2)*(3/4-x)^3 + 24351552/625*(x-1/2)^2*(3/4-x)^2 + 21114368/625*(x-1/2)^3*(3/4-x) + 6408592/625*(x-1/2)^4)) := by ring
  rw [e]
  positivity

set_option maxHeartbeats 4000000 in
private lemma side11_2 (h x : ℝ) (hp : 0 ≤ h) (hq : h ≤ 1/4)
    (lp : 3/4 ≤ x) (up : x ≤ 1) :
    0 ≤ 4*(1+3*h/2)*(3/8-h/10000-(2*x*(1-x)+h*(2*x^4-4*x^3))-(4*x-3+2*h)*(x-1/2+h*x^2))+(4*x-3+2*h)^2 := by
  have qx := sub_nonneg.mpr up
  have qh := sub_nonneg.mpr hq
  have ql := sub_nonneg.mpr lp
  have e : 4*(1+3*h/2)*(3/8-h/10000-(2*x*(1-x)+h*(2*x^4-4*x^3))-(4*x-3+2*h)*(x-1/2+h*x^2))+(4*x-3+2*h)^2 =
      (
        (1/4-h)^3*(8192*(x-3/4)^2*(1-x)^2 + 16384*(x-3/4)^3*(1-x) + 8192*(x-3/4)^4) +
        h*(1/4-h)^2*(5678976/625*(1-x)^4 + 30715904/625*(x-3/4)*(1-x)^3 + 69113856/625*(x-3/4)^2*(1-x)^2 + 67835904/625*(x-3/4)^3*(1-x) + 23678976/625*(x-3/4)^4) +
        h^2*(1/4-h)*(13167568/625*(1-x)^4 + 65910272/625*(x-3/4)*(1-x)^3 + 124225408/625*(x-3/4)^2*(1-x)^2 + 101110272/625*(x-3/4)^3*(1-x) + 29437568/625*(x-3/4)^4) +
        h^3*(6408592/625*(1-x)^4 + 30154368/625*(x-3/4)*(1-x)^3 + 51471552/625*(x-3/4)^2*(1-x)^2 + 36794368/625*(x-3/4)^3*(1-x) + 8958592/625*(x-3/4)^4)) := by ring
  rw [e]
  positivity

theorem side11 (h x : ℝ) (hp : 0 ≤ h) (hq : h ≤ 1/4)
    (lp : 0 ≤ x) (up : x ≤ 1) :
    0 ≤ 4*(1+3*h/2)*(3/8-h/10000-(2*x*(1-x)+h*(2*x^4-4*x^3))-(4*x-3+2*h)*(x-1/2+h*x^2))+(4*x-3+2*h)^2 := by
  rcases le_total x (1/2) with u|l0
  · exact side11_0 h x hp hq lp u
  clear lp
  have lp := l0
  rcases le_total x (3/4) with u|l1
  · exact side11_1 h x hp hq lp u
  clear lp
  have lp := l1
  exact side11_2 h x hp hq lp up

end Noisy.All.Bern
end
end Part10

/-! ## 11. BCendcap -/
section Part11
noncomputable section
namespace Noisy.All.Bern

set_option maxHeartbeats 4000000 in
private lemma endcap_0 (h x : ℝ) (hp : 0 ≤ h) (hq : h ≤ 1/4)
    (lp : 0 ≤ x) (up : x ≤ 1) :
    0 ≤ 3/8-1/10000-(2*(1-h*x)*(1-(1-h*x))+h*(2*(1-h*x)^4-4*(1-h*x)^3))-(1+3*h/2)*((1-h*x)-1/2+h*(1-h*x)^2)^2 := by
  have qx := sub_nonneg.mpr up
  have qh := sub_nonneg.mpr hq
  have e : 3/8-1/10000-(2*(1-h*x)*(1-(1-h*x))+h*(2*(1-h*x)^4-4*(1-h*x)^3))-(1+3*h/2)*((1-h*x)-1/2+h*(1-h*x)^2)^2 =
      (
        (1/4-h)^7*(1278976/625*(1-x)^4 + 5115904/625*x*(1-x)^3 + 7673856/625*x^2*(1-x)^2 + 5115904/625*x^3*(1-x) + 1278976/625*x^4) +
        h*(1/4-h)^6*(10552832/625*(1-x)^4 + 39651328/625*x*(1-x)^3 + 55636992/625*x^2*(1-x)^2 + 34531328/625*x^3*(1-x) + 7992832/625*x^4) +
        h^2*(1/4-h)^5*(34858496/625*(1-x)^4 + 125033984/625*x*(1-x)^3 + 166590976/625*x^2*(1-x)^2 + 97513984/625*x^3*(1-x) + 21098496/625*x^4) +
        h^3*(1/4-h)^4*(12104832/125*(1-x)^4 + 42019328/125*x*(1-x)^3 + 53860992/125*x^2*(1-x)^2 + 30083328/125*x^3*(1-x) + 6136832/125*x^4) +
        h^4*(1/4-h)^3*(11960832/125*(1-x)^4 + 40851328/125*x*(1-x)^3 + 51128992/125*x^2*(1-x)^2 + 27595328/125*x^3*(1-x) + 5356832/125*x^4) +
        h^5*(1/4-h)^2*(33418496/625*(1-x)^4 + 115193984/625*x*(1-x)^3 + 143520976/625*x^2*(1-x)^2 + 75923984/625*x^3*(1-x) + 14158496/625*x^4) +
        h^6*(1/4-h)*(9592832/625*(1-x)^4 + 34931328/625*x*(1-x)^3 + 44476992/625*x^2*(1-x)^2 + 23406328/625*x^3*(1-x) + 4225332/625*x^4) +
        h^7*(1038976/625*(1-x)^4 + 4395904/625*x*(1-x)^3 + 5923856/625*x^2*(1-x)^2 + 3140904/625*x^3*(1-x) + 1101077/1250*x^4)) := by ring
  rw [e]
  positivity

theorem endcap (h x : ℝ) (hp : 0 ≤ h) (hq : h ≤ 1/4)
    (lp : 0 ≤ x) (up : x ≤ 1) :
    0 ≤ 3/8-1/10000-(2*(1-h*x)*(1-(1-h*x))+h*(2*(1-h*x)^4-4*(1-h*x)^3))-(1+3*h/2)*((1-h*x)-1/2+h*(1-h*x)^2)^2 := by
  exact endcap_0 h x hp hq lp up

end Noisy.All.Bern
end
end Part11

/-! ## 12. BCexterior -/
section Part12
noncomputable section
namespace Noisy.All.Bern

set_option maxHeartbeats 4000000 in
private lemma exterior_0 (h x : ℝ) (hp : 0 ≤ h) (hq : h ≤ 1/4)
    (lp : (-1) ≤ x) (up : x ≤ 1) :
    0 ≤ (1+(3/8-1/10000)*h)*((1+2*h)*(1+(2-4*h)*h*x^2))^2-(1-2*h)*(1+2*h*x)*(1+2*h*x)^2*((1+2*h)*(1+(2-4*h)*h*x^2))-h*(1+3*h/2)*((1/2-x)*((1+2*h)*(1+(2-4*h)*h*x^2))+(1+2*h*x)^2)^2 := by
  have qx := sub_nonneg.mpr up
  have qh := sub_nonneg.mpr hq
  have ql := sub_nonneg.mpr lp
  have e : (1+(3/8-1/10000)*h)*((1+2*h)*(1+(2-4*h)*h*x^2))^2-(1-2*h)*(1+2*h*x)*(1+2*h*x)^2*((1+2*h)*(1+(2-4*h)*h*x^2))-h*(1+3*h/2)*((1/2-x)*((1+2*h)*(1+(2-4*h)*h*x^2))+(1+2*h*x)^2)^2 =
      h*(
        (1/4-h)^7*(979984/625*(1-x)^6 + 4279904/625*(x-(-1))*(1-x)^5 + 1467952/125*(x-(-1))^2*(1-x)^4 + 1231936/125*(x-(-1))^3*(1-x)^3 + 507952/125*(x-(-1))^4*(1-x)^2 + 439904/625*(x-(-1))^5*(1-x) + 19984/625*(x-(-1))^6) +
        h*(1/4-h)^6*(7164856/625*(1-x)^6 + 1228368/25*(x-(-1))*(1-x)^5 + 52633096/625*(x-(-1))^2*(1-x)^4 + 45457504/625*(x-(-1))^3*(1-x)^3 + 20193096/625*(x-(-1))^4*(1-x)^2 + 159568/25*(x-(-1))^5*(1-x) + 164856/625*(x-(-1))^6) +
        h^2*(1/4-h)^5*(21359456/625*(1-x)^6 + 93977184/625*(x-(-1))*(1-x)^5 + 161073568/625*(x-(-1))^2*(1-x)^4 + 28678336/125*(x-(-1))^3*(1-x)^3 + 66873568/625*(x-(-1))^4*(1-x)^2 + 15097184/625*(x-(-1))^5*(1-x) + 599456/625*(x-(-1))^6) +
        h^3*(1/4-h)^4*(33588884/625*(1-x)^6 + 158914568/625*(x-(-1))*(1-x)^5 + 272557996/625*(x-(-1))^2*(1-x)^4 + 251544624/625*(x-(-1))^3*(1-x)^3 + 119977996/625*(x-(-1))^4*(1-x)^2 + 30674568/625*(x-(-1))^5*(1-x) + 1248884/625*(x-(-1))^6) +
        h^4*(1/4-h)^3*(5976982/125*(1-x)^6 + 160146292/625*(x-(-1))*(1-x)^5 + 55040074/125*(x-(-1))^2*(1-x)^4 + 265557976/625*(x-(-1))^3*(1-x)^3 + 25348074/125*(x-(-1))^4*(1-x)^2 + 35866292/625*(x-(-1))^5*(1-x) + 316982/125*(x-(-1))^6) +
        h^5*(1/4-h)^2*(2963062/125*(1-x)^6 + 95940792/625*(x-(-1))*(1-x)^5 + 165799834/625*(x-(-1))^2*(1-x)^4 + 168558704/625*(x-(-1))^3*(1-x)^3 + 79624834/625*(x-(-1))^4*(1-x)^2 + 23960792/625*(x-(-1))^5*(1-x) + 236062/125*(x-(-1))^6) +
        h^6*(1/4-h)*(587093/100*(1-x)^6 + 12598623/250*(x-(-1))*(1-x)^5 + 221098083/2500*(x-(-1))^2*(1-x)^4 + 59349589/625*(x-(-1))^3*(1-x)^3 + 111528083/2500*(x-(-1))^4*(1-x)^2 + 3370623/250*(x-(-1))^5*(1-x) + 71493/100*(x-(-1))^6) +
        h^7*(103207/200*(1-x)^6 + 3476177/500*(x-(-1))*(1-x)^5 + 63030217/5000*(x-(-1))^2*(1-x)^4 + 17831811/1250*(x-(-1))^3*(1-x)^3 + 33845217/5000*(x-(-1))^4*(1-x)^2 + 966177/500*(x-(-1))^5*(1-x) + 18207/200*(x-(-1))^6)) := by ring
  rw [e]
  positivity

theorem exterior (h x : ℝ) (hp : 0 ≤ h) (hq : h ≤ 1/4)
    (lp : (-1) ≤ x) (up : x ≤ 1) :
    0 ≤ (1+(3/8-1/10000)*h)*((1+2*h)*(1+(2-4*h)*h*x^2))^2-(1-2*h)*(1+2*h*x)*(1+2*h*x)^2*((1+2*h)*(1+(2-4*h)*h*x^2))-h*(1+3*h/2)*((1/2-x)*((1+2*h)*(1+(2-4*h)*h*x^2))+(1+2*h*x)^2)^2 := by
  exact exterior_0 h x hp hq lp up

end Noisy.All.Bern
end
end Part12

/-! ## 13. BCratioCap -/
section Part13
noncomputable section
namespace Noisy.All.Bern

set_option maxHeartbeats 4000000 in
private lemma ratioCap_0 (h x : ℝ) (hp : 0 ≤ h) (hq : h ≤ 1/4)
    (lp : (-1) ≤ x) (up : x ≤ 1) :
    0 ≤ (1+h)*((1+2*h)*(1+(2-4*h)*h*x^2))-(1+2*h*x)^2 := by
  have qx := sub_nonneg.mpr up
  have qh := sub_nonneg.mpr hq
  have ql := sub_nonneg.mpr lp
  have e : (1+h)*((1+2*h)*(1+(2-4*h)*h*x^2))-(1+2*h*x)^2 =
      (
        h*(1/4-h)^3*(144*(1-x)^2 + 32*(x-(-1))*(1-x) + 16*(x-(-1))^2) +
        h^2*(1/4-h)^2*(432*(1-x)^2 + 128*(x-(-1))*(1-x) + 48*(x-(-1))^2) +
        h^3*(1/4-h)*(424*(1-x)^2 + 176*(x-(-1))*(1-x) + 40*(x-(-1))^2) +
        h^4*(134*(1-x)^2 + 84*(x-(-1))*(1-x) + 6*(x-(-1))^2)) := by ring
  rw [e]
  positivity

theorem ratioCap (h x : ℝ) (hp : 0 ≤ h) (hq : h ≤ 1/4)
    (lp : (-1) ≤ x) (up : x ≤ 1) :
    0 ≤ (1+h)*((1+2*h)*(1+(2-4*h)*h*x^2))-(1+2*h*x)^2 := by
  exact ratioCap_0 h x hp hq lp up

end Noisy.All.Bern
end
end Part13

/-! ## 14. Shape -/
section Part14
/- Scalar facts for n = 2m. The variable x is the displacement of the
expected count from m, so the individual probability is 1/2 + h*x. -/
noncomputable section
namespace Noisy.All
open Set

def span := Icc (-1 : ℝ) 1
def g (h x : ℝ) := 2-4*(1-h)*x
def denom (h x : ℝ) := 1-4*h^2*x^2
def gain (h : ℝ) (L : ℝ → ℝ) (x : ℝ) := denom h x * L x
def envelope (h x : ℝ) := 2*x*(1-x)+h*(2*x^4-4*x^3)

structure Shape (h : ℝ) (L H : ℝ → ℝ) : Prop where
  hp : 0 < h
  hq : h ≤ 1/4
  pos : ∀ x ∈ span, 0 < L x
  ds : ∀ x ∈ span, HasDerivAt L (h*L x*g h x/denom h x) x
  df : ∀ x ∈ span, HasDerivAt H (L x) x
  at0 : H 0 = -1/2
  base : ∀ x ∈ span, (1+2*h*x)*(1-(2-4*h)*h*x^2) ≤ L x
  top : ∀ x ∈ span, L x ≤ 1+2*h*x
  second : ∀ x ∈ span, gain h L x ≤
    (1+2*h*x)*(1-2*h*x^2+2*h^2*(1-2*h)*x^4)

structure Tune (h u b C : ℝ) (L H : ℝ → ℝ) : Prop extends Shape h L H where
  ul : 0 < u
  ur : u < 1/4
  root : u*L u + H u = 0
  peak : 1+3*h/8 ≤ L u
  bl : 1 ≤ b*(1-h)
  bu : b ≤ 1+2*h
  cl : 1 ≤ C
  cu : C ≤ 1+3*h/2
  rel : C*L u = b
  touch : b*(4*u*denom h u+g h u*h*u^2) = g h u

variable {h u b C x y : ℝ} {L H : ℝ → ℝ}
lemma span_zero : (0:ℝ) ∈ span := ⟨by norm_num,by norm_num⟩
lemma span_sq (hx : x ∈ span) : x^2 ≤ 1 := by nlinarith [hx.1,hx.2]
lemma denom_bounds (hp : 0 ≤ h) (hq : h ≤ 1/4) (hx : x ∈ span) :
    3/4 ≤ denom h x ∧ denom h x ≤ 1 := by
  unfold denom
  have w := mul_le_mul_of_nonneg_left (span_sq hx) (sq_nonneg h)
  constructor <;> nlinarith [sq_nonneg (h*x)]
lemma Shape.dp (s : Shape h L H) (hx : x ∈ span) : 0 < denom h x :=
  lt_of_lt_of_le (by norm_num) (denom_bounds s.hp.le s.hq hx).1
lemma Tune.u_mem (s : Tune h u b C L H) : u ∈ span := ⟨by linarith [s.ul],by linarith [s.ur]⟩
lemma Tune.u_pos (s : Tune h u b C L H) : 0 < L u := s.pos _ s.u_mem
lemma Tune.bp (s : Tune h u b C L H) : 1 ≤ b := by
  have := mul_le_mul_of_nonneg_right s.cl s.u_pos.le
  linarith [s.rel,s.peak,s.hp]
lemma Tune.cp (s : Tune h u b C L H) : 0 < C := by linarith [s.cl]
lemma Tune.cap (s : Tune h u b C L H) : C ≤ 11/8 := by linarith [s.cu,s.hq]

lemma Shape.Lmax (s : Shape h L H) (hx : x ∈ span) : L x ≤ 3/2 := by
  linarith [s.top x hx,mul_le_mul_of_nonneg_left hx.2 s.hp.le,s.hq]
lemma Shape.L1 (s : Shape h L H) (hx : x ∈ span) (x0 : 0 ≤ x) : 1 ≤ L x := by
  have a := s.hp
  have j := s.hq
  apply le_trans _ (s.base _ hx)
  have q : (1-2*h)*(1+2*h*x)*x ≤ 1 := by
    have l : 0 ≤ 1-2*h := by linarith
    have t : (1-2*h)*(1+2*h*x) ≤ 1 :=
      (mul_le_mul_of_nonneg_left (show 1+2*h*x ≤ 1+2*h by
        nlinarith [hx.2]) l).trans (by nlinarith)
    nlinarith [mul_le_mul_of_nonneg_right t x0,hx.2]
  linarith only [mul_le_mul_of_nonneg_left q (mul_nonneg a.le x0)]
lemma Shape.small (s : Shape h L H) (x0 : 0 ≤ x) (x1 : x ≤ 1/4) :
    1+4/3*h*x ≤ L x := by
  have a := s.hp
  have j := s.hq
  apply le_trans _ (s.base x ⟨by linarith,by linarith⟩)
  have q : (1-2*h)*(1+2*h*x)*x ≤ 1/3 := by
    have l : 0 ≤ 1-2*h := by linarith
    have t : (1-2*h)*(1+2*h*x) ≤ 1 :=
      (mul_le_mul_of_nonneg_left (show 1+2*h*x ≤ 1+2*h by
        nlinarith) l).trans (by nlinarith)
    nlinarith [mul_le_mul_of_nonneg_right t x0]
  linarith only [mul_le_mul_of_nonneg_left q (mul_nonneg a.le x0)]

lemma Shape.Hlo (s : Shape h L H) (hx : x ∈ span) : x-1/2 ≤ H x := by
  have d (t : ℝ) : HasDerivAt (fun z : ℝ => z-1/2) 1 t :=
    (hasDerivAt_id' t).sub_const _
  rcases le_total 0 x with p|p
  · exact compare_der (f:=fun z : ℝ => z-1/2) (df:=fun _ => 1) (dg:=L)
      p (fun t _ => d t) (fun t h => s.df t ⟨by linarith [h.1],h.2.trans hx.2⟩)
        (by linarith [s.at0]) (fun t h => s.L1 ⟨by linarith [h.1],h.2.trans hx.2⟩ h.1)
  have he : H 0 ≤ 0-1/2+(H x-(x-1/2)) := by
    apply compare_der (f:=H) (g:=fun t => t-1/2+(H x-(x-1/2))) (df:=L) (dg:=fun _ => 1)
      p (fun t h => s.df t ⟨hx.1.trans h.1,by linarith [h.2]⟩)
        (fun t _ => (d t).add_const _) (by linarith)
    intro t th
    have := s.top t ⟨hx.1.trans th.1,by linarith [th.2]⟩
    nlinarith [s.hp,th.2]
  linarith [s.at0]
lemma Shape.Hhi (s : Shape h L H) (hx : x ∈ span) (x0 : 0 ≤ x) :
    H x ≤ x-1/2+h*x^2 := by
  have d (t : ℝ) : HasDerivAt (fun z : ℝ => z-1/2+h*z^2) (1+2*h*t) t := by
    convert (((hasDerivAt_id' t).sub_const (1/2)).add
      (((hasDerivAt_id' t).pow 2).const_mul h)) using 1
    ring
  exact compare_der (df:=L) (dg:=fun t => 1+2*h*t) x0
    (fun t e => s.df t ⟨by linarith [e.1],e.2.trans hx.2⟩) (fun t _ => d t)
    (by linarith [s.at0]) fun t e => s.top t ⟨by linarith [e.1],e.2.trans hx.2⟩
lemma Shape.Hsmall (s : Shape h L H) (x0 : 0 ≤ x) (x1 : x ≤ 1/4) :
    x-1/2+2/3*h*x^2 ≤ H x := by
  have d (t : ℝ) : HasDerivAt (fun z : ℝ => z-1/2+2/3*h*z^2) (1+4/3*h*t) t := by
    convert (((hasDerivAt_id' t).sub_const (1/2)).add
      (((hasDerivAt_id' t).pow 2).const_mul (2/3*h))) using 1
    ring
  exact compare_der (df:=fun t => 1+4/3*h*t) (dg:=L) x0 (fun t _ => d t)
    (fun t e => s.df t ⟨by linarith [e.1],by linarith [e.2]⟩)
      (by linarith [s.at0]) fun t e => s.small e.1 (e.2.trans x1)
lemma Shape.diff (s : Shape h L H) (hx : x ∈ span) (hy : y ∈ span) (hxy : x ≤ y) :
    H x ≤ H y ∧ H y-H x ≤ 3/2*(y-x) := by
  have j (t : ℝ) (e : t ∈ Icc x y) : t ∈ span := ⟨hx.1.trans e.1,e.2.trans hy.2⟩
  refine ⟨incr (df:=L) hxy (fun t e => s.df t (j t e)) (fun t e => (s.pos t (j t e)).le),?_⟩
  have d (t : ℝ) : HasDerivAt (fun z : ℝ => 3/2*(z-x)+H x) (3/2) t := by
    simpa using ((((hasDerivAt_id' t).sub_const x).const_mul (3/2:ℝ)).add_const (H x))
  have e := compare_der (df:=L) (dg:=fun _ => 3/2) hxy (fun t e => s.df t (j t e))
    (fun t _ => d t) (by simp) (fun t e => s.Lmax (j t e))
  linarith
end Noisy.All
end
end Part14

/-! ## 15. Tune -/
section Part15
noncomputable section
namespace Noisy.All
open Set
variable {h u b C x y : ℝ} {L H : ℝ → ℝ}

lemma Shape.Lrise (s : Shape h L H) (l : 0 ≤ x) (le : x ≤ y) (r : y ≤ 1/2) :
    L x ≤ L y := by
  have a (t) (e : t ∈ Icc x y) : t ∈ span := ⟨by linarith [e.1],by linarith [e.2]⟩
  apply incr (df:=fun z => h*L z*g h z/denom h z) le (fun t e => s.ds _ (a t e))
  intro t e
  have j : 0 ≤ g h t := by unfold g;nlinarith [s.hp,e.1,e.2]
  exact div_nonneg (mul_nonneg (mul_nonneg s.hp.le (s.pos _ (a _ e)).le) j) (s.dp (a _ e)).le

lemma Shape.unique (s : Shape h L H) :
    StrictMonoOn (fun z => z*L z+H z) (Icc 0 (1/4)) := by
  intro x hx y hy lt
  have i : x ∈ span := ⟨by linarith [hx.1],by linarith [hx.2]⟩
  have j : y ∈ span := ⟨by linarith [hy.1],by linarith [hy.2]⟩
  have t := s.Lrise hx.1 lt.le (show y ≤ 1/2 by linarith [hy.2])
  exact add_lt_add_of_lt_of_le ((mul_lt_mul_of_pos_right lt (s.pos x i)).trans_le
    (mul_le_mul_of_nonneg_left t hy.1)) (s.diff i j lt.le).1

lemma Shape.get_root (s : Shape h L H) :
    ∃ u, 0 < u ∧ u < 1/4 ∧ u*L u+H u = 0 := by
  let K := fun x => x*L x+H x
  have lo : K 0 < 0 := by simp [K,s.at0]; norm_num
  have hi : 0 < K (1/4) := by
    have hs := s.small (show (0:ℝ) ≤ 1/4 by norm_num) le_rfl
    have ht := s.Hsmall (show (0:ℝ) ≤ 1/4 by norm_num) le_rfl
    unfold K;linarith [s.hp]
  have hk : ContinuousOn K (Icc (0:ℝ) (1/4)) := by
    intro x hx
    have a : x ∈ span := ⟨by linarith [hx.1],by linarith [hx.2]⟩
    exact (continuousAt_id.mul (s.ds _ a).continuousAt |>.add (s.df _ a).continuousAt).continuousWithinAt
  obtain ⟨x,⟨l,r⟩,e⟩ := intermediate_value_Icc (show (0:ℝ) ≤ 1/4 by norm_num)
    hk (show (0:ℝ) ∈ Icc _ _ from ⟨lo.le,hi.le⟩)
  refine ⟨x,l.lt_of_ne ?_,r.lt_of_ne ?_,e⟩
  · intro a;rw [a] at lo;linarith
  · intro a;rw [← a] at hi;linarith

lemma coef_upper (p : 0 < h) (q : h ≤ 1/4) (l : 0 < u)
    (r : u ≤ 1/4-h/20) :
    4+(11+16*h)*u ≤ (15/8+h/2)*(4+(1-16*h)*h*u) := by
  have k : (15/8+h/2)*(16*h-1) ≤ 6 := by nlinarith
  have w : (11+22*h)*u ≤ 7/2+2*h := by
    nlinarith [mul_le_mul_of_nonneg_left r (show 0 ≤ 11+22*h by positivity)]
  linarith only [w,mul_le_mul_of_nonneg_right k (mul_nonneg p.le l.le)]

theorem Shape.tuned (s : Shape h L H) (l : 0 < u) (r : u < 1/4)
    (eq : u*L u+H u = 0) : ∃ b C, Tune h u b C L H := by
  have p := s.hp
  have q := s.hq
  have x : u ∈ span := ⟨by linarith,by linarith⟩
  have z := s.pos _ x
  have wl : 4*h*u^2 ≤ 1-4*u := by
    linarith only [eq,s.Hsmall l.le r.le,mul_le_mul_of_nonneg_left (s.small l.le r.le) l.le]
  have wr : 1-4*u ≤ 6*h*u^2 := by
    linarith only [eq,s.Hhi x l.le,mul_le_mul_of_nonneg_left (s.top _ x) l.le]
  have lu : 9/40 ≤ u := by
    nlinarith [mul_le_mul_of_nonneg_left (show u^2 ≤ 1/16 by nlinarith) p.le]
  have ur : u ≤ 1/4-h/20 := by
    nlinarith [mul_le_mul_of_nonneg_left (show 1/20 ≤ u^2 by nlinarith) p.le]
  have gp : 1 ≤ g h u := by unfold g;nlinarith
  have gq : g h u ≤ 2 := by unfold g;nlinarith
  let d := 4*u*denom h u+g h u*h*u^2
  have pd : 0 < d := by
    have := s.dp x
    have : 0 < g h u := by linarith
    unfold d;positivity
  let b := g h u/d
  have touch : b*d = g h u := div_mul_cancel₀ _ pd.ne'
  have lo : 1 ≤ b*(1-h) := by
    have k : d ≤ (1-h)*g h u := by
      have i : 0 ≤ (6*u-5*h)*(h*u) :=
        mul_nonneg (by linarith) (mul_nonneg p.le l.le)
      have sq := mul_nonneg (sq_nonneg (4*u-1)) (show 0 ≤ h^2*u by positivity)
      have j := mul_le_mul_of_nonneg_left gq (show 0 ≤ h*u^2 by positivity)
      have w := mul_le_mul_of_nonneg_left wl (show 0 ≤ 1-h by linarith)
      unfold d g denom at *
      linarith only [i,j,w,sq]
    apply le_of_mul_le_mul_right _ pd
    linarith only [k,congrArg (fun y => y*(1-h)) touch]
  have hi : b ≤ 1+h*(15/8+h/2) := by
    have j := mul_le_mul_of_nonneg_right gp (show 0 ≤ h*u^2 by positivity)
    have k1 := mul_nonneg (show 0 ≤ h^2*u^2 by positivity) (show 0 ≤ 1-u by linarith)
    have dl : u*(4+(1-16*h)*h*u) ≤ d := by
      unfold d denom;linarith only [j,k1]
    have du : g h u-d ≤ h*u*(4+(11+16*h)*u) := by
      unfold d g denom at *
      linarith only [wr,j,k1]
    have k := mul_le_mul_of_nonneg_left (coef_upper p q l ur) (show 0 ≤ h*u by positivity)
    have v := mul_le_mul_of_nonneg_left dl (show 0 ≤ h*(15/8+h/2) by positivity)
    apply le_of_mul_le_mul_right _ pd
    rw [touch,add_mul,one_mul,← sub_le_iff_le_add']
    exact du.trans (k.trans (le_trans (le_of_eq (by ring)) v))
  have peak : 1+3*h/8 ≤ L u := by
    have i := mul_le_mul_of_nonneg_left wr (show 0 ≤ h*(3/8-u/2) from
      mul_nonneg p.le (by linarith))
    have j := mul_le_mul_of_nonneg_left (show 0 ≤ 1-u by linarith) (show 0 ≤ h^2*u^2 by positivity)
    linarith only [i,s.base _ x,j,show 0 ≤ h^3*u^3 by positivity,
      show 0 ≤ h^2*u^3 by positivity,show 0 ≤ h^2*u^2 by positivity]
  have bp : 0 < b := div_pos (by linarith) pd
  refine ⟨b,b/L u,s,l,r,eq,peak,lo,?_,?_,?_,div_mul_cancel₀ _ z.ne',touch⟩
  · nlinarith
  · rw [le_div_iff₀ z]
    have j := mul_le_mul_of_nonneg_left r.le p.le
    have t := mul_le_mul_of_nonneg_left (s.top _ x) (show 0 ≤ 1-h by linarith)
    apply le_of_mul_le_mul_right _ (show 0 < 1-h by linarith)
    nlinarith [mul_le_mul_of_nonneg_right j (show 0 ≤ 1-h by linarith)]
  · rw [div_le_iff₀ z]
    nlinarith [mul_le_mul_of_nonneg_left peak (show 0 ≤ 1+3*h/2 by positivity)]
end Noisy.All
end
end Part15

/-! ## 16. Diag -/
section Part16
noncomputable section
namespace Noisy.All
open Set

variable {h u b C x y : ℝ} {L H : ℝ → ℝ}
def W (h b x : ℝ) := (1-b*h*x^2)/denom h x
def bracket (h b C : ℝ) (H : ℝ → ℝ) (x : ℝ) := g h x * W h b x - 2*b*x + 2*C*H x
def J (h b C : ℝ) (L H : ℝ → ℝ) (x : ℝ) := L x*(1-b*h*x^2) + h*C*(H x)^2

lemma Tune.w_lower (s : Tune h u b C L H) (hx : x ∈ span) : 5/6 ≤ W h b x := by
  unfold W
  rw [le_div_iff₀ (s.dp hx)]
  have t := s.hp
  have q := s.hq
  have i : h*(b-4*h) ≤ 1/8 := by nlinarith [s.bu,sq_nonneg (h-1/4)]
  have e := mul_le_mul_of_nonneg_right i (sq_nonneg x)
  have l := (denom_bounds t.le q hx).1
  unfold denom at *
  linarith only [l,e,span_sq hx]
lemma Tune.w_anti (s : Tune h u b C L H) (hx : x ∈ span) (hy : y ∈ span)
    (le : x^2 ≤ y^2) : W h b y ≤ W h b x := by
  unfold W
  rw [div_le_div_iff₀ (s.dp hy) (s.dp hx)]
  unfold denom
  linarith only [mul_le_mul_of_nonneg_left le
    (mul_nonneg s.hp.le (show 0 ≤ b-4*h by linarith [s.bp,s.hq]))]
lemma Tune.contact (s : Tune h u b C L H) : bracket h b C H u = 0 := by
  have h0 : C*H u = -b*u := by
    linarith only [congrArg (fun z => C*z) s.root,congrArg (fun z => z*u) s.rel]
  have e : g h u * W h b u = 4*b*u := by
    unfold W
    rw [← mul_div_assoc,div_eq_iff (s.dp s.u_mem).ne']
    linarith only [s.touch]
  unfold bracket;linarith
lemma Tune.diff_strict (s : Tune h u b C L H) (hx : x ∈ span) (hy : y ∈ span)
    (x0 : 0 ≤ x) (lt : x < y) (e : x=u ∨ y=u) :
    bracket h b C H y < bracket h b C H x := by
  have a := s.w_anti hx hy (by nlinarith)
  have slope (v) (ev : v ∈ span) : 5/2 ≤ 4*(1-h)*W h b v := by
    have m := s.w_lower ev
    nlinarith [mul_le_mul_of_nonneg_right s.hq (show 0 ≤ W h b v by linarith)]
  have base : 0 ≤ g h u := by unfold g;nlinarith [s.ul,s.ur,s.hp]
  have w : g h y * W h b y - g h x * W h b x ≤ -5/2*(y-x) := by
    have z := mul_le_mul_of_nonneg_left a base
    rcases e with rfl|rfl
    · unfold g at *
      linarith only [z,mul_le_mul_of_nonneg_right (slope _ hy) (sub_nonneg.mpr lt.le)]
    · unfold g at *
      linarith only [z,mul_le_mul_of_nonneg_right (slope _ hx) (sub_nonneg.mpr lt.le)]
  have p := mul_le_mul_of_nonneg_left (s.diff hx hy lt.le).2 s.cp.le
  unfold bracket
  linarith only [lt,w,p,mul_le_mul_of_nonneg_right s.cap (sub_nonneg.mpr lt.le),
    mul_le_mul_of_nonneg_right s.bp (sub_nonneg.mpr lt.le)]
lemma Tune.earlier (s : Tune h u b C L H) (hx : x ∈ span) (lt : x < u) :
    0 < bracket h b C H x := by
  rcases le_total 0 x with a|a
  · exact s.contact ▸ s.diff_strict hx s.u_mem a lt (Or.inr rfl)
  have g2 : 2 ≤ g h x := by unfold g;nlinarith [s.hq]
  have k := mul_le_mul g2 (s.w_lower hx) (by norm_num) (by linarith)
  have bc : C ≤ b := by
    linarith only [s.rel,mul_le_mul_of_nonneg_left
      (show 1 ≤ L u by linarith [s.peak,s.hp]) s.cp.le]
  unfold bracket
  linarith only [k,mul_le_mul_of_nonneg_left (s.Hlo hx) s.cp.le,s.cap,
    mul_le_mul_of_nonpos_right bc a]

lemma Tune.derJ (s : Tune h u b C L H) (hx : x ∈ span) :
    HasDerivAt (J h b C L H) (h*L x*bracket h b C H x) x := by
  have a := ((((hasDerivAt_id' x).pow 2).const_mul (b*h)).const_sub (1:ℝ))
  convert (((s.ds _ hx).mul a).add (((s.df _ hx).pow 2).const_mul (h*C))) using 1
  unfold bracket W
  ring

lemma strict_incr {f df : ℝ → ℝ} (lt : x < y)
    (d : ∀ z ∈ Icc x y, HasDerivAt f (df z) z)
    (l : ∀ z ∈ Icc x y, 0 ≤ df z)
    (p : ∀ z ∈ Ioo x y, 0 < df z) : f x < f y := by
  refine (incr lt.le d l).lt_of_ne ?_
  intro e
  obtain ⟨t,a,c⟩ := exists_between lt
  have k : f =ᶠ[nhds t] fun _ => f x := by
    apply Filter.eventuallyEq_iff_exists_mem.mpr
    refine ⟨Ioo x y,Ioo_mem_nhds a c,?_⟩
    intro z hz
    have s : Icc x z ⊆ Icc x y := Icc_subset_Icc_right hz.2.le
    have r : Icc z y ⊆ Icc x y := Icc_subset_Icc_left hz.1.le
    have i := incr (df:=df) hz.1.le (fun u h => d u (s h)) (fun u h => l u (s h))
    have j := incr (df:=df) hz.2.le (fun u h => d u (r h)) (fun u h => l u (r h))
    exact le_antisymm (j.trans e.ge) i
  have h := (d t ⟨a.le,c.le⟩).unique ((hasDerivAt_const t (f x)).congr_of_eventuallyEq k)
  exact (p t ⟨a,c⟩).ne' h

theorem Tune.maximum (s : Tune h u b C L H) (hx : x ∈ span) (ne : x ≠ u) :
    J h b C L H x < L u := by
  have q : J h b C L H u = L u := by
    have k : H u = -(u*L u) := by linarith [s.root]
    unfold J
    rw [k]
    linarith only [congrArg (fun z => z*(h*u^2*L u)) s.rel]
  rw [← q]
  rcases lt_or_gt_of_ne ne with l|l
  · have r : Icc x u ⊆ span := Icc_subset_Icc hx.1 s.u_mem.2
    apply strict_incr l (fun z e => s.derJ (r e))
    · intro z hz
      apply mul_nonneg (mul_pos s.hp (s.pos _ (r hz))).le
      rcases hz.2.eq_or_lt with a|a
      · rw [a,s.contact]
      exact (s.earlier (r hz) a).le
    exact fun z e => mul_pos (mul_pos s.hp (s.pos _ (r (Ioo_subset_Icc_self e))))
      (s.earlier (r (Ioo_subset_Icc_self e)) e.2)
  have r : Icc u x ⊆ span := Icc_subset_Icc s.u_mem.1 hx.2
  have n (z) (hz : z ∈ Icc u x) (a : u < z) : h*L z*bracket h b C H z < 0 := by
    apply mul_neg_of_pos_of_neg (mul_pos s.hp (s.pos _ (r hz)))
    exact (s.diff_strict s.u_mem (r hz) s.ul.le a (Or.inl rfl)).trans_eq s.contact
  apply neg_lt_neg_iff.mp
  apply strict_incr (f:=fun z => -J h b C L H z) l (fun z e => (s.derJ (r e)).neg)
  · intro z hz
    rcases hz.1.eq_or_lt with a|a
    · simp [← a,s.contact]
    exact neg_nonneg.mpr (n _ hz a).le
  exact fun z e => neg_pos.mpr (n _ (Ioo_subset_Icc_self e) e.1)
end Noisy.All
end
end Part16

/-! ## 17. Relax -/
section Part17
noncomputable section
namespace Noisy.All
variable {h u b C x y t z : ℝ} {L H : ℝ → ℝ}
def dualTerm (C t y : ℝ) := t*y-t^2/(4*C)
def frame (h C x t : ℝ) (L H : ℝ → ℝ) := gain h L x+h*dualTerm C t (H x)
lemma complete (p : 0 < C) (t y : ℝ) :
    C*y^2-dualTerm C t y = (2*C*y-t)^2/(4*C) := by
  unfold dualTerm;field_simp;ring
lemma dual_le (p : 0 < C) (t y : ℝ) : dualTerm C t y ≤ C*y^2 :=
  sub_nonneg.mp (by rw [complete p];positivity)
lemma dual_eq (p : 0 < C) (t y : ℝ) (e : C*y^2 ≤ dualTerm C t y) : t = 2*C*y := by
  by_contra n
  have w := sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm n))
  have j : 0 < C*y^2-dualTerm C t y := by rw [complete p];positivity
  linarith
lemma dual_clamp (p : 0 < C) (g : (z ≤ t ∧ 2*C*y ≤ z) ∨ (t ≤ z ∧ z ≤ 2*C*y)) :
    dualTerm C t y ≤ dualTerm C z y := by
  have k : (2*C*y-z)^2 ≤ (2*C*y-t)^2 := by
    rcases g with g|g <;> nlinarith [g.1,g.2]
  linarith only [complete p t y,complete p z y,div_le_div_of_nonneg_right k (show 0 ≤ 4*C by positivity)]
lemma Shape.envelope (s : Shape h L H) (hx : x ∈ span) (x0 : 0 ≤ x) :
    gain h L x ≤ 1+h*All.envelope h x := by
  have p := s.hp
  have a := s.second x hx
  unfold All.envelope
  linarith only [a,show 0 ≤ h^4*x^5 by positivity,
    mul_nonneg (show 0 ≤ h^3*x^4 by positivity) (sub_nonneg.mpr hx.2)]
lemma Tune.left (s : Tune h u b C L H) (hx : x ∈ span) (x0 : x ≤ 0) (t : ℝ) :
    frame h C x t L H < L u := by
  have p := s.hp
  have q := s.hq
  have xx := span_sq hx
  have hl := s.Hlo hx
  have hu := (s.diff hx span_zero x0).1
  have a : H x ^ 2 ≤ (x-1/2)^2 := by nlinarith only [hl,hu,s.at0,x0]
  have r : dualTerm C t (H x) ≤ 11/8*(x-1/2)^2 :=
    (dual_le s.cp _ _).trans (mul_le_mul s.cap a (sq_nonneg _) (by norm_num))
  have l : 0 ≤ 1+2*h*x := (s.pos _ hx).le.trans (s.top _ hx)
  have w : 1-2*h*x^2+2*h^2*(1-2*h)*x^4 ≤ 1-3/2*h*x^2 := by
    have a1 : h*(1-2*h)*x^2 ≤ 1/4 := by
      have j : h*(1-2*h) ≤ h := by nlinarith
      exact (mul_le_mul_of_nonneg_right j (sq_nonneg x)).trans
        (by nlinarith only [p,q,mul_le_mul_of_nonneg_left xx p.le])
    linarith only [mul_le_mul_of_nonneg_left a1 (show 0 ≤ h*x^2 by positivity)]
  have k := (s.second _ hx).trans (mul_le_mul_of_nonneg_left w l)
  have n : 2*x-3/2*x^2-3*h*x^3+11/8*(x-1/2)^2 ≤ 11/32 := by
    have m := hx.1
    have m1 : 0 ≤ -x^3 := by nlinarith only [mul_nonpos_of_nonpos_of_nonneg x0 (sq_nonneg x)]
    linarith only [mul_le_mul_of_nonneg_right q m1,mul_nonneg (sub_nonneg.mpr m) (sq_nonneg x),
      mul_nonneg (sub_nonneg.mpr m) (neg_nonneg.mpr x0)]
  unfold frame
  linarith only [k,s.peak,p,mul_le_mul_of_nonneg_left r p.le,mul_le_mul_of_nonneg_left n p.le]

def outside (h x z : ℝ) := z=4*x-1 ∨ z=4*x-3+2*h
lemma Tune.at_side (s : Tune h u b C L H) (hx : x ∈ span) (l : 0 ≤ x)
    (e : outside h x z) : frame h C x z L H < L u := by
  have p := s.hp
  have q := s.hq
  have m : 0 ≤ 4*(1+3*h/2)*(3/8-h/10000-envelope h x-z*H x)+z^2 := by
    have a : 0 < 4*(1+3*h/2) := by positivity
    rcases le_total 0 z with k|k
    · have w := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (s.Hhi hx l) k) a.le
      unfold envelope
      rcases e with e|e <;> rw [e] at w ⊢
      · linarith only [w,Bern.side01 h x p.le q l hx.2]
      · linarith only [w,Bern.side11 h x p.le q l hx.2]
    · have w := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonpos_left (s.Hlo hx) k) a.le
      unfold envelope
      rcases e with e|e <;> rw [e] at w ⊢
      · linarith only [w,Bern.side00 h x p.le q l hx.2]
      · linarith only [w,Bern.side10 h x p.le q l hx.2]
  have z1 : envelope h x+dualTerm C z (H x) < 3/8 := by
    have k : -(3/8-h/10000-envelope h x-z*H x) ≤ z^2/(4*(1+3*h/2)) := by
      rw [le_div_iff₀ (by positivity)];linarith only [m]
    have v := div_le_div_of_nonneg_left (sq_nonneg z) (show 0 < 4*C by linarith [s.cp])
        (show 4*C ≤ 4*(1+3*h/2) by linarith [s.cu])
    unfold dualTerm;linarith only [k,v,p]
  unfold frame
  linarith only [s.peak,s.envelope hx l,mul_lt_mul_of_pos_left z1 p]

lemma Tune.at_end (s : Tune h u b C L H) (hx : x ∈ span) (l : 1-h ≤ x) (t : ℝ) :
    frame h C x t L H < L u := by
  have p := s.hp
  have q := s.hq
  have x0 : 0 ≤ x := by linarith
  have r : 0 ≤ H x := by linarith [s.Hlo hx]
  have w : 0 ≤ (1-x)/h := div_nonneg (sub_nonneg.mpr hx.2) p.le
  have e : (1-x)/h ≤ 1 := by rw [div_le_iff₀ p];linarith
  have d := Bern.endcap h _ p.le q w e
  rw [show 1-h*((1-x)/h)=x by field_simp] at d
  have g : envelope h x + dualTerm C t (H x) < 3/8 := by
    have a := pow_le_pow_left₀ r (s.Hhi hx x0) 2
    have j := mul_le_mul s.cu a (sq_nonneg _) (by positivity)
    unfold envelope
    linarith only [d,j,dual_le s.cp t (H x)]
  unfold frame
  linarith only [s.peak,s.envelope hx x0,mul_lt_mul_of_pos_left g p]
end Noisy.All
end
end Part17

/-! ## 18. Sides -/
section Part18
noncomputable section
namespace Noisy.All
variable {h u b C x t : ℝ} {L H : ℝ → ℝ}

theorem Tune.window (s : Tune h u b C L H) (hx : x ∈ span)
    (big : L u ≤ frame h C x t L H) : 4*x-3+2*h < t ∧ t < 4*x-1 := by
  have p := s.hp
  have q := s.hq
  have l : 0 ≤ x := le_of_lt (lt_of_not_ge (fun k => not_lt_of_ge big (s.left hx k t)))
  have m : x < 1-h := lt_of_not_ge fun k => not_lt_of_ge big (s.at_end hx k t)
  have bad (z : ℝ) (e : outside h x z)
      (a : (z ≤ t ∧ 2*C*H x ≤ z) ∨ (t ≤ z ∧ z ≤ 2*C*H x)) : False := by
    have k := mul_le_mul_of_nonneg_left (dual_clamp s.cp a) p.le
    have w := s.at_side hx l e
    unfold frame at big w
    linarith only [k,big,w]
  constructor
  · apply lt_of_not_ge
    intro z
    apply bad _ (Or.inr rfl) (Or.inr ⟨z,?_⟩)
    rcases le_total 0 (H x) with a|a
    · linarith [s.Hlo hx,mul_le_mul_of_nonneg_right s.cl a]
    · linarith [s.Hlo hx,mul_le_mul_of_nonpos_right s.cap a,hx.2]
  · apply lt_of_not_ge
    intro z
    apply bad _ (Or.inl rfl) (Or.inl ⟨z,?_⟩)
    have w : h*x^2 ≤ x/4 := by
      nlinarith only [mul_le_mul_of_nonneg_right q (sq_nonneg x),hx.2,l]
    rcases le_total 0 (H x) with a|a
    · linarith [s.Hhi hx l,mul_le_mul_of_nonneg_right s.cap a]
    · linarith [s.Hhi hx l,mul_le_mul_of_nonpos_right s.cl a]

theorem Tune.touch_only (s : Tune h u b C L H) (hx : x ∈ span)
    (big : L u ≤ L x*(1-b*h*x^2)+h*dualTerm C t (H x)) :
    x = u ∧ t = -(2*b*u) := by
  have p := s.hp
  have w : x = u := by
    by_contra a
    have r := s.maximum hx a
    unfold J at r
    linarith only [r,big,mul_le_mul_of_nonneg_left (dual_le s.cp t (H x)) p.le]
  subst x
  have g : C*(H u)^2 ≤ dualTerm C t (H u) := by
    have k : H u = -u*L u := by linarith [s.root]
    apply le_of_mul_le_mul_left _ p
    rw [k] at big ⊢
    linarith only [big,congrArg (fun z => z*(h*u^2*L u)) s.rel]
  refine ⟨rfl,?_⟩
  rw [dual_eq s.cp _ _ g]
  linarith only [congrArg (fun z => C*z) s.root,congrArg (fun z => z*u) s.rel]

def capD (h x : ℝ) := (1+2*h)*(1+(2-4*h)*h*x^2)
def capN (h x : ℝ) := (1+2*h*x)^2
def capQ (h x : ℝ) := capN h x/capD h x
lemma capDp (p : 0 < h) (q : h ≤ 1/4) (x : ℝ) : 0 < capD h x := by
  have : 0 < 2-4*h := by linarith
  unfold capD;positivity
lemma qcap (p : 0 < h) (q : h ≤ 1/4) (hx : x ∈ span) : capQ h x ≤ 1+h := by
  unfold capQ
  rw [div_le_iff₀ (capDp p q x)]
  exact sub_nonneg.mp (Bern.ratioCap h x p.le q hx.1 hx.2)
lemma exterior_clear (p : 0 < h) (q : h ≤ 1/4) (hx : x ∈ span) :
    (1-2*h)*(1+2*h*x)*capQ h x + h*(1+3*h/2)*(1/2-x+capQ h x)^2 < 1+3*h/8 := by
  have d := capDp p q x
  have k : 0 ≤ (1+(3/8-1/10000)*h)*(capD h x)^2 -
       (1-2*h)*(1+2*h*x)*capN h x*capD h x -
        h*(1+3*h/2)*((1/2-x)*capD h x+capN h x)^2 := Bern.exterior h x p.le q hx.1 hx.2
  apply lt_of_le_of_lt _ (show 1+(3/8-1/10000)*h < 1+3*h/8 by linarith)
  unfold capQ
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos d)
  rw [show ((1-2*h)*(1+2*h*x)*(capN h x / capD h x)+
       h*(1+3*h/2)*(1/2-x+capN h x / capD h x)^2)*(capD h x)^2 =
       (1-2*h)*(1+2*h*x)*capN h x*capD h x+
       h*(1+3*h/2)*((1/2-x)*capD h x+capN h x)^2 by field_simp;ring]
  linarith only [k]

lemma Tune.outer (s : Tune h u b C L H) (hx : x ∈ span) {Q : ℝ}
    (q : Q ≤ capQ h x) (neg : H x-Q ≤ 0) :
    (1-2*h)*(1+2*h*x)*Q+h*C*(H x-Q)^2 < L u := by
  have p := s.hp
  have d := s.hq
  have m := mul_le_mul_of_nonneg_left q (mul_nonneg
    (show 0 ≤ 1-2*h by linarith) ((s.pos _ hx).le.trans (s.top _ hx)))
  have a : (H x-Q)^2 ≤ (1/2-x+capQ h x)^2 := by
    rw [← neg_sq (H x-Q)]
    exact pow_le_pow_left₀ (by linarith) (by linarith [s.Hlo hx]) _
  have k := mul_le_mul (mul_le_mul_of_nonneg_left s.cu p.le) a (sq_nonneg _) (by positivity)
  exact (add_le_add m k).trans_lt ((exterior_clear p d hx).trans_le s.peak)

lemma Tune.step (s : Tune h u b C L H) (hx : x ∈ span) {d y q : ℝ}
    (large : 2 ≤ d) (lo : x-1/2-(d-1)*(5/4) ≤ y) (up : q ≤ 5/4) :
    0 ≤ 4*(d-x)+C*(y+(y-q)) := by
  rcases le_total 0 (y+(y-q)) with a|a
  · linarith [hx.2,mul_nonneg s.cp.le a]
  · linarith [hx.2,mul_le_mul_of_nonpos_right s.cap a]
end Noisy.All
end
end Part18

/-! ## 19. Bin -/
section Part19
noncomputable section
namespace Noisy.All
open Set

/-- The binomial quantities are defined by the actual product probability
and directional derivative of the count table. -/
def F (n j : ℕ) (p : ℝ) := avg (cut n j) (fun _ => p)
def Z (n j : ℕ) (p : ℝ) := F n j p - F n (j+1) p
def V (n j : ℕ) (p d : ℝ) := vel (cut n j) (fun _ => p) (fun _ => d)
def bin (n j : ℕ) (p : ℝ) := (n.choose j:ℝ)*p^j*(1-p)^(n-j)

variable {n j : ℕ}
lemma c0 (n : ℕ) (p : ℝ) : F n 0 p = 1 := by
  simp [F,avg,row,cut,mu_sum]
lemma c0V (n : ℕ) (p d : ℝ) : V n 0 p d = 0 := by
  have k : HasDerivAt (fun x => F n 0 (p+x*d)) (V n 0 p d) (0:ℝ) := by
    have h := der_ray (cut n 0) (fun _ => p) (fun _ => d)
    exact h
  simp only [c0] at k
  exact k.unique (hasDerivAt_const _ _)
lemma off (e : n < j) (p : ℝ) : F n j p = 0 := by
  have v (b : Word n) : ¬j ≤ count b := by have := count_le b;omega
  simp [F,avg,row,cut,v]

lemma child_true (n j : ℕ) : child (cut (n+1) (j+1)) true = cut n j := by
  funext b
  simp [cut,child,count_cons,Nat.add_comm]
lemma child_false (n j : ℕ) : child (cut (n+1) (j+1)) false = cut n (j+1) := by
  funext b
  simp [cut,child,count_cons]
lemma flat (n : ℕ) (p : ℝ) : (fun _ : Fin (n+1) => p) = Fin.cons p (fun _ : Fin n => p) := by
  funext i;cases i using Fin.cases <;> simp
lemma Frec (n j : ℕ) (p : ℝ) :
    F (n+1) (j+1) p = p*F n j p+(1-p)*F n (j+1) p := by
  unfold F
  rw [flat n p,avg_cons,child_true,child_false]
lemma Zrec (n j : ℕ) (p : ℝ) :
    Z (n+1) (j+1) p = p*Z n j p+(1-p)*Z n (j+1) p := by
  unfold Z
  rw [Frec,Frec];ring
lemma Z0 (n : ℕ) (p : ℝ) : Z (n+1) 0 p = (1-p)*Z n 0 p := by
  unfold Z
  rw [c0,Frec,c0];ring
lemma Vrec (n j : ℕ) (p d : ℝ) :
    V (n+1) (j+1) p d = d*Z n j p+p*V n j p d+(1-p)*V n (j+1) p d := by
  unfold V Z F
  rw [flat n p,flat n d,vel_cons,child_true,child_false]

lemma Z_bin (n j : ℕ) (p : ℝ) : Z n j p = bin n j p := by
  induction n generalizing j with
  | zero =>
    cases j with
    | zero => simp [Z,c0,off (by decide : 0 < 1),bin]
    | succ j =>
      unfold Z bin
      rw [off (by omega),off (by omega),Nat.choose_eq_zero_of_lt (by omega)]
      simp
  | succ n ih =>
    cases j with
    | zero => rw [Z0,ih];simp [bin,pow_succ];ring
    | succ j =>
      by_cases a : n < j
      · unfold Z bin
        rw [off (by omega),off (by omega),Nat.choose_eq_zero_of_lt (by omega)]
        simp
      rw [Zrec,ih,ih]
      unfold bin
      rw [Nat.choose_succ_succ,Nat.cast_add,Nat.succ_sub_succ_eq_sub,pow_succ]
      rcases (Nat.le_of_not_lt a).eq_or_lt with e|e
      · subst j;rw [Nat.choose_eq_zero_of_lt (by omega : n < n+1)];simp;ring
      · rw [show (1-p)^(n-j) = (1-p)^(n-(j+1))*(1-p) by
          rw [← pow_succ,show n-(j+1)+1=n-j by omega]]
        ring

lemma VZ (n j : ℕ) (p d : ℝ) : V (n+1) (j+1) p d = (n+1:ℝ)*d*Z n j p := by
  induction n generalizing j with
  | zero =>
    rw [Vrec]
    have z (i : ℕ) : V 0 i p d = 0 := by simp [V,vel,rowD]
    rw [z,z];simp
  | succ n ih =>
    rw [Vrec,ih,Nat.cast_succ]
    cases j with
    | zero => rw [Z0,c0V];ring
    | succ j => rw [Zrec,ih];ring

lemma Fder (n j : ℕ) (p : ℝ) : HasDerivAt (F n j) (V n j p 1) p :=
  der_avg (cut n j) (z:=fun _ x => x) (fun _ => hasDerivAt_id' p)

lemma count_dual (b : Word n) : count (fun i => !(b i)) + count b = n := by
  unfold count
  rw [← Finset.sum_add_distrib]
  have w (i) : (!(b i)).toNat+(b i).toNat = 1 := by cases b i <;> rfl
  simp [w]
lemma dual_cut (n j : ℕ) (_hj : j ≤ n+1) : dual (cut n j) = cut n (n+1-j) := by
  funext b
  have t := count_dual b
  apply Bool.eq_iff_iff.mpr
  simp [dual,cut];omega

lemma Fdual (n j : ℕ) (hj : j ≤ n+1) (p : ℝ) :
    F n (n+1-j) p = 1-F n j (1-p) := by
  unfold F;rw [← dual_cut _ _ hj,avg_dual]
lemma Vdual (n j : ℕ) (hj : j ≤ n+1) (p d : ℝ) :
    V n (n+1-j) p d = V n j (1-p) d := by
  have a : HasDerivAt (fun x => F n (n+1-j) (p+x*d)) (V n (n+1-j) p d) 0 :=
    der_ray (cut n (n+1-j)) (fun _ => p) (fun _ => d)
  have b : HasDerivAt (fun x => F n j (1-p+x*d)) (V n j (1-p) d) 0 :=
    der_ray (cut n j) (fun _ => 1-p) (fun _ => d)
  have b' : HasDerivAt (fun x => F n j (1-p+x*d)) (V n j (1-p) d) (-(0:ℝ)) := by simpa using b
  have c := (b'.comp (0:ℝ) (show HasDerivAt (fun x : ℝ => -x) (-1) 0 from (hasDerivAt_id' _).neg)).const_sub (1:ℝ)
  simp only [Function.comp_def,neg_mul,mul_neg,mul_one,neg_neg] at c
  have e : (fun x : ℝ => F n (n+1-j) (p+x*d)) = fun x => 1-F n j (1-p+-(x*d)) := by
    funext x
    rw [Fdual n j hj]
    congr 2
    ring
  rw [e] at a
  exact a.unique c
end Noisy.All
end
end Part19

/-! ## 20. BinSteps -/
section Part20
noncomputable section
namespace Noisy.All
open Set

variable {n j : ℕ}
lemma Zpos {p : ℝ} (a : InUnit p) (n j : ℕ) : 0 ≤ Z n j p := by
  rw [Z_bin]
  unfold bin
  have := a.1
  have := sub_nonneg.mpr a.2
  positivity
lemma Zstep (e : j < n) (p : ℝ) :
    (j+1:ℝ)*(1-p)*Z n (j+1) p = (n-j:ℝ)*p*Z n j p := by
  cases n with
  | zero => omega
  | succ n =>
    have h : (n+1).choose (j+1)*(j+1) = (n+1).choose j*(n+1-j) := by
      rw [← Nat.succ_mul_choose_eq,← Nat.choose_mul_succ_eq,Nat.mul_comm]
    have c := congrArg (Nat.cast : ℕ → ℝ) h
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub e.le,Nat.cast_add,Nat.cast_one] at c
    rw [Z_bin,Z_bin]
    unfold bin
    rw [pow_succ,show (1-p)^(n+1-j) = (1-p)^(n+1-(j+1))*(1-p) by
      rw [← pow_succ,show n+1-(j+1)+1=n+1-j by omega]]
    linarith only [congrArg (fun z => z*p*p^j*(1-p)^(n+1-(j+1))*(1-p)) c]

lemma Vstep (n j : ℕ) (p : ℝ) :
    V n j p (4*p*(1-p))-V n (j+1) p (4*p*(1-p)) = 4*((j:ℝ)-n*p)*Z n j p := by
  have a : center (fun _ : Fin n => p) = (n:ℝ)*p := by simp [center]
  have b : moment (cut n j) (fun _ => p) - moment (cut n (j+1)) (fun _ => p) =
      (j:ℝ)*Z n j p := by
    unfold moment Z F avg
    rw [← Finset.sum_sub_distrib,← Finset.sum_sub_distrib,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro w _
    rcases lt_trichotomy (count w) j with l|l|l
    · simp [row,cut,show ¬j ≤ count w by omega,show ¬j+1 ≤ count w by omega]
    · simp [row,cut,l]; ring
    · simp [row,cut,l.le,show j+1 ≤ count w by omega]
  have v (i : ℕ) : V n i p (4*p*(1-p)) =
      4*(moment (cut n i) (fun _ => p) - n*p*F n i p) := by
    unfold V F
    rw [← a]
    exact common_vel _ _ _
  rw [v,v]
  unfold Z at *
  linarith only [b]

lemma Bern_lower (k : ℕ) {r : ℝ} (_a : 0 ≤ r) (b : r ≤ 1) :
    1-(k:ℝ)*r ≤ (1-r)^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,Nat.cast_succ]
    linarith only [mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr b),
      show 0 ≤ (k:ℝ)*r^2 by positivity]

lemma Bern_upper (k : ℕ) {r : ℝ} (a : 0 ≤ r) (b : r ≤ 1) :
    (1-r)^k ≤ 1-(k:ℝ)*r+(k:ℝ)*(k-1:ℝ)/2*r^2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,Nat.cast_succ]
    have t : 0 ≤ (k:ℝ)*((k:ℝ)-1) := by
      cases k
      · simp
      rw [Nat.cast_succ];nlinarith
    linarith only [mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr b),
      mul_nonneg t (show 0 ≤ r^3 by positivity)]

lemma Bern_inv (k : ℕ) {r : ℝ} (_a : 0 ≤ r) (b : r ≤ 1) :
    (1-r)^k*(1+(k:ℝ)*r) ≤ 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,Nat.cast_succ]
    have := sub_nonneg.mpr b
    linarith only [ih,show 0 ≤ (1-r)^k*((k:ℝ)+1)*r^2 by positivity]
end Noisy.All
end
end Part20

/-! ## 21. Central -/
section Part21
noncomputable section
namespace Noisy.All
open Set

def central (m : ℕ) : ℝ := ((2*m).choose m:ℝ)*(1/2:ℝ)^(2*m)
def unitP (h x : ℝ) := 1/2+h*x
def ell (m : ℕ) (h x : ℝ) := (1+2*h*x)*(denom h x)^(m-1)
def tail (m : ℕ) (h B x : ℝ) := (F (2*m) (m+1) (unitP h x)-1/2)/B

structure Kind (m : ℕ) (h B : ℝ) : Prop where
  m2 : 2 ≤ m
  scale : 2*(m:ℝ)*h = 1
  coin : central m = B

variable {m : ℕ} {h B x : ℝ}
lemma central_pos (m : ℕ) : 0 < central m := by
  have j := Nat.choose_pos (show m ≤ 2*m by omega)
  unfold central;positivity
lemma central_Z (m : ℕ) : Z (2*m) m (1/2) = central m := by
  rw [Z_bin]
  unfold bin central
  rw [show (1:ℝ)-1/2=1/2 by norm_num,show 2*m-m=m by omega,
    mul_assoc,← pow_add,show m+m=2*m by omega]
lemma central_split (k : ℕ) :
    ((2*k+2).choose (k+1):ℝ) = 2*((2*k+1).choose (k+1):ℝ) := by
  have t := Nat.choose_mul_succ_eq (2*k+1) (k+1)
  rw [show 2*k+1+1-(k+1)=k+1 by omega] at t
  have d := congrArg (Nat.cast : ℕ → ℝ) t
  rw [Nat.cast_mul,Nat.cast_mul] at d
  push_cast at d ⊢
  apply mul_right_cancel₀ (show (k:ℝ)+1 ≠ 0 by positivity)
  linarith only [d]

lemma central_rec (k : ℕ) :
    (2*(k:ℝ)+2)*central (k+1) = (2*k+1:ℝ)*central k := by
  have t := Nat.succ_mul_choose_eq (2*k) k
  have d := congrArg (Nat.cast : ℕ → ℝ) t
  rw [Nat.cast_mul,Nat.cast_mul] at d
  push_cast at d
  unfold central
  rw [show 2*(k+1)=2*k+2 by omega,central_split,pow_add]
  linarith only [congrArg (fun z => z*(1/2:ℝ)^(2*k)) d]

lemma central_bounds (m : ℕ) (p : 1 ≤ m) :
    1/2 ≤ 2*(m:ℝ)*(central m)^2 ∧ (2*(m:ℝ)+2/3)*(central m)^2 ≤ 2/3 := by
  induction m, p using Nat.le_induction with
  | base => norm_num [central,Nat.choose]
  | succ m _ ih =>
    have e := congrArg (fun z : ℝ => z^2) (central_rec m)
    rw [Nat.cast_succ]
    constructor
    · apply le_of_mul_le_mul_left _ (show 0 < (2*(m:ℝ)+2)^2 by positivity)
      have k := mul_le_mul_of_nonneg_left ih.1 (show 0 ≤ (2*(m:ℝ)+2)^2 by positivity)
      have w := congrArg (fun z => z*(2*(m:ℝ)+2)) e
      have q : 0 ≤ (2*(m:ℝ)+2)*(central m)^2 := by positivity
      linear_combination k - w + q
    · apply le_of_mul_le_mul_left _ (show 0 < (2*(m:ℝ)+2)^2 by positivity)
      have k := mul_le_mul_of_nonneg_left ih.2 (show 0 ≤ (2*(m:ℝ)+2)^2 by positivity)
      have w := congrArg (fun z => z*(2*(m:ℝ)+2+2/3)) e
      linarith only [k,w,show 0 ≤ (m:ℝ)*(central m)^2 by positivity]
lemma Kind.mp (k : Kind m h B) : (2:ℝ) ≤ m := by exact_mod_cast k.m2
lemma Kind.hp (k : Kind m h B) : 0 < h := by
  by_contra! a
  have z := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 2*(m:ℝ) by positivity) a
  linarith only [k.scale,z]
lemma Kind.hq (k : Kind m h B) : h ≤ 1/4 := by
  linarith only [k.scale,mul_le_mul_of_nonneg_right k.mp k.hp.le]
lemma Kind.bp (k : Kind m h B) : 0 < B := k.coin ▸ central_pos m
lemma Kind.upper (k : Kind m h B) : B^2 ≤ 2/3*h := by
  have t := (central_bounds m (by have := k.m2;omega)).2
  rw [k.coin] at t
  linarith only [mul_le_mul_of_nonneg_right t k.hp.le,
    congrArg (fun z => z*B^2) k.scale,mul_nonneg k.hp.le (sq_nonneg B)]
lemma Kind.lower (k : Kind m h B) : h/2 ≤ B^2 := by
  have t := (central_bounds m (by have := k.m2;omega)).1
  rw [k.coin] at t
  linarith only [mul_le_mul_of_nonneg_right t k.hp.le,
    congrArg (fun z => z*B^2) k.scale]
lemma pu (hp : 0 < h) (hq : h ≤ 1/4) (hx : x ∈ span) :
    1/4 ≤ unitP h x ∧ unitP h x ≤ 3/4 := by
  unfold unitP;constructor <;> nlinarith [hx.1,hx.2]
lemma Kind.pu (k : Kind m h B) (hx : x ∈ span) : InUnit (unitP h x) := by
  obtain ⟨l,u⟩ := All.pu k.hp k.hq hx
  constructor <;> linarith
lemma Kind.dp (k : Kind m h B) (hx : x ∈ span) : 0 < denom h x :=
  lt_of_lt_of_le (by norm_num) (denom_bounds k.hp.le k.hq hx).1
lemma Kind.ep (k : Kind m h B) (hx : x ∈ span) : 0 < ell m h x := by
  have l := (All.pu k.hp k.hq hx).1
  unfold unitP at l
  unfold ell
  exact mul_pos (by linarith) (pow_pos (k.dp hx) _)

lemma Kind.at0 (k : Kind m h B) : tail m h B 0 = -1/2 := by
  have t := Fdual (2*m) m (by omega) (1/2)
  rw [show 2*m+1-m=m+1 by omega,show (1:ℝ)-1/2=1/2 by norm_num] at t
  have d := central_Z m
  rw [k.coin] at d
  unfold Z at d
  unfold tail unitP
  rw [mul_zero,add_zero,div_eq_iff k.bp.ne']
  linarith
end Noisy.All
end
end Part21

/-! ## 22. Instantiate -/
section Part22
noncomputable section
namespace Noisy.All
open Set

variable {m : ℕ} {h B x : ℝ}
lemma pow2_cancel (k : ℕ) : (1/2:ℝ)^(2*k)*4^k = 1 := by
  rw [pow_mul,← mul_pow]
  norm_num
lemma Kind.Zmid (k : Kind m h B) (x : ℝ) :
    Z (2*m-1) m (unitP h x) = B*ell m h x := by
  have e : denom h x = 4*unitP h x*(1-unitP h x) := by unfold denom unitP;ring
  have j : 1+2*h*x = 2*unitP h x := by unfold unitP;ring
  rcases m with _|i
  · have := k.m2;omega
  rw [Z_bin,← k.coin]
  unfold bin ell central
  rw [e,j,show 2*(i+1)=2*i+2 by omega,
    show 2*i+2-1=2*i+1 by omega,show 2*i+1-(i+1)=i by omega,
    show i+1-1=i by omega,central_split,pow_add (1/2:ℝ) (2*i) 2,pow_succ (unitP h x) i,
    mul_pow,mul_pow]
  have t := congrArg (fun z : ℝ => z*((2*i+1).choose (i+1):ℝ)*(unitP h x)^(i+1)*
    (1-unitP h x)^i) (pow2_cancel i)
  rw [pow_succ (unitP h x) i] at t
  linarith only [t]
lemma Kind.Vmid (k : Kind m h B) (x d : ℝ) :
    V (2*m) (m+1) (unitP h x) d = 2*(m:ℝ)*B*ell m h x*d := by
  have z := k.m2
  have a := VZ (2*m-1) m (unitP h x) d
  rw [k.Zmid,show ((2*m-1:ℕ):ℝ)+1=((2*m-1+1:ℕ):ℝ) by simp,
    show 2*m-1+1=2*m by omega,Nat.cast_mul,Nat.cast_ofNat] at a
  linarith only [a]
lemma Kind.tail_der (k : Kind m h B) (x : ℝ) :
    HasDerivAt (tail m h B) (ell m h x) x := by
  have d : HasDerivAt (unitP h) h x := by
    unfold unitP
    simpa only [mul_one] using (((hasDerivAt_id' x).const_mul h).const_add (1/2:ℝ))
  have s := (((Fder (2*m) (m+1) (unitP h x)).comp x d).sub_const (1/2:ℝ)).div_const B
  rw [k.Vmid,show 2*(m:ℝ)*B*ell m h x*1*h/B=ell m h x by
    rw [div_eq_iff k.bp.ne'];linarith only [congrArg (fun z => z*B*ell m h x) k.scale]] at s
  exact s

lemma Kind.ell_der (k : Kind m h B) (hx : x ∈ span) :
    HasDerivAt (ell m h) (h*ell m h x*g h x/denom h x) x := by
  have d1 : HasDerivAt (fun t => 1+2*h*t) (2*h) x := by
    simpa using (((hasDerivAt_id' x).const_mul (2*h)).const_add (1:ℝ))
  have d2 : HasDerivAt (denom h) (-8*h^2*x) x := by
    convert ((((hasDerivAt_id' x).pow 2).const_mul (4*h^2)).const_sub (1:ℝ)) using 1
    ring
  have a := d1.mul (d2.pow (m-1))
  convert a using 1
  rw [div_eq_iff (k.dp hx).ne']
  have e := k.m2
  rw [Nat.cast_sub (by omega : 1 ≤ m),Nat.cast_one]
  unfold ell
  have r : denom h x^(m-1) = denom h x^(m-1-1)*denom h x := by
    rw [← pow_succ,show m-1-1+1=m-1 by omega]
  rw [r]
  have g1 : h*(1+2*h*x)*g h x =
      2*h*denom h x+(1+2*h*x)*((m:ℝ)-1)*(-8*h^2*x) := by
    unfold denom g
    linarith only [congrArg (fun z => z*(4*h*x*(1+2*h*x))) k.scale]
  linarith only [congrArg (fun z => z*denom h x^(m-1-1)*denom h x) g1]

lemma Kind.scale2 (k : Kind m h B) : (m:ℝ)*h = 1/2 := by linarith [k.scale]
lemma Kind.form (k : Kind m h B) :
    Shape h (ell m h) (tail m h B) := by
  refine ⟨k.hp,k.hq,fun _ hx => k.ep hx,fun _ hx => k.ell_der hx,fun x _ => k.tail_der x,k.at0,
    ?_,?_,?_⟩
  · intro x hx
    have a := (All.pu k.hp k.hq hx).1
    unfold unitP at a
    apply mul_le_mul_of_nonneg_left _ (show 0 ≤ 1+2*h*x by linarith)
    have e := k.m2
    have d := Bern_lower (m-1) (show 0 ≤ 4*h^2*x^2 by positivity)
      (show 4*h^2*x^2 ≤ 1 by have := k.dp hx;unfold denom at this;linarith)
    rw [Nat.cast_sub (by omega : 1 ≤ m),Nat.cast_one] at d
    unfold denom
    linarith only [d,congrArg (fun z => z*h*x^2) k.scale]
  · intro x hx
    have l := (All.pu k.hp k.hq hx).1
    unfold unitP at l
    exact mul_le_of_le_one_right (by linarith) (pow_le_one₀ (k.dp hx).le
      (denom_bounds k.hp.le k.hq hx).2)
  · intro x hx
    have l := (All.pu k.hp k.hq hx).1
    unfold unitP at l
    have j := k.m2
    unfold gain ell
    rw [mul_left_comm,← pow_succ',show m-1+1=m by omega]
    apply mul_le_mul_of_nonneg_left _ (show 0 ≤ 1+2*h*x by linarith)
    have e := Bern_upper m (show 0 ≤ 4*h^2*x^2 by positivity)
      (show 4*h^2*x^2 ≤ 1 by have := k.dp hx;unfold denom at this;linarith)
    unfold denom
    linarith only [e,congrArg (fun z => z*h*x^2) k.scale2,
      congrArg (fun z => z*h^3*x^4) k.scale2,
      congrArg (fun z => z^2*h^2*x^4) k.scale2]
end Noisy.All
end
end Part22

/-! ## 23. Layer -/
section Part23
noncomputable section
namespace Noisy.All
open Set

variable {m d : ℕ} {h B x : ℝ}
/-- Offsets d start at 0 for the middle (tie) layer. -/
def Q (m : ℕ) (h B : ℝ) (d : ℕ) (x : ℝ) := Z (2*m) (m+d) (unitP h x)/B
def Y (m : ℕ) (h B : ℝ) (d : ℕ) (x : ℝ) := (F (2*m) (m+d) (unitP h x)-1/2)/B
def G (m : ℕ) (h B : ℝ) (d : ℕ) (x : ℝ) := h*V (2*m) (m+d) (unitP h x)
    (4*unitP h x*(1-unitP h x))/B

lemma Ynext (m d : ℕ) (h B x : ℝ) :
    Y m h B (d+1) x = Y m h B d x - Q m h B d x := by
  unfold Y Q Z
  rw [← Nat.add_assoc];ring
lemma Kind.Gnext (k : Kind m h B) (x : ℝ) (d : ℕ) :
    G m h B (d+1) x = G m h B d x - 4*h*((d:ℝ)-x)*Q m h B d x := by
  have t := Vstep (2*m) (m+d) (unitP h x)
  have a : ((m+d:ℕ):ℝ)-((2*m:ℕ):ℝ)*unitP h x = (d:ℝ)-x := by
    unfold unitP
    push_cast
    linarith only [congrArg (fun z => z*x) k.scale]
  rw [a] at t
  unfold G Q
  rw [← Nat.add_assoc]
  have j := k.bp
  field_simp
  linarith only [congrArg (fun z => z*h) t,t]
lemma Kind.G1 (k : Kind m h B) (x : ℝ) :
    G m h B 1 x = gain h (ell m h) x := by
  unfold G gain
  rw [k.Vmid,div_eq_iff k.bp.ne',
    show 4*unitP h x*(1-unitP h x) = denom h x by unfold unitP denom;ring]
  linarith only [congrArg (fun z => z*B*ell m h x*denom h x) k.scale]

lemma Kind.Q1 (k : Kind m h B) (x : ℝ) :
    (1+2*h)*Q m h B 1 x = (1+2*h*x)*ell m h x := by
  have a := k.m2
  have s := Nat.succ_mul_choose_eq (2*m-1) m
  rw [show (2*m-1).succ=2*m by omega] at s
  have w := congrArg (Nat.cast : ℕ → ℝ) s
  rw [Nat.cast_mul,Nat.cast_mul] at w
  push_cast at w
  have e : ((m:ℝ)+1)*Z (2*m) (m+1) (unitP h x) =
      2*m*unitP h x * Z (2*m-1) m (unitP h x) := by
    rw [Z_bin,Z_bin]
    unfold bin
    rw [show 2*m-(m+1)=2*m-1-m by omega,pow_succ]
    linarith only [congrArg (fun z => z*(unitP h x)^m*unitP h x*(1-unitP h x)^(2*m-1-m)) w]
  rw [k.Zmid] at e
  unfold Q
  rw [← mul_div_assoc,div_eq_iff k.bp.ne']
  have b := congrArg (fun z => z*(Z (2*m) (m+1) (unitP h x))) k.scale
  have c := congrArg (fun z => z*unitP h x*B*ell m h x) k.scale
  rw [show 1+2*h*x = 2*unitP h x by unfold unitP;ring]
  linear_combination 2*h*e - b + 2*c

lemma Kind.Qcap (k : Kind m h B) (hx : x ∈ span) : Q m h B 1 x ≤ capQ h x := by
  have j := k.m2
  have p := k.hp
  have r := Bern_inv (m-1) (show 0 ≤ 4*h^2*x^2 by positivity)
    (show 4*h^2*x^2 ≤ 1 by have := k.dp hx;unfold denom at this;linarith)
  rw [Nat.cast_sub (by omega : 1 ≤ m),Nat.cast_one,
    show ((m:ℝ)-1)*(4*h^2*x^2) = (2-4*h)*h*x^2 by
      linarith only [congrArg (fun z => z*h*x^2) k.scale]] at r
  unfold capQ
  rw [le_div_iff₀ (capDp p k.hq x)]
  unfold capD capN
  rw [← mul_assoc,mul_comm (Q _ _ _ _ _),k.Q1]
  unfold ell denom
  linarith only [mul_le_mul_of_nonneg_left r (sq_nonneg (1+2*h*x))]
lemma Kind.Hneg (k : Kind m h B) (hx : x ∈ span) : tail m h B x - Q m h B 1 x ≤ 0 := by
  rcases le_total x 0 with l|l
  · have w := (k.form.diff hx span_zero l).1
    rw [k.at0] at w
    have r : 0 ≤ Q m h B 1 x := div_nonneg (Zpos (k.pu hx) _ _) k.bp.le
    linarith
  have p := k.hp
  have r := k.hq
  have i : x ≤ Q m h B 1 x := by
    apply le_of_mul_le_mul_left _ (show 0 < 1+2*h by positivity)
    rw [k.Q1]
    nlinarith only [hx.2,mul_le_mul_of_nonneg_left (k.form.L1 hx l)
      (show 0 ≤ 1+2*h*x by positivity)]
  linarith [k.form.Hhi hx l,mul_le_mul_of_nonneg_left (span_sq hx) p.le]
lemma Kind.G2 (k : Kind m h B) (x : ℝ) :
    G m h B 2 x = (1-2*h)*(1+2*h*x)*Q m h B 1 x := by
  rw [k.Gnext x 1,k.G1,Nat.cast_one]
  unfold gain denom
  linarith only [congrArg (fun z => z*(1-2*h*x)) (k.Q1 x)]
end Noisy.All
end
end Part23

/-! ## 24. Far -/
section Part24
noncomputable section
namespace Noisy.All
open Set

variable {m d : ℕ} {h B u b C x : ℝ}
abbrev At (m : ℕ) (h B u b C : ℝ) := Tune h u b C (ell m h) (tail m h B)

lemma Kind.qnonneg (k : Kind m h B) (hx : x ∈ span) (d : ℕ) : 0 ≤ Q m h B d x :=
  div_nonneg (Zpos (k.pu hx) _ _) k.bp.le
lemma Kind.qdecr (k : Kind m h B) (hx : x ∈ span) (d1 : 1 ≤ d) :
    Q m h B (d+1) x ≤ Q m h B d x := by
  unfold Q
  apply div_le_div_of_nonneg_right _ k.bp.le
  rw [← Nat.add_assoc]
  by_cases a : m+d < 2*m
  · have p := (All.pu k.hp k.hq hx).2
    have r : 0 < 1-unitP h x := by linarith
    apply le_of_mul_le_mul_left _
      (mul_pos (show 0 < ((m+d:ℕ):ℝ)+1 by positivity) r)
    rw [Zstep a]
    apply mul_le_mul_of_nonneg_right _ (Zpos (k.pu hx) _ _)
    have d0 : (1:ℝ) ≤ d := by exact_mod_cast d1
    have e := mul_le_mul_of_nonneg_left hx.2 (show 0 ≤ (2*(m:ℝ)+1)*h by have := k.hp;positivity)
    push_cast
    unfold unitP
    linarith only [e,k.scale,d0,k.hq]
  · have r := Zpos (k.pu hx) (2*m) (m+d)
    exact le_trans (le_of_eq (by unfold Z;rw [off (by omega),off (by omega)];ring)) r

lemma Kind.qsmall (k : Kind m h B) (hx : x ∈ span) (d1 : 1 ≤ d) :
    Q m h B d x ≤ 5/4 := by
  induction d, d1 using Nat.le_induction with
  | base => linarith [k.Qcap hx,qcap k.hp k.hq hx,k.hq]
  | succ d h ih => exact (k.qdecr hx h).trans ih

lemma Kind.yfloor (k : Kind m h B) (hx : x ∈ span) (d1 : 1 ≤ d) :
    x-1/2-((d:ℝ)-1)*(5/4) ≤ Y m h B d x := by
  induction d, d1 using Nat.le_induction with
  | base =>
    rw [Nat.cast_one,sub_self,zero_mul,sub_zero]
    exact k.form.Hlo hx
  | succ d h ih =>
    rw [Ynext,Nat.cast_succ];linarith [k.qsmall hx h]

def relaxed (m : ℕ) (h B C : ℝ) (d : ℕ) (x : ℝ) :=
  G m h B d x+h*C*(Y m h B d x)^2

lemma Kind.far (k : Kind m h B) (s : At m h B u b C) (hx : x ∈ span) (d2 : 2 ≤ d) :
    relaxed m h B C d x < ell m h u := by
  induction d, d2 using Nat.le_induction with
  | base =>
    unfold relaxed
    rw [k.G2,Ynext _ 1]
    exact Tune.outer s hx (k.Qcap hx) (k.Hneg hx)
  | succ d e ih =>
    have a : (2:ℝ) ≤ d := by exact_mod_cast e
    have j : 1 ≤ d := by omega
    have r := Tune.step s hx a (k.yfloor hx j) (k.qsmall hx j)
    have w := mul_nonneg (mul_nonneg k.hp.le (k.qnonneg hx d)) r
    unfold relaxed at *
    rw [k.Gnext,Ynext]
    linarith only [ih,w]

def DS (n j : ℕ) (h B C x t : ℝ) :=
    h*V n j (unitP h x) (4*unitP h x*(1-unitP h x))/B+
    h*dualTerm C t ((F n j (unitP h x)-1/2)/B)

lemma Kind.force (k : Kind m h B) (s : At m h B u b C) (hx : x ∈ span)
    {j : ℕ} {t : ℝ} (hj : m < j) (big : ell m h u ≤ DS (2*m) j h B C x t) :
    j = m+1 ∧ 4*x-3+2*h < t ∧ t < 4*x-1 := by
  rcases (show m+1 ≤ j by omega).eq_or_lt with e|e
  · subst j
    refine ⟨rfl,Tune.window s hx ?_⟩
    unfold frame
    rw [← k.G1]
    exact big
  · let a := j-m
    have r := k.far s hx (show 2 ≤ a by unfold a;omega)
    have y : m+a=j := by unfold a;omega
    have v := mul_le_mul_of_nonneg_left (dual_le (Tune.cp s) t (Y m h B a x)) k.hp.le
    rw [← y] at big
    change ell m h u ≤ G m h B a x + h*dualTerm C t (Y m h B a x) at big
    unfold relaxed at r
    exfalso
    linarith only [r,v,big]

lemma span_neg (hx : x ∈ span) : -x ∈ span := ⟨by linarith [hx.2],by linarith [hx.1]⟩
lemma DS_dual (n j : ℕ) (hj : j ≤ n+1) (h B C x t : ℝ) :
    DS n (n+1-j) h B C (-x) (-t) = DS n j h B C x t := by
  unfold DS
  rw [Fdual _ _ hj,Vdual _ _ hj,
    show 1-unitP h (-x)=unitP h x by unfold unitP;ring,
    show unitP h (-x)=1-unitP h x by unfold unitP;ring]
  rw [show 4*(1-unitP h x)*unitP h x=4*unitP h x*(1-unitP h x) by ring]
  unfold dualTerm
  ring
end Noisy.All
end
end Part24

/-! ## 25. Move -/
section Part25
noncomputable section
namespace Noisy.All
open Set

def speedAt (a p : ℝ) := 1-a*(p-1/2)^2
def narrow (h : ℝ) := Icc (1/2-h) (1/2+h)
def moves (p d q e : ℝ) := ∀ A B : ℝ,
  A*p+B*d ≤ 0 ∨ A*p+B*d ≤ A ∨ A*p+B*d ≤ A*q+B*e
variable {n : ℕ} {a p q d e h : ℝ}
def run (t : ℝ) (f : Rule n) (x v : VectorR n) := vel f x v + t*avg f x
def value (a t : ℝ) (f : Rule n) (x : VectorR n) := run t f x (speedAt a ∘ x)

lemma speed4 (p : ℝ) : speedAt 4 p = 4*p*(1-p) := by unfold speedAt;ring
lemma speed_flip (a p : ℝ) : speedAt a (1-p) = speedAt a p := by unfold speedAt;ring
lemma moves_le (hp : InUnit p) (pd : 0 ≤ d) (le : d ≤ e) : moves p d p e := by
  intro A B
  rcases le_total 0 B with k|k
  · exact Or.inr (Or.inr (add_le_add_left (mul_le_mul_of_nonneg_left le k) _))
  have w := mul_nonpos_of_nonpos_of_nonneg k pd
  rcases le_total 0 A with j|j
  · exact Or.inr (Or.inl (by linarith [mul_le_mul_of_nonneg_left hp.2 j]))
  exact Or.inl (by linarith [mul_nonpos_of_nonpos_of_nonneg j hp.1])
lemma moves_left (xp : 0 ≤ p) (pq : p ≤ q) (top : q ≤ 1) (qp : 0 < q)
    (pd : 0 ≤ d) (de : q*d ≤ p*e) : moves p d q e := by
  intro A B
  rcases le_total 0 B with k|k
  · rcases le_or_gt (A*p+B*d) 0 with w|w
    · exact Or.inl w
    have r : 0 ≤ A*q+B*e := by
      rcases xp.eq_or_lt with l|l
      · exfalso;linarith only [mul_lt_mul_of_pos_left w qp,mul_le_mul_of_nonneg_left de k,
            congrArg (fun u => u*(A*q+B*e)) l]
      apply le_of_mul_le_mul_left _ l
      linarith only [mul_le_mul_of_nonneg_left w.le qp.le,mul_le_mul_of_nonneg_left de k]
    right;right
    apply le_of_mul_le_mul_left _ qp
    linarith only [mul_le_mul_of_nonneg_right pq r,mul_le_mul_of_nonneg_left de k]
  have w := mul_nonpos_of_nonpos_of_nonneg k pd
  rcases le_total 0 A with j|j
  · exact Or.inr (Or.inl (by linarith [mul_le_mul_of_nonneg_left (pq.trans top) j]))
  exact Or.inl (by linarith [mul_nonpos_of_nonpos_of_nonneg j xp])
lemma moves_flip (v : moves (1-p) d (1-q) e) : moves p d q e := by
  intro A B
  rcases v (-A) B with l|l|l
  · exact Or.inr (Or.inl (by linarith))
  · exact Or.inl (by linarith)
  exact Or.inr (Or.inr (by linarith))

lemma tangent (_hp : 0 < h) (hq : h ≤ 1/4) (aa : 4 ≤ a)
    (k : 1 ≤ a*h*(1-h)) (xp : 0 ≤ p) (pd : 0 ≤ speedAt a p)
    (l : p ≤ 1/2-h) : moves p (speedAt a p) (1/2-h) (speedAt a (1/2-h)) := by
  apply moves_left xp l (by linarith) (by linarith) pd
  have r : 0 ≤ a*(1/2-h)*(1/2-h-p)^2 :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) (sq_nonneg _)
  have j := mul_le_mul_of_nonneg_left k (sub_nonneg.mpr l)
  unfold speedAt
  linarith only [r,j]

lemma clamp_point (hp : 0 < h) (hq : h ≤ 1/4) (aa : 4 ≤ a)
    (k : 1 ≤ a*h*(1-h)) (xp : InUnit p) (pd : 0 ≤ speedAt a p) :
    ∃ q ∈ narrow h, moves p (speedAt a p) q (speedAt a q) := by
  rcases le_total p (1/2-h) with l|l
  · exact ⟨_,⟨le_rfl,by linarith⟩,tangent hp hq aa k xp.1 pd l⟩
  rcases le_total p (1/2+h) with r|r
  · exact ⟨p,⟨l,r⟩,moves_le xp pd le_rfl⟩
  refine ⟨1/2+h,⟨by linarith,le_rfl⟩,moves_flip ?_⟩
  rw [show 1-(1/2+h)=1/2-h by ring,← speed_flip a p,← speed_flip a (1/2+h),
    show 1-(1/2+h)=1/2-h by ring]
  exact tangent hp hq aa k (sub_nonneg.mpr xp.2) (by rw [speed_flip];exact pd) (by linarith)

lemma pin_bounds (hq : h ≤ 1/4) (px : p ∈ narrow h) : 1/4 ≤ p ∧ p ≤ 3/4 :=
  ⟨by linarith [px.1],by linarith [px.2]⟩
lemma pin_unit (hq : h ≤ 1/4) (px : p ∈ narrow h) : InUnit p :=
  ⟨by linarith [(pin_bounds hq px).1],by linarith [(pin_bounds hq px).2]⟩
lemma pin_speed (hp : 0 < h) (hq : h ≤ 1/4) (aa : 4 ≤ a)
    (bh : a*h ≤ 1+2*h) (px : p ∈ narrow h) :
    0 ≤ speedAt a p ∧ speedAt a p ≤ speedAt 4 p ∧ speedAt 4 p - speedAt a p ≤ 2*h*(1/2-h) := by
  have sq : (p-1/2)^2 ≤ h^2 := by nlinarith [px.1,px.2]
  have s := mul_le_mul_of_nonneg_left sq (show 0 ≤ a-4 by linarith)
  have j := mul_le_mul_of_nonneg_right bh hp.le
  have w := mul_le_mul_of_nonneg_left sq (show 0 ≤ a by linarith)
  unfold speedAt
  refine ⟨?_,?_,?_⟩
  · nlinarith
  · linarith only [mul_nonneg (sub_nonneg.mpr aa) (sq_nonneg (p-1/2))]
  · linarith only [j,s]
end Noisy.All
end
end Part25

/-! ## 26. Replace -/
section Part26
noncomputable section
namespace Noisy.All
open Set

variable {n : ℕ} {h a t : ℝ}
lemma replaced (i : Fin n) (t : ℝ) (f : Rule n) (x d : VectorR n)
    (q e : ℝ) (k : moves (x i) (d i) q e) :
    ∃ g, run t f x d ≤ run t g (Function.update x i q) (Function.update d i e) := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    let σ := Equiv.swap 0 i
    let u : VectorR n := fun j => x (σ j.succ)
    let v : VectorR n := fun j => d (σ j.succ)
    let r : Rule (n+1) := fun b => f (b ∘ σ.symm)
    let f0 := child r false
    let f1 := child r true
    have z : σ 0 = i := Equiv.swap_apply_left _ _
    have ne (j : Fin n) : σ j.succ ≠ i :=
      fun eq => Fin.succ_ne_zero j (σ.injective (eq.trans z.symm))
    have old (y : VectorR (n+1)) : y ∘ σ = Fin.cons (y i) (fun j : Fin n => y (σ j.succ)) := by
      funext j
      cases j using Fin.cases <;> simp [z]
    have new (y : VectorR (n+1)) (s : ℝ) :
        Function.update y i s ∘ σ = Fin.cons s (fun j : Fin n => y (σ j.succ)) := by
      funext j
      cases j using Fin.cases
      · change Function.update y i s (σ 0) = s
        rw [z,Function.update_self]
      · simp [ne]
    have init : run t f x d = run t r (Fin.cons (x i) u) (Fin.cons (d i) v) := by
      unfold run
      rw [← vel_perm σ f x d,← avg_perm σ f x,old,old d]
    have finish (g : Rule (n+1)) :
        run t g (Fin.cons q u) (Fin.cons e v) =
          run t (fun b => g (b ∘ σ)) (Function.update x i q) (Function.update d i e) := by
      let w : Rule (n+1) := fun b => g (b ∘ σ)
      have r : (fun b => w (b ∘ σ.symm)) = g := by
        funext b;unfold w;congr;funext j;simp
      unfold run
      have a := avg_perm σ w (Function.update x i q)
      have b := vel_perm σ w (Function.update x i q) (Function.update d i e)
      rw [r,new] at a
      rw [r,new,new d] at b
      exact congrArg₂ (· + ·) b (congrArg (fun p => t*p) a)
    have expand (y s : ℝ) :
        run t r (Fin.cons y u) (Fin.cons s v) =
          run t f0 u v + ((run t f1 u v - run t f0 u v)*y + (avg f1 u - avg f0 u)*s) := by
      unfold run
      rw [vel_cons,avg_cons]
      unfold f0 f1;ring
    have lift (g : Rule n) : run t (fun b : Word (n+1) => g (fun j => b j.succ)) (Fin.cons q u) (Fin.cons e v)
        = run t g u v := by
      have b (w : Bool) : child (fun b : Word (n+1) => g (fun j => b j.succ)) w = g := by
        funext a;simp [child]
      unfold run
      rw [vel_cons,avg_cons,b,b];ring
    rw [init,expand]
    rcases k (run t f1 u v - run t f0 u v) (avg f1 u - avg f0 u) with s|s|s
    · refine ⟨_,le_trans ?_ (finish (fun b => f0 (fun j => b j.succ))).le⟩
      rw [lift]
      linarith only [s]
    · refine ⟨_,le_trans ?_ (finish (fun b => f1 (fun j => b j.succ))).le⟩
      rw [lift]
      linarith only [s]
    refine ⟨_,le_trans ?_ (finish r).le⟩
    rw [expand]
    linarith only [s]

theorem transfer (f : Rule n) (x d y e : VectorR n) (t : ℝ)
    (w : ∀ i, moves (x i) (d i) (y i) (e i)) :
    ∃ g, run t f x d ≤ run t g y e := by
  suffices ∀ S : Finset (Fin n), ∃ g p q,
      (∀ i ∈ S, p i = y i ∧ q i = e i) ∧
      (∀ i ∉ S, p i = x i ∧ q i = d i) ∧ run t f x d ≤ run t g p q by
    obtain ⟨g,p,q,b,_,v⟩ := this Finset.univ
    rw [show p = y from funext fun i => (b i (Finset.mem_univ _)).1,
      show q = e from funext fun i => (b i (Finset.mem_univ _)).2] at v
    exact ⟨g,v⟩
  intro S
  induction S using Finset.induction_on with
  | empty => exact ⟨f,x,d,by simp,by simp,le_rfl⟩
  | @insert i S hi ih =>
    obtain ⟨g,p,q,b,c,v⟩ := ih
    obtain ⟨r,l⟩ := replaced i t g p q (y i) (e i) (by rw [(c i hi).1,(c i hi).2];exact w i)
    refine ⟨r,_,_,?_,?_,v.trans l⟩
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl|hj
      · simp
      have ne : j ≠ i := by rintro rfl;contradiction
      simpa [ne] using b j hj
    intro j hj
    simp only [Finset.mem_insert,not_or] at hj
    simpa [hj.1] using c j hj.2

lemma clamp_all (hp : 0 < h) (hq : h ≤ 1/4) (aa : 4 ≤ a) (k : 1 ≤ a*h*(1-h))
    (x : VectorR n) (f : Rule n) (t : ℝ)
    (hx : ∀ i, InUnit (x i)) (px : ∀ i, 0 ≤ speedAt a (x i)) :
    ∃ y : VectorR n, (∀ i, y i ∈ narrow h) ∧ ∃ g, value a t f x ≤ value a t g y := by
  choose y hy dy using fun i => clamp_point hp hq aa k (hx i) (px i)
  exact ⟨y,hy,transfer f x (speedAt a ∘ x) y (speedAt a ∘ y) t dy⟩
lemma relax_all (hp : 0 < h) (hq : h ≤ 1/4) (aa : 4 ≤ a) (bh : a*h ≤ 1+2*h)
    (x : VectorR n) (f : Rule n) (t : ℝ) (hx : ∀ i, x i ∈ narrow h) :
    ∃ g, value a t f x ≤ value 4 t g x := by
  apply transfer
  intro i
  have s := pin_speed hp hq aa bh (hx i)
  exact moves_le (pin_unit hq (hx i)) s.1 s.2.1
end Noisy.All
end
end Part26

/-! ## 27. Ranks -/
section Part27
noncomputable section
namespace Noisy.All
open Set

variable {n j m : ℕ} {h a x t : ℝ}
def pay (a t : ℝ) (p : VectorR n) (w : Word n) :=
  rowD p (speedAt a ∘ p) w + t*mu p w
def Ranked (a t : ℝ) (j : ℕ) (p : VectorR n) :=
  ∀ w, (j ≤ count w → 0 ≤ pay a t p w) ∧ (count w < j → pay a t p w ≤ 0)
def suite (n : ℕ) (h x : ℝ) := {p : VectorR n | (∀ i, p i ∈ narrow h) ∧ center p = x}

lemma value_sum (a t : ℝ) (f : Rule n) (p : VectorR n) :
    value a t f p = ∑ w, if f w then pay a t p w else 0 := by
  unfold value run vel avg
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro w _
  cases k : f w <;> simp [row,pay,k]
lemma Ranked.best {p : VectorR n} (r : Ranked a t j p) (f : Rule n) :
    value a t f p ≤ value a t (cut n j) p := by
  rw [value_sum,value_sum]
  apply Finset.sum_le_sum
  intro w _
  rcases le_or_gt j (count w) with k|k
  · cases e : f w <;> simp [cut,k,(r w).1 k]
  · cases e : f w <;> simp [cut,not_le.mpr k,(r w).2 k]

lemma common_pay (p : VectorR n) (w : Word n) (t : ℝ) :
    pay 4 t p w = mu p w * (4*((count w:ℝ)-center p)+t) := by
  have e : speedAt 4 ∘ p = common 4 p := funext fun i => speed4 _
  unfold pay;rw [e,common_row];ring
theorem count_rank (n : ℕ) (hq : h ≤ 1/4) (x t : ℝ) :
    ∃ j, j ≤ n+1 ∧ ∀ p ∈ suite n h x, Ranked 4 t j p := by
  obtain ⟨j,hj,k,l⟩ := locate n (x-t/4)
  refine ⟨j,hj,?_⟩
  intro p hp w
  rw [common_pay,hp.2]
  have e := mu_pos (fun i => pin_unit hq (hp.1 i)) w
  constructor
  · intro b
    exact mul_nonneg e (by linarith [k _ (count_le w) b])
  · intro b
    exact mul_nonpos_of_nonneg_of_nonpos e (by linarith [l _ b])

lemma rank_compare (hp : 0 < h) (hq : h ≤ 1/4) (aa : 4 ≤ a) (bh : a*h ≤ 1+2*h)
    {p : VectorR n} (b : ∀ i, p i ∈ narrow h) (w : Word n) (t : ℝ) :
    mu p w * (4*((count w:ℝ)-center p)+t-2*h*count w) ≤ pay a t p w ∧
    pay a t p w ≤ mu p w * (4*((count w:ℝ)-center p)+t+2*h*((n:ℝ)-count w)) := by
  let loss (i : Fin n) := (∏ j ∈ Finset.univ.erase i, mass (p j) (w j)) *
    (sgn (w i)*(speedAt 4 (p i)-speedAt a (p i)))
  have e : (∑ i, loss i) = pay 4 t p w-pay a t p w := by
    unfold pay rowD
    rw [add_sub_add_right_eq_sub,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp only [loss,Function.comp_apply];ring
  have k (i) :
      mu p w*(2*h)*((w i).toNat:ℝ)-mu p w*(2*h) ≤ loss i ∧
      loss i ≤ mu p w*(2*h)*((w i).toNat:ℝ) := by
    have z : mu p w = (∏ j ∈ Finset.univ.erase i, mass (p j) (w j))*mass (p i) (w i) :=
      (Finset.prod_erase_mul _ _ (Finset.mem_univ i)).symm
    have prod0 : 0 ≤ ∏ j ∈ Finset.univ.erase i, mass (p j) (w j) := by
      apply Finset.prod_nonneg
      intro j _
      have u := pin_unit hq (b j)
      cases w j <;> simp [mass,sub_nonneg.mpr u.2,u.1]
    obtain ⟨_,q1,q2⟩ := pin_speed hp hq aa bh (b i)
    have lo := (b i).1
    have hi := (b i).2
    rw [z]
    unfold loss
    unfold mass at prod0
    cases w i <;> simp [mass,sgn] <;> constructor <;>
      linarith only [mul_le_mul_of_nonneg_left q1 prod0,mul_le_mul_of_nonneg_left q2 prod0,
        mul_le_mul_of_nonneg_left lo (mul_nonneg hp.le prod0),
        mul_le_mul_of_nonneg_left hi (mul_nonneg hp.le prod0)]
  have l := Finset.sum_le_sum (s:=Finset.univ) fun i _ => (k i).1
  have u := Finset.sum_le_sum (s:=Finset.univ) fun i _ => (k i).2
  rw [Finset.sum_sub_distrib,← Finset.mul_sum,e,common_pay] at l
  rw [← Finset.mul_sum,e,common_pay] at u
  unfold count at *
  simp only [Nat.cast_sum,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at *
  constructor <;> linarith only [l,u]

theorem strict_rank (hp : 0 < h) (hq : h ≤ 1/4) (aa : 4 ≤ a) (bh : a*h ≤ 1+2*h)
    (sc : 2*(m:ℝ)*h = 1) (l : 4*x-3+2*h < t) (r : t < 4*x-1) :
    ∀ p ∈ suite (2*m) h ((m:ℝ)+x), Ranked a t (m+1) p := by
  intro p j w
  obtain ⟨k,v⟩ := rank_compare hp hq aa bh j.1 w t
  rw [j.2] at k v
  push_cast at v
  have z := mu_pos (fun i => pin_unit hq (j.1 i)) w
  have q : 0 ≤ 4-2*h := by linarith
  constructor
  · intro e
    have c : (m:ℝ)+1 ≤ count w := by exact_mod_cast e
    exact le_trans (mul_nonneg z (by linarith only [l,sc,mul_le_mul_of_nonneg_left c q])) k
  · intro e
    have c : (count w:ℝ) ≤ m := by exact_mod_cast (show count w ≤ m by omega)
    exact v.trans (mul_nonpos_of_nonneg_of_nonpos z
      (by linarith only [r,sc,mul_le_mul_of_nonneg_left c q]))
end Noisy.All
end
end Part27

/-! ## 28. PairRows -/
section Part28
noncomputable section
namespace Noisy.All
open Set

variable {n j : ℕ} {a t h p q : ℝ}
lemma mu_der (x d : VectorR n) (w : Word n) :
    HasDerivAt (fun z => mu (ray x d z) w) (rowD x d w) 0 := by
  have hv (i : Fin n) : HasDerivAt (fun z => ray x d z i) (d i) 0 := by
    simpa [ray] using (((hasDerivAt_id' (0:ℝ)).mul_const (d i)).const_add (x i))
  have r := HasDerivAt.finset_prod (u:=Finset.univ) (f:=fun i z => mass (ray x d z i) (w i))
    (f':=fun i => sgn (w i)*d i) (fun i _ => der_mass (w i) (hv i))
  simpa [ray,mu,rowD,smul_eq_mul] using r
lemma d_cons (p v : ℝ) (x d : VectorR n) (b : Bool) (w : Word n) :
    rowD (Fin.cons p x) (Fin.cons v d) (Fin.cons b w) =
    sgn b * v * mu x w + mass p b * rowD x d w := by
  have e := mu_der (Fin.cons p x) (Fin.cons v d) (Fin.cons b w)
  simp only [ray_cons,mu_cons] at e
  have a : HasDerivAt (fun z : ℝ => p+z*v) v 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).mul_const v).const_add p)
  have k := e.unique ((der_mass b a).mul (mu_der x d w))
  simpa only [show ray x d 0 = x by funext i;simp [ray],zero_mul,add_zero] using k
lemma pay_cons (a t p : ℝ) (x : VectorR n) (b : Bool) (w : Word n) :
    pay a t (Fin.cons p x) (Fin.cons b w) =
    sgn b * speedAt a p * mu x w + mass p b * pay a t x w := by
  have e : speedAt a ∘ Fin.cons p x = Fin.cons (speedAt a p) (speedAt a ∘ x) := by
    funext i;cases i using Fin.cases <;> simp
  unfold pay
  rw [e,d_cons,mu_cons]
  ring
def both (a p q M T : ℝ) := p*q*T+(q*speedAt a p+p*speedAt a q)*M
lemma both_gain (aa : 4 ≤ a) (hp : 0 < p) (hq : 0 < q) {M T : ℝ}
    (m : 0 ≤ M) (w : 0 ≤ both a p q M T) :
    both a p q M T ≤ both a ((p+q)/2) ((p+q)/2) M T := by
  have r : 0 ≤ a*(2-p-q)*M+T := by
    apply nonneg_of_mul_nonneg_right _ (mul_pos hp hq)
    have k := mul_nonneg (mul_nonneg (sub_nonneg.mpr aa) (add_pos hp hq).le) m
    unfold both speedAt at w
    linarith only [w,k]
  unfold both speedAt
  linarith only [mul_nonneg (sq_nonneg (p-q)) r]

def duo {α : Type} (p q : α) (x : Fin n → α) : Fin (n+2) → α := Fin.cons p (Fin.cons q x)
def four (a t p q : ℝ) (x : VectorR n) (w : Word n) (i k : Bool) :=
  pay a t (duo p q x) (duo i k w)
lemma both11 (a t p q : ℝ) (x : VectorR n) (w : Word n) :
    four a t p q x w true true = both a p q (mu x w) (pay a t x w) := by
  unfold four duo
  rw [pay_cons,pay_cons,mu_cons]
  simp [mass,sgn,both];ring
lemma both00 (a t p q : ℝ) (x : VectorR n) (w : Word n) :
    four a t p q x w false false = -both a (1-p) (1-q) (mu x w) (-pay a t x w) := by
  unfold four duo
  rw [pay_cons,pay_cons,mu_cons]
  simp [mass,sgn,both,speed_flip];ring
lemma full (a t p q : ℝ) (x : VectorR n) (w : Word n) :
    four a t p q x w true true + four a t p q x w true false +
      (four a t p q x w false true + four a t p q x w false false) = pay a t x w := by
  unfold four duo
  simp only [pay_cons,mu_cons]
  simp [mass,sgn];ring
def part (j : ℕ) (a t p q : ℝ) (x : VectorR n) (w : Word n) :=
  let u := four a t p q x w
  (if j ≤ 2+count w then u true true else 0) +
    (if j ≤ 1+count w then u true false + u false true else 0) +
    (if j ≤ count w then u false false else 0)

lemma part_sum (j : ℕ) (a t p q : ℝ) (x : VectorR n) :
    value a t (cut _ j) (duo p q x) = ∑ w, part j a t p q x w := by
  rw [value_sum,← Equiv.sum_comp (Fin.consEquiv fun _ : Fin (n+2) => Bool),
    Fintype.sum_prod_type,Fintype.sum_bool]
  simp only [← Equiv.sum_comp (Fin.consEquiv fun _ : Fin (n+1) => Bool),
    Fintype.sum_prod_type,Fintype.sum_bool,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro w _
  simp only [cut,part,four,duo,Fin.consEquiv,Equiv.coe_fn_mk,count_cons,
    decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,zero_add,← Nat.add_assoc]
  norm_num
  split_ifs <;> ring
end Noisy.All
end
end Part28

/-! ## 29. LocalAvg -/
section Part29
noncomputable section
namespace Noisy.All
open Set

variable {n j : ℕ} {a t h p q : ℝ}
lemma part_le (aa : 4 ≤ a) (hp : 0 < p ∧ p < 1) (hq : 0 < q ∧ q < 1)
    {x : VectorR n} (hx : ∀ i, InUnit (x i)) (r : Ranked a t j (duo p q x)) (w : Word n) :
    part j a t p q x w ≤ part j a t ((p+q)/2) ((p+q)/2) x w := by
  have y := mu_pos hx w
  by_cases h0 : j ≤ count w
  · have h1 : j ≤ 1+count w := by omega
    have h2 : j ≤ 2+count w := by omega
    simp only [part,if_pos h0,if_pos h1,if_pos h2]
    linarith only [full a t p q x w,full a t ((p+q)/2) ((p+q)/2) x w]
  by_cases h1 : j ≤ 1+count w
  · have h2 : j ≤ 2+count w := by omega
    simp only [part,if_neg h0,if_pos h1,if_pos h2]
    have b : four a t p q x w false false ≤ 0 := by
      apply (r (duo false false w)).2
      simpa [duo,count_cons] using (not_le.mp h0)
    rw [both00,neg_nonpos] at b
    have e := both_gain aa (sub_pos.mpr hp.2) (sub_pos.mpr hq.2) y b
    rw [show (1-p+(1-q))/2 = 1-(p+q)/2 by ring] at e
    have f := full a t p q x w
    have g := full a t ((p+q)/2) ((p+q)/2) x w
    rw [both00] at f g
    linarith only [e,f,g]
  by_cases h2 : j ≤ 2+count w
  · have b : 0 ≤ four a t p q x w true true := by
      apply (r (duo true true w)).1
      simpa [duo,count_cons,← Nat.add_assoc] using h2
    rw [both11] at b
    simpa only [part,if_neg h0,if_neg h1,if_pos h2,add_zero,both11]
      using both_gain aa hp.1 hq.1 y b
  simp [part,h0,h1,h2]

lemma avg_two (aa : 4 ≤ a) (hq : h ≤ 1/4) {x : VectorR n}
    (hx : ∀ i, x i ∈ narrow h) (l : p ∈ narrow h) (u : q ∈ narrow h)
    (r : Ranked a t j (duo p q x)) :
    value a t (cut _ j) (duo p q x) ≤ value a t (cut _ j) (duo ((p+q)/2) ((p+q)/2) x) := by
  have p0 (z) (w : z ∈ narrow h) : 0 < z ∧ z < 1 := by
    obtain ⟨pl,pu⟩ := pin_bounds hq w
    constructor <;> linarith
  rw [part_sum,part_sum]
  exact Finset.sum_le_sum fun w _ =>
    part_le aa (p0 _ l) (p0 _ u) (fun i => pin_unit hq (hx i)) r w

def size (x : VectorR n) := ∑ i, (x i)^2

lemma value_perm (σ : Equiv.Perm (Fin n)) (x : VectorR n) (a t : ℝ) (j : ℕ) :
    value a t (cut n j) (x ∘ σ) = value a t (cut n j) x := by
  have av := avg_perm σ (cut n j) x
  have vv := vel_perm σ (cut n j) x (speedAt a ∘ x)
  rw [cut_perm] at av vv
  unfold value run;rw [show speedAt a ∘ (x ∘ σ) = (speedAt a ∘ x) ∘ σ by rfl,vv,av]
lemma center_perm (σ : Equiv.Perm (Fin n)) (x : VectorR n) : center (x ∘ σ) = center x :=
  Equiv.sum_comp σ x
lemma size_perm (σ : Equiv.Perm (Fin n)) (x : VectorR n) : size (x ∘ σ) = size x :=
  Equiv.sum_comp σ (fun i => (x i)^2)
lemma center_duo (x : VectorR n) (p q : ℝ) : center (duo p q x) = p + (q+center x) := by
  simp [center,duo,Fin.sum_univ_succ]
lemma size_duo (x : VectorR n) (p q : ℝ) : size (duo p q x) = p^2 + (q^2+size x) := by
  simp [size,duo,Fin.sum_univ_succ]
end Noisy.All
end
end Part29

/-! ## 30. Equalize -/
section Part30
noncomputable section
namespace Noisy.All
open Set

variable {n j : ℕ} {a t h z y : ℝ}
lemma suite_compact (n : ℕ) (h z : ℝ) : IsCompact (suite n h z) := by
  have k : IsCompact {x : VectorR n | ∀ i, x i ∈ narrow h} := by
    have u : IsCompact (univ.pi (fun _ : Fin n => narrow h)) := isCompact_univ_pi fun _ => isCompact_Icc
    simpa [Set.pi] using u
  have c : Continuous (center (n:=n)) := by unfold center;fun_prop
  exact k.inter_right (isClosed_eq c (continuous_const (y:=z)))

lemma value_cont (a t : ℝ) (f : Rule n) : Continuous (value a t f) := by
  have h : Continuous (fun x : VectorR n => (x,speedAt a ∘ x)) := by
    simp only [Function.comp_def,speedAt];fun_prop
  exact ((cont_vel f).comp h).add ((continuous_const (y:=t)).mul (cont_avg f))

lemma minimal_max (x : VectorR n) (sx : x ∈ suite n h z) (a t : ℝ) (j : ℕ) :
    ∃ p ∈ suite n h z, value a t (cut n j) x ≤ value a t (cut n j) p ∧
      ∀ q ∈ suite n h z, value a t (cut n j) p ≤ value a t (cut n j) q → size p ≤ size q := by
  let f := value a t (cut n j)
  have c : Continuous f := value_cont _ _ _
  have k := suite_compact n h z
  obtain ⟨v,hv,w⟩ := k.exists_isMaxOn ⟨x,sx⟩ c.continuousOn
  have l : IsCompact (suite n h z ∩ {y | f v ≤ f y}) := k.inter_right (isClosed_le continuous_const c)
  have q : Continuous (size (n:=n)) := by unfold size;fun_prop
  obtain ⟨p,hp,u⟩ := l.exists_isMinOn ⟨v,hv,show f v ≤ f v from le_rfl⟩ q.continuousOn
  refine ⟨p,hp.1,(w sx).trans hp.2,?_⟩
  intro y sy hy
  exact u ⟨sy,le_trans hp.2 hy⟩

lemma constant_max (_hp : 0 < h) (hq : h ≤ 1/4) (aa : 4 ≤ a)
    (r : ∀ p ∈ suite (n+2) h z, Ranked a t j p)
    {x : VectorR (n+2)} (sx : x ∈ suite (n+2) h z)
    (mn : ∀ q ∈ suite (n+2) h z, value a t (cut _ j) x ≤ value a t (cut _ j) q → size x ≤ size q) :
    x = fun _ => x 0 := by
  funext i
  change x i = x 0
  by_contra e
  let one := (0:Fin (n+1)).succ
  let σ := Equiv.swap one i
  have ne : i ≠ 0 := fun he => e (congrArg x he)
  have s0 : σ 0 = 0 := Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _).symm ne.symm
  have s1 : σ one = i := Equiv.swap_apply_left _ _
  let p : VectorR n := fun j => x (σ j.succ.succ)
  have eq : duo (x 0) (x i) p = x ∘ σ := by
    funext j
    cases j using Fin.cases
    · change x 0 = x (σ 0);rw [s0]
    · rename_i j
      cases j using Fin.cases
      · change x i = x (σ one);rw [s1]
      · rfl
  have sq : duo (x 0) (x i) p ∈ suite _ h z := by
    rw [eq]
    exact ⟨fun j => sx.1 (σ j),(center_perm σ x).trans sx.2⟩
  let b := (x 0+x i)/2
  have hem : b ∈ narrow h := by
    obtain ⟨l,u⟩ := sx.1 0
    obtain ⟨g,k⟩ := sx.1 i
    unfold b;constructor <;> linarith
  have ps : ∀ i, p i ∈ narrow h := fun _ => sx.1 _
  have ss : duo b b p ∈ suite _ h z := by
    refine ⟨?_,?_⟩
    · intro j
      cases j using Fin.cases
      · exact hem
      rename_i j
      cases j using Fin.cases
      · exact hem
      · exact ps _
    have g := sq.2
    rw [center_duo] at g ⊢
    unfold b;linarith
  have u := avg_two aa hq ps (sx.1 0) (sx.1 i) (r _ sq)
  rw [eq,value_perm] at u
  have w := mn _ ss u
  have m := size_perm σ x
  rw [← eq,size_duo] at m
  rw [size_duo] at w
  unfold b at w
  linarith only [m,w,sq_pos_of_ne_zero (sub_ne_zero.mpr e)]

theorem equalize (hp : 0 < h) (hq : h ≤ 1/4) (aa : 4 ≤ a) (nn : 2 ≤ n)
    (r : ∀ p ∈ suite n h z, Ranked a t j p)
    (cy : (n:ℝ)*y = z) {x : VectorR n} (sx : x ∈ suite n h z) (f : Rule n) :
    value a t f x ≤ value a t (cut n j) (fun _ => y) := by
  obtain ⟨p,sp,le,m⟩ := minimal_max x sx a t j
  apply le_trans (((r x sx).best f).trans le)
  have g : p = fun _ => y := by
    rcases n with _|(_|n)
    · omega
    · omega
    have h := constant_max hp hq aa r sp m
    have s := sp.2
    rw [h] at s
    have w : ((n+2:ℕ):ℝ)*p 0 = z := by simpa only [center,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using s
    have e : p 0 = y := mul_left_cancel₀ (show ((n+2:ℕ):ℝ) ≠ 0 by positivity) (w.trans cy.symm)
    exact h.trans (funext fun _ => e)
  rw [g]
end Noisy.All
end
end Part30

/-! ## 31. Support -/
section Part31
noncomputable section
namespace Noisy.All
open Set

variable {n m : ℕ} {h B u b C a x t : ℝ}
def normVal (h B C t P V : ℝ) := h*V/B+h*dualTerm C t ((P-1/2)/B)
def target (h B C a t : ℝ) (f : Rule n) (p : VectorR n) :=
  normVal h B C t (avg f p) (vel f p (speedAt a ∘ p))

lemma norm_mono {P Q V W : ℝ} (hp : 0 < h) (bp : 0 < B)
    (le : V+t*P ≤ W+t*Q) : normVal h B C t P V ≤ normVal h B C t Q W := by
  have e : normVal h B C t P V - normVal h B C t Q W =
      h/B*((V+t*P)-(W+t*Q)) := by unfold normVal dualTerm;ring
  exact sub_nonpos.mp (e.trans_le (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr le)))
lemma target_mono {a' : ℝ} (hp : 0 < h) (bp : 0 < B)
    {f g : Rule n} {p q : VectorR n} (le : value a t f p ≤ value a' t g q) :
    target h B C a t f p ≤ target h B C a' t g q := norm_mono hp bp le

def mirror (p : VectorR n) : VectorR n := fun i => 1-p i

lemma diff_dual (p d : VectorR n) (f : Rule n) :
    vel (dual f) (mirror p) d = vel f p d := by
  have l := der_ray (dual f) (mirror p) d
  have b : HasDerivAt (fun z => avg f (ray p d z)) (vel f p d) (-(0:ℝ)) := by
    simpa using der_ray f p d
  have c := (b.comp (0:ℝ) (show HasDerivAt (fun x : ℝ => -x) (-1) 0 from (hasDerivAt_id' _).neg)).const_sub (1:ℝ)
  simp only [Function.comp_def,mul_neg,mul_one,neg_neg] at c
  have eq (z : ℝ) : avg (dual f) (ray (mirror p) d z) = 1-avg f (ray p d (-z)) := by
    rw [avg_dual]
    congr 2
    funext i
    unfold ray mirror;ring
  simp_rw [eq] at l
  exact l.unique c

lemma mirror_target (p : VectorR n) (f : Rule n) (h B C a t : ℝ) :
    target h B C a (-t) (dual f) (mirror p) = target h B C a t f p := by
  unfold target
  rw [avg_dual,show (fun i => 1-mirror p i) = p by funext i;unfold mirror;ring,
    show speedAt a ∘ (mirror p) = speedAt a ∘ p from funext fun i => speed_flip a (p i),
    diff_dual]
  unfold normVal dualTerm
  ring
lemma Kind.choose_sum (k : Kind m h B) {p : VectorR (2*m)} (ok : ∀ i, p i ∈ narrow h) :
    ∃ x ∈ span, p ∈ All.suite (2*m) h ((m:ℝ)+x) := by
  refine ⟨center p-m,?_,ok,by ring⟩
  have l := Finset.sum_le_sum (s:=Finset.univ) fun i _ => (ok i).1
  have r := Finset.sum_le_sum (s:=Finset.univ) fun i _ => (ok i).2
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,
    Nat.cast_ofNat] at l r
  unfold center
  constructor <;> linarith only [l,r,k.scale]

lemma mirror_suite {p : VectorR (2*m)} (j : p ∈ suite (2*m) h ((m:ℝ)+x)) :
    mirror p ∈ suite (2*m) h ((m:ℝ)+(-x)) := by
  constructor
  · intro i
    obtain ⟨l,r⟩ := j.1 i
    unfold mirror
    constructor <;> linarith
  have e := j.2
  unfold center mirror at *
  rw [Finset.sum_sub_distrib,e]
  simp
  ring

lemma Kind.diag_center (k : Kind m h B) (x : ℝ) :
    ((2*m:ℕ):ℝ)*unitP h x = (m:ℝ)+x := by
  unfold unitP
  push_cast
  linarith only [congrArg (fun z => z*x) k.scale]

lemma Kind.relax_cut (k : Kind m h B) {p : VectorR (2*m)} (w : p ∈ suite (2*m) h ((m:ℝ)+x))
    (f : Rule (2*m)) (t C : ℝ) :
    ∃ j, j ≤ 2*m+1 ∧ target h B C 4 t f p ≤ DS (2*m) j h B C x t := by
  obtain ⟨j,e,r⟩ := count_rank (2*m) k.hq ((m:ℝ)+x) t
  have v := equalize k.hp k.hq le_rfl (show 2 ≤ 2*m by have := k.m2;omega)
    r (k.diag_center x) w f
  have a : target h B C 4 t (cut (2*m) j) (fun _ => unitP h x) =
      DS (2*m) j h B C x t := by
    unfold target normVal DS F V
    simp only [Function.comp_def,speed4]
  exact ⟨j,e,(target_mono k.hp k.bp v).trans_eq a⟩
end Noisy.All
end
end Part31

/-! ## 32. Contact -/
section Part32
noncomputable section
namespace Noisy.All
open Set

variable {m j : ℕ} {h B u b C a t x : ℝ}
lemma Kind.coeff4 (k : Kind m h B) (s : At m h B u b C) (eq : a*h=b) : 4 ≤ a := by
  apply le_of_mul_le_mul_right _ k.hp
  linarith only [s.bp,k.hq,eq]
lemma Kind.true_diag (k : Kind m h B) (eq : a*h=b) (x t C : ℝ) :
    target h B C a t (cut (2*m) (m+1)) (fun _ => unitP h x) =
      ell m h x*(1-b*h*x^2)+h*dualTerm C t (tail m h B x) := by
  change h*V (2*m) (m+1) (unitP h x) (speedAt a (unitP h x))/B+_ = _
  rw [k.Vmid]
  congr 1
  rw [div_eq_iff k.bp.ne']
  have w : speedAt a (unitP h x) = 1-b*h*x^2 := by unfold speedAt unitP;rw [← eq];ring
  rw [w]
  linarith only [congrArg (fun z => z*(B*ell m h x*(1-b*h*x^2))) k.scale]

lemma Kind.at_vote (k : Kind m h B) (s : At m h B u b C) (eq : a*h=b)
    {p : VectorR (2*m)} {f : Rule (2*m)} (w : p ∈ suite (2*m) h ((m:ℝ)+x)) (hx : x ∈ span)
    (big : ell m h u ≤ target h B C a t f p)
    (hj : m < j) (d : ell m h u ≤ DS (2*m) j h B C x t) :
    target h B C a t f p ≤ ell m h u ∧ t = -(2*b*u) := by
  obtain ⟨_,l,r⟩ := k.force s hx hj d
  have aa := k.coeff4 s eq
  have bh : a*h ≤ 1+2*h := eq.trans_le s.bu
  have rank := strict_rank k.hp k.hq aa bh k.scale l r
  have v := equalize k.hp k.hq aa (show 2 ≤ 2*m by have := k.m2;omega)
    rank (k.diag_center x) w f
  have j := target_mono (C:=C) k.hp k.bp v
  rw [k.true_diag eq] at j
  obtain ⟨e,o⟩ := s.touch_only hx (big.trans j)
  subst x
  refine ⟨j.trans ?_,o⟩
  have m1 := mul_le_mul_of_nonneg_left (dual_le s.cp t (tail m h B u)) k.hp.le
  have m2 : tail m h B u = -u*ell m h u := by linarith only [s.root]
  rw [m2] at m1 ⊢
  linarith only [m1,congrArg (fun z => z*(h*u^2*ell m h u)) s.rel]

/-- Ruling out partial Hamming layers needs no enumeration of functions,
symmetry types or arities. The dual shift at equality is also determined. -/
theorem Kind.support (k : Kind m h B) (s : At m h B u b C) (eq : a*h=b)
    {p : VectorR (2*m)} (f : Rule (2*m)) (t : ℝ)
    (px : ∀ i, InUnit (p i)) (pd : ∀ i, 0 ≤ speedAt a (p i))
    (big : ell m h u ≤ target h B C a t f p) :
    target h B C a t f p ≤ ell m h u ∧ (t = -(2*b*u) ∨ t = 2*b*u) := by
  have aa := k.coeff4 s eq
  have co : 1 ≤ a*h*(1-h) := by rw [eq];exact s.bl
  obtain ⟨q,hq,g,e⟩ := clamp_all k.hp k.hq aa co p f t px pd
  have l := target_mono (C:=C) k.hp k.bp e
  have g0 := big.trans l
  obtain ⟨x,hx,w⟩ := k.choose_sum hq
  obtain ⟨r,er⟩ := relax_all k.hp k.hq aa (eq.trans_le s.bu) q g t hq
  obtain ⟨j,hj,v⟩ := k.relax_cut w r t C
  have v0 := (g0.trans (target_mono k.hp k.bp er)).trans v
  rcases lt_or_ge m j with a1|a1
  · obtain ⟨z,rt⟩ := k.at_vote s eq w hx g0 a1 v0
    exact ⟨l.trans z,Or.inl rt⟩
  have a2 : m < 2*m+1-j := by omega
  rw [← DS_dual _ _ hj] at v0
  rw [← mirror_target] at g0
  obtain ⟨z,rt⟩ := k.at_vote s eq (mirror_suite w) (span_neg hx) g0 a2 v0
  rw [mirror_target] at z
  exact ⟨l.trans z,Or.inr (by linarith)⟩
end Noisy.All
end
end Part32

/-! ## 33. Calibrate -/
section Part33
noncomputable section
namespace Noisy.All
open Set

structure Cert (m : ℕ) (h B u b C a R : ℝ) : Prop where
  k : Kind m h B
  s : At m h B u b C
  coord : a*h=b
  inv : R*(B*ell m h u)=h

def bandR (R : ℝ) := Icc (1/2-R/2) (1/2+R/2)
def special (h u y : ℝ) := y = 1/2-h*u ∨ y = 1/2+h*u
variable {m : ℕ} {h B u b C a R x r : ℝ}
lemma Kind.make (k : Kind m h B) :
    ∃ u b C a R, Cert m h B u b C a R := by
  obtain ⟨u,l,r,e⟩ := k.form.get_root
  obtain ⟨b,C,s⟩ := k.form.tuned l r e
  exact ⟨u,b,C,b/h,h/(B*ell m h u),k,s,div_mul_cancel₀ _ k.hp.ne',
    div_mul_cancel₀ _ (mul_pos k.bp s.u_pos).ne'⟩
lemma Cert.lo (c : Cert m h B u b C a R) : 1 ≤ ell m h u := by
  linarith only [c.k.hp,c.s.peak]
lemma Cert.hi (c : Cert m h B u b C a R) : ell m h u ≤ 1+h/2 := by
  linarith only [c.s.top u c.s.u_mem,mul_le_mul_of_nonneg_left c.s.ur.le c.k.hp.le]
lemma Cert.rp (c : Cert m h B u b C a R) : 0 < R :=
  pos_of_mul_pos_left (show 0 < R*(B*ell m h u) by rw [c.inv];exact c.k.hp) (mul_pos c.k.bp c.s.u_pos).le
lemma Cert.aa (c : Cert m h B u b C a R) : 4 ≤ a := c.k.coeff4 c.s c.coord
lemma Cert.ap (c : Cert m h B u b C a R) : 0 < a := by linarith [c.aa]
lemma Cert.r2 (c : Cert m h B u b C a R) : h ≤ R^2 ∧ R^2 ≤ 2*h := by
  have p := c.k.hp
  have t : ell m h u ≤ 9/8 := by linarith [c.hi,c.k.hq]
  have q : (B * ell m h u)^2 ≤ h := by
    rw [mul_pow]
    have e := mul_le_mul c.k.upper (pow_le_pow_left₀ c.s.u_pos.le t 2) (sq_nonneg _) (by positivity)
    linarith only [e,p]
  have r : h/2 ≤ (B*ell m h u)^2 := by
    rw [mul_pow]
    exact c.k.lower.trans (le_mul_of_one_le_right (sq_nonneg _) (one_le_pow₀ c.lo))
  have d : R^2 * (B*ell m h u)^2 = h^2 := by rw [← mul_pow,c.inv]
  constructor <;> apply le_of_mul_le_mul_right _ p
  · linarith only [d,mul_le_mul_of_nonneg_left q (sq_nonneg R)]
  · linarith only [d,mul_le_mul_of_nonneg_left r (sq_nonneg R)]
lemma Cert.rh (c : Cert m h B u b C a R) : R < 1 := by nlinarith [c.r2.2,c.k.hq]
lemma Cert.ar (c : Cert m h B u b C a R) : a*R^2 ≤ 3 := by
  linarith only [c.coord,c.s.bu,c.k.hq,mul_le_mul_of_nonneg_left c.r2.2 c.ap.le]
lemma Cert.scale (c : Cert m h B u b C a R) : C = a*R*B := by
  apply mul_right_cancel₀ c.s.u_pos.ne'
  linarith only [c.coord,c.s.rel,congrArg (fun z => a*z) c.inv]
lemma Cert.center (c : Cert m h B u b C a R) : 1/2 ∈ bandR R :=
  ⟨by linarith [c.rp],by linarith [c.rp]⟩
lemma Cert.band_unit (c : Cert m h B u b C a R) (hx : x ∈ bandR R) : InUnit x :=
  ⟨by linarith [hx.1,c.rh],by linarith [hx.2,c.rh]⟩
lemma Cert.positive (c : Cert m h B u b C a R) (hx : x ∈ bandR R) :
    1/4 ≤ speedAt a x ∧ speedAt a x ≤ 1 := by
  have e : (x-1/2)^2 ≤ R^2/4 := by nlinarith [hx.1,hx.2]
  unfold speedAt
  constructor
  · linarith only [c.ar,mul_le_mul_of_nonneg_left e c.ap.le]
  linarith only [mul_nonneg c.ap.le (sq_nonneg (x-1/2))]
lemma band_flip (hx : x ∈ bandR R) : 1-x ∈ bandR R :=
  ⟨by linarith [hx.2],by linarith [hx.1]⟩
lemma in_band (hr : 0 ≤ r) (le : r ≤ R) (hx : InUnit x) : flip r x ∈ bandR R := by
  unfold flip
  constructor <;> nlinarith [hx.1,hx.2]
lemma Cert.normal (c : Cert m h B u b C a R) (P V : ℝ) :
    normVal h B C (2*a*R*(P-1/2)) P V =
      ell m h u * (R*V+a*(R*(P-1/2))^2) := by
  have p := c.k.bp
  have tt : 2*a*R*(P-1/2) = 2*C*((P-1/2)/B) := by rw [c.scale];field_simp;ring
  have z := complete c.s.cp (2*a*R*(P-1/2)) ((P-1/2)/B)
  rw [← tt,sub_self] at z
  have e : dualTerm C (2*a*R*(P-1/2)) ((P-1/2)/B) = C*((P-1/2)/B)^2 := by
    symm;apply sub_eq_zero.mp;simpa using z
  unfold normVal
  have v := c.inv
  rw [e,c.scale]
  generalize ell m h u = D at v ⊢
  rw [← v]
  field_simp
  ring
end Noisy.All
end
end Part33

/-! ## 34. TurnAll -/
section Part34
noncomputable section
namespace Noisy.All
variable {n : ℕ} {R : ℝ}
def weightVec (v : ℝ) (x : VectorR n) := fun i => speedAt v (x i)
def speed (v : ℝ) (f : Rule n) (x : VectorR n) := vel f x (weightVec v x)
def partialD (f : Rule n) (x : VectorR n) (i : Fin n) :=
  ∑ b : Word n, if f b then (∏ j ∈ Finset.univ.erase i, mass (x j) (b j)) * sgn (b i) else 0
def cost (v : ℝ) (f : Rule n) (x : VectorR n) := ∑ i, |partialD f x i| * speedAt v (x i)
lemma velocity (f : Rule n) (x d : VectorR n) : vel f x d = ∑ i, partialD f x i * d i := by
  unfold vel rowD partialD
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm (s:=Finset.univ) (t:=Finset.univ)]
  apply Finset.sum_congr rfl
  intro b _
  cases h : f b <;> simp [mul_assoc]

def orient (σ : Word n) (x : VectorR n) : VectorR n := fun i => if σ i then 1-x i else x i
def signVel (σ : Word n) (d : VectorR n) : VectorR n := fun i => if σ i then -d i else d i
def turn (σ b : Word n) : Word n := fun i => if σ i then !(b i) else b i
def perm (σ : Word n) : Word n ≃ Word n where
  toFun := turn σ
  invFun := turn σ
  left_inv := by intro b;funext i;unfold turn;cases σ i <;> simp
  right_inv := by intro b;funext i;unfold turn;cases σ i <;> simp

lemma avg_turn (σ : Word n) (f : Rule n) (x : VectorR n) :
    avg (f ∘ turn σ) (orient σ x) = avg f x := by
  unfold avg
  rw [← Equiv.sum_comp (perm σ) (row (f ∘ turn σ) (orient σ x))]
  apply Finset.sum_congr rfl
  intro b _
  have he : turn σ (turn σ b) = b := (perm σ).left_inv b
  unfold row
  rw [show ⇑(perm σ) = turn σ from rfl,Function.comp_apply,he]
  congr 1
  unfold mu
  apply Finset.prod_congr rfl
  intro i _
  unfold mass orient turn
  cases σ i <;> cases b i <;> simp

lemma vel_turn (σ : Word n) (f : Rule n) (x d : VectorR n) :
    vel (f ∘ turn σ) (orient σ x) (signVel σ d) = vel f x d := by
  have h := der_ray (f ∘ turn σ) (orient σ x) (signVel σ d)
  have eq (s : ℝ) : ray (orient σ x) (signVel σ d) s = orient σ (ray x d s) := by
    funext i
    cases h : σ i <;> simp [ray,orient,signVel,h]
    ring
  simp only [eq,avg_turn] at h
  exact h.unique (der_ray f x d)

lemma orient_bound (f : Rule n) (v : ℝ) {x : VectorR n} (hx : ∀ i, x i ∈ bandR R) :
    ∃ (g : Rule n) (y : VectorR n), (∀ i, y i ∈ bandR R) ∧ avg g y = avg f x ∧ speed v g y = cost v f x := by
  let σ : Word n := fun i => decide (partialD f x i < 0)
  let d := signVel σ (weightVec v x)
  have e : signVel σ d = weightVec v (orient σ x) := by
    funext i
    cases h : σ i <;> simp [signVel,d,h,weightVec,orient,speed_flip]
  refine ⟨f ∘ turn σ,orient σ x,?_,avg_turn σ f x,?_⟩
  · intro i
    obtain ⟨l,h⟩ := hx i
    unfold orient
    split <;> exact ⟨by linarith,by linarith⟩
  · unfold speed
    rw [← e,vel_turn,velocity]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : partialD f x i < 0
    · simp [d,signVel,weightVec,σ,h,abs_of_neg h]
    · simp [d,signVel,weightVec,σ,h,abs_of_nonneg (le_of_not_gt h)]

lemma slope_bound {v C : ℝ} (f : Rule n) {x d : VectorR n}
    (hd : ∀ i, |d i| ≤ speedAt v (x i) * C) : |vel f x d| ≤ cost v f x*C := by
  rw [velocity]
  unfold cost
  rw [Finset.sum_mul]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro i _
  rw [abs_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hd i) (abs_nonneg _)

end Noisy.All
end
end Part34

/-! ## 35. AllGates -/
section Part35
noncomputable section
namespace Noisy.All
open Set

variable {m : ℕ} {h B u b C a R r D : ℝ} {x d : VectorR (2*m)}

theorem Cert.contact (c : Cert m h B u b C a R) (f : Rule (2*m))
    (hx : ∀ i, x i ∈ bandR R)
    (big : speedAt a (channel R f x) ≤ R*speed a f x) :
    R*speed a f x ≤ speedAt a (channel R f x) ∧ special h u (channel R f x) := by
  let t := 2*a*R*(avg f x-1/2)
  have nt : target h B C a t f x =
      ell m h u*(R*speed a f x+a*(R*(avg f x-1/2))^2) := c.normal _ _
  unfold speedAt channel flip at big
  have q : ell m h u ≤ target h B C a t f x := by
    rw [nt]
    exact le_mul_of_one_le_right c.s.u_pos.le (by linarith only [big])
  obtain ⟨z,e⟩ := c.k.support c.s c.coord f t (fun i => c.band_unit (hx i))
    (fun i => le_trans (by norm_num) (c.positive (hx i)).1) q
  rw [nt] at z
  have k := le_of_mul_le_mul_left (z.trans_eq (mul_one _).symm) c.s.u_pos
  unfold channel flip speedAt special
  constructor
  · linarith only [k]
  unfold t at e
  rw [← c.coord] at e
  rcases e with e|e
  · left;apply mul_left_cancel₀ c.ap.ne';linarith only [e]
  right;apply mul_left_cancel₀ c.ap.ne';linarith only [e]

theorem Cert.cost_bound (c : Cert m h B u b C a R) (f : Rule (2*m))
    (hx : ∀ i, x i ∈ bandR R) (hr : 0 ≤ r) (le : r ≤ R) :
    r*cost a f x ≤ speedAt a (channel r f x) ∧
    (speedAt a (channel r f x) ≤ r*cost a f x → special h u (channel r f x)) := by
  have n : 0 ≤ cost a f x :=
    Finset.sum_nonneg fun i _ => mul_nonneg (abs_nonneg _) (le_trans (by norm_num) (c.positive (hx i)).1)
  have k : speedAt a (channel R f x) ≤ speedAt a (channel r f x) := by
    have e : r^2 ≤ R^2 := pow_le_pow_left₀ hr le 2
    unfold channel flip speedAt
    linarith only [mul_le_mul_of_nonneg_left e (mul_nonneg c.ap.le (sq_nonneg (avg f x-1/2)))]
  have d := mul_le_mul_of_nonneg_right le n
  rcases lt_or_ge (r*cost a f x) (speedAt a (channel r f x)) with e|e
  · exact ⟨e.le,fun v => False.elim ((not_le.mpr e) v)⟩
  obtain ⟨g,y,hy,eq,t⟩ := orient_bound f a hx
  have eqc : channel R g y = channel R f x := by unfold channel;rw [eq]
  have ed := c.contact g hy (by rw [eqc,t];exact k.trans (e.trans d))
  rw [eqc,t] at ed
  have p : 0 < speedAt a (channel r f x) := by
    have w := in_band hr le (avg_unit f (fun i => c.band_unit (hx i)))
    exact lt_of_lt_of_le (by norm_num) (c.positive w).1
  have cp : 0 < cost a f x := pos_of_mul_pos_right (p.trans_le e) hr
  have eg : r = R := le_antisymm le
    (le_of_mul_le_mul_right (ed.1.trans (k.trans e)) cp)
  exact ⟨d.trans (ed.1.trans k),fun _ => eg.symm ▸ ed.2⟩

/-- Every truth table and every direction. A saturated positive Lipschitz
constant forces the output to one of the two displaced contacts. -/
theorem Cert.all_gates (c : Cert m h B u b C a R) (f : Rule (2*m))
    (hx : ∀ i, x i ∈ bandR R) (hr : 0 ≤ r) (le : r ≤ R) (s : 0 ≤ D)
    (hd : ∀ i, |d i| ≤ speedAt a (x i)*D) :
    |r*vel f x d| ≤ speedAt a (channel r f x)*D ∧
    (0 < D → speedAt a (channel r f x)*D ≤ |r*vel f x d| → special h u (channel r f x)) := by
  have z : |r*vel f x d| ≤ r*cost a f x*D := by
    rw [abs_mul,abs_of_nonneg hr,mul_assoc]
    exact mul_le_mul_of_nonneg_left (slope_bound f hd) hr
  obtain ⟨v,big⟩ := c.cost_bound f hx hr le
  exact ⟨z.trans (mul_le_mul_of_nonneg_right v s),
    fun p e => big (le_of_mul_le_mul_right (e.trans z) p)⟩
end Noisy.All
end
end Part35

/-! ## 36. MetricAll -/
section Part36
noncomputable section
namespace Noisy.All
open Set Real
def wt (v x : ℝ) := 1-(v*(x-1/2))^2
def chart (v x : ℝ) := log ((1+v*(x-1/2))/(1-v*(x-1/2))) / (2*v)
def invC (v z : ℝ) := 1/2+(exp (2*v*z)-1)/(v*(exp (2*v*z)+1))
structure Scale (v R : ℝ) : Prop where
  pos : 0 < v
  hi : v^2*R^2 ≤ 3
variable {v R x y : ℝ}
lemma range_w (hv : Scale v R) (hx : x ∈ bandR R) : 1/4 ≤ wt v x ∧ wt v x ≤ 1 := by
  have e : (x-1/2)^2 ≤ R^2/4 := by nlinarith [hx.1,hx.2]
  unfold wt
  constructor
  · linarith only [hv.hi,mul_le_mul_of_nonneg_left e (sq_nonneg v)]
  linarith only [sq_nonneg (v*(x-1/2))]
lemma inputs (hv : Scale v R) (hx : x ∈ bandR R) :
    -1 < v*(x-1/2) ∧ v*(x-1/2) < 1 := by
  have k := (range_w hv hx).1
  unfold wt at k
  constructor <;> nlinarith
lemma wt_eq (v x : ℝ) : wt v x = speedAt (v^2) x := by unfold wt speedAt;ring
lemma der_chart (hv : Scale v R) (hx : x ∈ bandR R) :
    HasDerivAt (chart v) (1/wt v x) x := by
  obtain ⟨l,h⟩ := inputs hv hx
  have h1 : 0 < 1+v*(x-1/2) := by linarith
  have h2 : 0 < 1-v*(x-1/2) := by linarith
  have d := ((hasDerivAt_id' x).sub_const ((1:ℝ)/2)).const_mul v
  have a := (((d.const_add 1).div (d.const_sub 1) h2.ne').log
    (div_pos h1 h2).ne').div_const (2*v)
  convert a using 1
  unfold wt
  have he : 1-(v*(x-1/2))^2 = (1+v*(x-1/2))*(1-v*(x-1/2)) := by ring
  rw [he]
  generalize hz : v*(x-1/2) = z at h1 h2 ⊢
  have vp := hv.pos
  field_simp
  ring

lemma der_inv (hv : Scale v R) (z : ℝ) :
    HasDerivAt (invC v) (wt v (invC v z)) z := by
  have d := ((hasDerivAt_id' z).const_mul (2*v)).exp
  have vp := hv.pos
  have den : 0 < v*(exp (2*v*z)+1) := by positivity
  have a := ((d.sub_const 1).div ((d.add_const 1).const_mul v) den.ne').const_add ((1:ℝ)/2)
  convert a using 1
  unfold wt invC
  field_simp
  ring

lemma inv_chart (hv : Scale v R) (hx : x ∈ bandR R) : invC v (chart v x) = x := by
  obtain ⟨l,h⟩ := inputs hv hx
  have h1 : 0 < 1+v*(x-1/2) := by linarith
  have h2 : 0 < 1-v*(x-1/2) := by linarith
  have vp := hv.pos
  unfold invC chart
  rw [mul_div_cancel₀ _ (show 2*v ≠ 0 by positivity),exp_log (div_pos h1 h2)]
  have hd : 0 < (1+v*(x-1/2))/(1-v*(x-1/2))+1 := by positivity
  let q := (1+v*(x-1/2))/(1-v*(x-1/2))
  have he : q*(1-v*(x-1/2)) = 1+v*(x-1/2) := div_mul_cancel₀ _ h2.ne'
  change 1/2+(q-1)/(v*(q+1))=x
  rw [add_comm,← eq_sub_iff_add_eq,div_eq_iff (mul_pos vp hd).ne']
  linarith

lemma inv_mono (hv : Scale v R) : Monotone (invC v) := by
  intro a b hab
  have vp := hv.pos
  have h := exp_le_exp.mpr (mul_le_mul_of_nonneg_left hab (by positivity : 0 ≤ 2*v))
  unfold invC
  apply add_le_add_left
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith [mul_le_mul_of_nonneg_left h vp.le]

lemma chart_mono (hv : Scale v R) (hx : x ∈ bandR R) (hy : y ∈ bandR R) (h : x ≤ y) :
    chart v x ≤ chart v y := by
  by_cases e : x = y
  · exact e ▸ le_rfl
  by_contra! hh
  have g := inv_mono hv hh.le
  rw [inv_chart hv hx,inv_chart hv hy] at g
  exact e (le_antisymm h g)

lemma chart_limit (hv : Scale v R) (hx : x ∈ bandR R) (hy : y ∈ bandR R) :
    |chart v y-chart v x| ≤ 4*|y-x| := by
  have a := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (s := bandR R) (C := 4) (f := chart v) (f' := fun x => 1/wt v x)
    (fun z hz => (der_chart hv hz).hasDerivWithinAt)
    (by
      intro z hz
      have h := (range_w hv hz).1
      rw [Real.norm_eq_abs,abs_of_pos (by exact div_pos one_pos (by linarith)),
          div_le_iff₀ (by linarith)]
      linarith) (convex_Icc _ _) hx hy
  simpa [Real.norm_eq_abs] using a

def path (v x y t : ℝ) := invC v (chart v x + (chart v y-chart v x)*t)
lemma ends (hv : Scale v R) (hx : x ∈ bandR R) (hy : y ∈ bandR R) :
    path v x y 0 = x ∧ path v x y 1 = y := by
  simp [path,inv_chart hv hx,inv_chart hv hy]
lemma in_path (hv : Scale v R) (hx : x ∈ bandR R) (hy : y ∈ bandR R)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : path v x y t ∈ bandR R := by
  let z := chart v x + (chart v y-chart v x)*t
  have lr : ∀ a b, a ∈ bandR R → b ∈ bandR R → chart v a ≤ z → z ≤ chart v b → invC v z ∈ bandR R := by
    intro a b ha hb hl hh
    have u := inv_mono hv hl
    have w := inv_mono hv hh
    rw [inv_chart hv ha] at u
    rw [inv_chart hv hb] at w
    exact ⟨ha.1.trans u,w.trans hb.2⟩
  rcases le_total (chart v x) (chart v y) with le|le
  · apply lr x y hx hy <;> unfold z <;> nlinarith [ht.1,ht.2]
  · apply lr y x hy hx <;> unfold z <;> nlinarith [ht.1,ht.2]

lemma der_path (hv : Scale v R) (x y t : ℝ) :
    HasDerivAt (path v x y) (wt v (path v x y t)*(chart v y-chart v x)) t := by
  have d := (((hasDerivAt_id' t).const_mul (chart v y-chart v x)).const_add (chart v x))
  simpa only [mul_one,Function.comp_def,path] using (der_inv hv _).comp t d

lemma chart_lower (hv : Scale v R) (hx : x ∈ bandR R) (hy : y ∈ bandR R) :
    |y-x| ≤ |chart v y-chart v x| := by
  have a := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (s := Icc (0:ℝ) 1) (C := |chart v y-chart v x|) (f := path v x y)
    (f' := fun t => wt v (path v x y t)*(chart v y-chart v x))
    (fun z _ => (der_path hv x y z).hasDerivWithinAt)
    (by
      intro z hz
      obtain ⟨l,u⟩ := range_w hv (in_path hv hx hy hz)
      rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (by linarith : 0 ≤ wt v (path v x y z))]
      exact mul_le_of_le_one_left (abs_nonneg _) u) (convex_Icc _ _) (left_mem_Icc.mpr zero_le_one)
    (right_mem_Icc.mpr zero_le_one)
  simpa [Real.norm_eq_abs,(ends hv hx hy).1,(ends hv hx hy).2] using a
end Noisy.All
end
end Part36

/-! ## 37. StrictChart -/
section Part37
noncomputable section
namespace Noisy.All
open Set

/-- Equality in the mean bound would require an affine trajectory spending
its entire open interval at two possible output values. -/
lemma strict_chord {f df : ℝ → ℝ} {D p q : ℝ} (pos : 0 < D)
    (d : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt f (df t) t)
    (w : ∀ t ∈ Icc (0:ℝ) 1, df t ≤ D ∧ (D ≤ df t → f t = p ∨ f t = q)) :
    f 1 - f 0 < D := by
  by_contra! e
  have diff {x y : ℝ} (l : 0 ≤ x) (r : y ≤ 1) (le : x ≤ y) :
      f y ≤ f x + D*(y-x) := by
    have j (z) (hz : z ∈ Icc x y) : z ∈ Icc (0:ℝ) 1 := ⟨l.trans hz.1,hz.2.trans r⟩
    apply compare_der (f:=f) (g:=fun z => f x + D*(z-x)) (df:=df) (dg:=fun _ => D) le
      (fun z hz => d _ (j _ hz)) _ (by simp) (fun z hz => (w _ (j _ hz)).1)
    intro z _
    simpa using ((((hasDerivAt_id' z).sub_const x).const_mul D).const_add (f x))
  have chord (t) (h : t ∈ Icc (0:ℝ) 1) : f t = f 0 + D*t := by
    linarith only [diff le_rfl h.2 h.1,diff h.1 le_rfl h.2,e]
  have h (t) (l : t ∈ Ioo (0:ℝ) 1) : f 0+D*t=p ∨ f 0+D*t=q := by
    have a := Ioo_subset_Icc_self l
    have k : f =ᶠ[nhds t] (fun s => f 0 + D*s) := by
      apply Filter.eventuallyEq_iff_exists_mem.mpr
      exact ⟨Ioo 0 1,Ioo_mem_nhds l.1 l.2,fun i hi => chord i (Ioo_subset_Icc_self hi)⟩
    have t1 : HasDerivAt (fun s => f 0+D*s) D t := by
      simpa using (((hasDerivAt_id' t).const_mul D).const_add (f 0))
    have r := (d _ a).unique (t1.congr_of_eventuallyEq k)
    rw [← chord _ a]
    exact (w _ a).2 r.ge
  rcases h (1/4) (by norm_num) with e1|e1 <;>
    rcases h (1/2) (by norm_num) with e2|e2 <;>
    rcases h (3/4) (by norm_num) with e3|e3 <;> linarith only [e1,e2,e3,pos]

lemma strict_distance {f df : ℝ → ℝ} {D p q : ℝ} (pos : 0 < D)
    (d : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt f (df t) t)
    (w : ∀ t ∈ Icc (0:ℝ) 1, |df t| ≤ D ∧ (D ≤ |df t| → f t = p ∨ f t = q)) :
    |f 1 - f 0| < D := by
  apply abs_lt.mpr
  constructor
  · have z := strict_chord (p:=-p) (q:=-q) pos (fun t h => (d t h).neg) (by
      intro t h
      have a := neg_le_abs (df t)
      refine ⟨a.trans (w t h).1,?_⟩
      intro r
      rcases (w t h).2 (r.trans a) with g|g <;> simp [g])
    linarith
  exact strict_chord (p:=p) (q:=q) pos d (fun t h => ⟨(le_abs_self _).trans (w t h).1,
    fun e => (w t h).2 (e.trans (le_abs_self _))⟩)
end Noisy.All
end
end Part37

/-! ## 38. AllStep -/
section Part38
noncomputable section
namespace Noisy.All
open Set

variable {m : ℕ} {h B u b C v R r D : ℝ} {x y : VectorR (2*m)}
def distP (v x y : ℝ) := |chart v y-chart v x|
lemma Cert.metric (c : Cert m h B u b C (v^2) R) (vp : 0 < v) : Scale v R := ⟨vp,c.ar⟩
lemma Cert.output (c : Cert m h B u b C (v^2) R) (hr : 0 ≤ r) (le : r ≤ R)
    (f : Rule (2*m)) (hx : ∀ i, x i ∈ bandR R) : channel r f x ∈ bandR R :=
  in_band hr le (avg_unit f (fun i => c.band_unit (hx i)))

theorem Cert.strict_step (c : Cert m h B u b C (v^2) R) (vp : 0 < v)
    (hr : 0 ≤ r) (le : r ≤ R) (f : Rule (2*m))
    (hx : ∀ i, x i ∈ bandR R) (hy : ∀ i, y i ∈ bandR R)
    (s : 0 < D) (bound : ∀ i, distP v (x i) (y i) ≤ D) :
    distP v (channel r f x) (channel r f y) < D := by
  let z (i : Fin (2*m)) := path v (x i) (y i)
  let w := fun t i => z i t
  let q (t : ℝ) := channel r f (w t)
  let F := fun t => chart v (q t)
  let d (t : ℝ) : VectorR (2*m) := fun i => wt v (z i t)*(chart v (y i)-chart v (x i))
  let df := fun t => r*vel f (w t) (d t)/wt v (q t)
  have hv := c.metric vp
  have hz (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : ∀ i, w t i ∈ bandR R :=
    fun i => in_path hv (hx i) (hy i) ht
  have oq (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : q t ∈ bandR R := c.output hr le f (hz t ht)
  have der (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : HasDerivAt F (df t) t := by
    have hd (i : Fin (2*m)) : HasDerivAt (z i) (d t i) t := der_path hv _ _ _
    have dd : HasDerivAt q (r*vel f (w t) (d t)) t :=
      (((der_avg f hd).sub_const (1/2:ℝ)).const_mul r).const_add (1/2:ℝ)
    convert (der_chart hv (oq t ht)).comp t dd using 1
    unfold df;ring
  have en (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      |df t| ≤ D ∧ (D ≤ |df t| →
       F t = chart v (1/2-h*u) ∨ F t = chart v (1/2+h*u)) := by
    have db (i : Fin (2*m)) : |d t i| ≤ speedAt (v^2) (w t i)*D := by
      have hp : 0 ≤ wt v (z i t) := le_trans (by norm_num) (range_w hv (hz t ht i)).1
      unfold d
      rw [abs_mul,abs_of_nonneg hp,← wt_eq]
      exact mul_le_mul_of_nonneg_left (bound i) hp
    have p : 0 < wt v (q t) := lt_of_lt_of_le (by norm_num) (range_w hv (oq t ht)).1
    obtain ⟨a,e⟩ := c.all_gates f (hz t ht) hr le s.le db
    rw [← wt_eq] at a e
    unfold df
    rw [abs_div,abs_of_pos p,div_le_iff₀ p,le_div_iff₀ p,mul_comm D]
    refine ⟨a,?_⟩
    intro k
    rcases e s k with l|l
    · exact Or.inl (congrArg (chart v) l)
    exact Or.inr (congrArg (chart v) l)
  have g := strict_distance s der en
  have h0 : w 0 = x := funext fun i => (ends hv (hx i) (hy i)).1
  have h1 : w 1 = y := funext fun i => (ends hv (hx i) (hy i)).2
  simpa only [F,q,h0,h1,distP] using g
end Noisy.All
end
end Part38

/-! ## 39. UniformLoss -/
section Part39
noncomputable section
namespace Noisy.All
open Set

variable {n m : ℕ} {h B u b C v R d : ℝ}
/-- A continuous extension convenient for the compactness argument. -/
def extended (v R x : ℝ) := chart v (min (1/2+R/2) (max (1/2-R/2) x))
lemma extended_eq {x : ℝ} (hx : x ∈ bandR R) : extended v R x = chart v x := by
  unfold extended
  rw [max_eq_right hx.1,min_eq_right hx.2]
lemma extended_cont (hv : Scale v R) (rp : 0 ≤ R) : Continuous (extended v R) := by
  let g := fun x : ℝ => min (1/2+R/2) (max (1/2-R/2) x)
  have w (x) : g x ∈ bandR R :=
    ⟨le_min (by linarith) (le_max_left _ _),min_le_left _ _⟩
  have k : Continuous g := by unfold g;fun_prop
  rw [continuous_iff_continuousAt]
  exact fun x => (der_chart hv (w x)).continuousAt.comp k.continuousAt
abbrev Arena (n : ℕ) := (ℝ × ℝ) × (VectorR n × VectorR n)
def cube (n : ℕ) (R : ℝ) := {x : VectorR n | ∀ i, x i ∈ bandR R}
def region (n : ℕ) (v R d : ℝ) : Set (Arena n) :=
  ((Icc 0 R ×ˢ Icc d 4) ×ˢ (cube n R ×ˢ cube n R)) ∩
    {z | ∀ i, |extended v R (z.2.2 i)-extended v R (z.2.1 i)| ≤ z.1.2}
lemma cube_compact (n : ℕ) (R : ℝ) : IsCompact (cube n R) := by
  have w : IsCompact (univ.pi (fun _ : Fin n => bandR R)) := isCompact_univ_pi fun _ => isCompact_Icc
  simpa [cube,Set.pi] using w

lemma region_compact (n : ℕ) (hv : Scale v R) (rp : 0 ≤ R) (d : ℝ) :
    IsCompact (region n v R d) := by
  apply ((isCompact_Icc.prod isCompact_Icc).prod
    ((cube_compact n R).prod (cube_compact n R))).inter_right
  rw [Set.setOf_forall]
  apply isClosed_iInter
  intro i
  have e := extended_cont hv rp
  exact isClosed_le (((e.comp (show Continuous (fun z : Arena n => z.2.2 i) by fun_prop)).sub
    (e.comp (show Continuous (fun z : Arena n => z.2.1 i) by fun_prop))).abs) (by fun_prop)

def bill (v R : ℝ) (f : Rule n) (z : Arena n) :=
  z.1.2 - |extended v R (channel z.1.1 f z.2.2) - extended v R (channel z.1.1 f z.2.1)|
lemma bill_cont (hv : Scale v R) (rp : 0 ≤ R) (f : Rule n) :
    Continuous (bill v R f) := by
  have e := extended_cont hv rp
  have k := cont_avg f
  unfold bill channel flip
  fun_prop

lemma Cert.uniform_rule (c : Cert m h B u b C (v^2) R) (vp : 0 < v) (pd : 0 < d)
    (qd : d ≤ 4) (f : Rule (2*m)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ z ∈ region (2*m) v R d, ε ≤ bill v R f z := by
  have hv := c.metric vp
  have ne : (region (2*m) v R d).Nonempty := by
    refine ⟨((0,d),(fun _ => 1/2,fun _ => 1/2)),
      ⟨⟨⟨le_rfl,c.rp.le⟩,⟨le_rfl,qd⟩⟩,fun _ => c.center,fun _ => c.center⟩,?_⟩
    intro i
    simpa using pd.le
  obtain ⟨z,hz,mn⟩ := (region_compact (2*m) hv c.rp.le d).exists_isMinOn ne
    (bill_cont hv c.rp.le f).continuousOn
  refine ⟨bill v R f z,?_,fun y hy => mn hy⟩
  have hr := hz.1.1.1
  have hd := hz.1.1.2
  have hx := hz.1.2.1
  have hy := hz.1.2.2
  have bound (i) : distP v (z.2.1 i) (z.2.2 i) ≤ z.1.2 := by
    have e := hz.2 i
    rw [extended_eq (hx i),extended_eq (hy i)] at e
    exact e
  unfold bill
  rw [extended_eq (c.output hr.1 hr.2 f hy),extended_eq (c.output hr.1 hr.2 f hx)]
  exact sub_pos.mpr (c.strict_step vp hr.1 hr.2 f hx hy (pd.trans_le hd.1) bound)

theorem Cert.uniform_step (c : Cert m h B u b C (v^2) R) (vp : 0 < v) (pd : 0 < d)
    (qd : d ≤ 4) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (r D : ℝ) (f : Rule (2*m)) (x y : VectorR (2*m)),
      0 ≤ r → r ≤ R → d ≤ D → D ≤ 4 → (∀ i, x i ∈ bandR R) → (∀ i, y i ∈ bandR R) →
      (∀ i, distP v (x i) (y i) ≤ D) → distP v (channel r f x) (channel r f y) ≤ D-ε := by
  classical
  choose E ep he using c.uniform_rule vp pd qd
  obtain ⟨g,_,eg⟩ := Finset.exists_min_image Finset.univ E Finset.univ_nonempty
  refine ⟨E g,ep g,?_⟩
  intro r D f x y pr lr l h hx hy b
  have j : ((r,D),(x,y)) ∈ region (2*m) v R d := by
    refine ⟨⟨⟨⟨pr,lr⟩,⟨l,h⟩⟩,hx,hy⟩,?_⟩
    intro i
    change |extended v R (y i)-extended v R (x i)| ≤ D
    rw [extended_eq (hx i),extended_eq (hy i)]
    exact b i
  have e := (eg f (Finset.mem_univ _)).trans (he f _ j)
  change E g ≤ D-|extended v R (channel r f y)-extended v R (channel r f x)| at e
  rw [extended_eq (c.output pr lr f hy),extended_eq (c.output pr lr f hx)] at e
  unfold distP;linarith
end Noisy.All
end
end Part39

/-! ## 40. Bounded -/
section Part40
noncomputable section
namespace Noisy.All
open Set

variable {k : ℕ} {ι : Type} {a b : Asn ι}
open Classical in
def near : ℕ → Tree k ι → Finset ι
  | _, .var i => {i}
  | _, .const _ => ∅
  | 0, .node _ _ _ => ∅
  | n+1, .node _ _ xs => Finset.univ.biUnion (fun i => near n (xs i))

lemma near_card (p : 0 < k) (n : ℕ) (t : Tree k ι) : (near n t).card ≤ k^n := by
  classical
  induction n generalizing t with
  | zero => cases t <;> simp [near]
  | succ n ih =>
    cases t with
    | var i => simpa [near] using (show 1 ≤ k^(n+1) from Nat.one_le_pow _ _ p)
    | const b => simp [near]
    | node r f xs =>
      rw [near]
      apply Finset.card_biUnion_le.trans
      apply (Finset.sum_le_sum (fun i _ => ih (xs i))).trans
      simp [pow_succ',mul_comm]

lemma view_same (n : ℕ) (t : Tree k ι) (h : ∀ i ∈ near n t, a i = b i) :
    view a t = view b t := by
  cases t with
  | var i => simp [view,h i (by simp [near])]
  | const _ | node _ _ _ => rfl

variable {m : ℕ} {h B u b0 C v R A d ε : ℝ}
lemma Cert.inner (c : Cert m h B u b0 C (v^2) R) (a : Asn ι) (t : Tree (2*m) ι)
    (ht : respects (fun r => 0 ≤ r ∧ r ≤ R) t) : innerP a t ∈ bandR R := by
  induction t with
  | var i | const i => exact c.center
  | node r f xs ih =>
    change flip r (avg f (fun i => prob a (xs i))) ∈ bandR R
    rw [clamp]
    exact c.output ht.1.1 ht.1.2 _ (fun i => ih i (ht.2 i))

def ceiling (d ε : ℝ) (n : ℕ) := max d (4-(n:ℝ)*ε)
lemma ceiling_step (p : 0 < ε) (n : ℕ) (d : ℝ) :
    ceiling d ε n-ε ≤ ceiling d ε (n+1) := by
  unfold ceiling
  rw [sub_le_iff_le_add,max_le_iff,Nat.cast_succ]
  constructor
  · linarith only [p,le_max_left d (4-((n:ℝ)+1)*ε)]
  linarith only [le_max_right d (4-((n:ℝ)+1)*ε)]

theorem Cert.at_depth (c : Cert m h B u b0 C (v^2) R) (vp : 0 < v)
    (pd : 0 < d) (qd : d ≤ 4) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (ι : Type) (n : ℕ) (t : Tree (2*m) ι) (a b : Asn ι),
    respects (fun r => 0 ≤ r ∧ r ≤ R) t → (∀ i ∈ near n t, a i = b i) →
    distP v (innerP a t) (innerP b t) ≤ ceiling d ε n := by
  classical
  obtain ⟨ε,p,w⟩ := c.uniform_step vp pd qd
  refine ⟨ε,p,?_⟩
  intro I n t a b ht agree
  induction n generalizing t with
  | zero =>
    have ha := c.inner a t ht
    have hb := c.inner b t ht
    have e : |innerP b t-innerP a t| ≤ 1 :=
      abs_le.mpr ⟨by linarith [ha.2,hb.1,c.rh],by linarith [ha.1,hb.2,c.rh]⟩
    apply (chart_limit (c.metric vp) ha hb).trans
    exact le_trans (show 4*|innerP b t-innerP a t| ≤ 4 by linarith)
      (by simp [ceiling])
  | succ n ih =>
    have pd' : 0 ≤ ceiling d ε (n+1) := pd.le.trans (le_max_left _ _)
    cases t with
    | var _ | const _ => simpa [innerP,distP] using pd'
    | node r f xs =>
      have sub (i : Fin (2*m)) (j : I) (hj : j ∈ near n (xs i)) : a j = b j := by
        apply agree
        rw [near]
        exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ i,hj⟩
      let X := fun i => innerP a (xs i)
      let Y := fun i => innerP b (xs i)
      let g := channel r (f ∘ feed b xs)
      have gx : innerP a (.node r f xs) = g X := by
        have same : feed a xs = feed b xs := by
          funext z i; exact congrFun (view_same n _ (sub i)) _
        change flip r (avg f (fun i => prob a (xs i))) = _
        rw [clamp,same];rfl
      have gy : innerP b (.node r f xs) = g Y := by
        change flip r (avg f (fun i => prob b (xs i))) = _
        rw [clamp];rfl
      have cap : ceiling d ε n ≤ 4 := max_le qd
        (sub_le_self _ (mul_nonneg (Nat.cast_nonneg _) p.le))
      rw [gx,gy]
      exact (w r (ceiling d ε n) (f ∘ feed b xs) X Y ht.1.1 ht.1.2 (le_max_left _ _) cap
        (fun i => c.inner a _ (ht.2 i)) (fun i => c.inner b _ (ht.2 i))
        (fun i => ih _ (ht.2 i) (sub i))).trans (ceiling_step p n _)

theorem Cert.upper (c : Cert m h B u b0 C A R) : bounded (2*m) ((1-R)/2) := by
  intro Δ pd
  let v := Real.sqrt A
  have vp : 0 < v := Real.sqrt_pos.mpr c.ap
  have cv : Cert m h B u b0 C (v^2) R := by
    rw [show v^2=A from Real.sq_sqrt c.ap.le];exact c
  let d := min (Δ/2) 4
  have hd : d < Δ := (min_le_left _ _).trans_lt (by linarith)
  obtain ⟨ε,p,a⟩ := cv.at_depth vp (show 0 < d by unfold d;positivity) (min_le_right _ _)
  obtain ⟨n,hn⟩ := exists_nat_gt (4/ε)
  rw [div_lt_iff₀ p] at hn
  refine ⟨(2*m)^n,?_⟩
  intro I t f ht sep
  rw [show 1-2*((1-R)/2) = R by ring] at ht
  refine ⟨near n t,near_card (by have := c.k.m2;omega) n t,?_⟩
  rintro j ⟨x,y,ab,ne⟩
  by_contra hj
  have eq : ∀ i ∈ near n t, x i = y i := fun i hi => ab i (fun e => hj (e ▸ hi))
  have w := a I n t x y ht eq
  have q : |prob y t-prob x t| ≤ distP v (innerP x t) (innerP y t) := by
    have z := chart_lower (cv.metric vp) (cv.inner x t ht) (cv.inner y t ht)
    cases t with
    | var i => simp [prob,eq i (by simp [near]),innerP,distP]
    | const _ => simp [prob,innerP,distP]
    | node _ _ _ => exact z
  have b : ceiling d ε n < Δ := max_lt hd (by linarith)
  exact (not_lt_of_ge (sep x y ne)) ((q.trans w).trans_lt b)
end Noisy.All
end
end Part40

/-! ## 41. Pads -/
section Part41
noncomputable section
namespace Noisy.All
open Set

variable {n : ℕ} {ι : Type} {r : ℝ}
def Pure (r : ℝ) (t : Tree n ι) := respects (· = r) t
lemma Pure.valid {x : Tree n ι} (hx : Pure r x) (hr : InUnit r) :
    respects (fun s => 0 ≤ s ∧ s ≤ 1) x := by
  induction x with
  | var _ | const _ => trivial
  | node s f v ih =>
    have e : s = r := hx.1
    exact ⟨e.symm ▸ hr,fun i => ih i (hx.2 i)⟩

def first (n : ℕ) : Rule (n+1) := fun w => w 0
def branch (f g : Rule n) : Rule (n+1) := fun w => if w 0 then f (Fin.tail w) else g (Fin.tail w)
def skip (f : Rule n) := branch f f
lemma fixed (b : Bool) (x : VectorR n) : avg (fun _ => b) x = bit b := by
  cases b <;> simp [bit,avg,row,mu_sum]
lemma first_ave (p : ℝ) (x : VectorR n) : avg (first n) (Fin.cons p x) = p := by
  rw [avg_cons,show child (first n) true = (fun _ => true) from rfl,
    show child (first n) false = (fun _ => false) from rfl,fixed,fixed]
  simp [bit]
lemma branch_ave (p : ℝ) (x : VectorR n) (f g : Rule n) :
    avg (branch f g) (Fin.cons p x) = p*avg f x+(1-p)*avg g x := by
  rw [avg_cons]
  have a : child (branch f g) true = f := by funext w;simp [child,branch]
  have b : child (branch f g) false = g := by funext w;simp [child,branch]
  rw [a,b]
lemma skip_ave (p : ℝ) (x : VectorR n) (f : Rule n) :
    avg (skip f) (Fin.cons p x) = avg f x := by rw [skip,branch_ave];ring
abbrev prepend {α : Type} {k : ℕ} (x : α) (xs : Fin k → α) : Fin (k+1) → α := Fin.cons x xs
lemma prob_cons (a : Asn ι) (x : Tree n ι) {k : ℕ} (xs : Fin k → Tree n ι) :
    (fun i => prob a (prepend x xs i)) = Fin.cons (prob a x) (fun i => prob a (xs i)) := by
  funext i;cases i using Fin.cases <;> simp [prepend]
lemma cons_pure {k : ℕ} {x : Tree n ι} {xs : Fin k → Tree n ι}
    (a : Pure r x) (b : ∀ i, Pure r (xs i)) :
    ∀ i, Pure r (prepend x xs i) := by
  intro i;cases i using Fin.cases
  · exact a
  · exact b _
lemma pick (hn : 3 ≤ n) {s x y : Tree n ι} (hs : Pure r s) (hx : Pure r x) (hy : Pure r y) :
    ∃ u : Tree n ι, Pure r u ∧ ∀ a, prob a u = flip r (prob a s*prob a x+(1-prob a s)*prob a y) := by
  obtain ⟨k,h⟩ : ∃ k, n=k+3 := ⟨n-3,by omega⟩
  subst n
  let pad : Fin k → Tree (k+3) ι := fun _ => .const false
  let xs := prepend s (prepend x (prepend y pad))
  let f := branch (first (k+1)) (skip (first k))
  refine ⟨.node r f xs,⟨rfl,cons_pure hs (cons_pure hx (cons_pure hy (fun _ => trivial)))⟩,?_⟩
  intro a
  simp only [prob,channel,xs,prob_cons,f,branch_ave,first_ave,skip_ave]

def atten (r : ℝ) := r*(noise r)^2
def room (r : ℝ) := r*(1-(noise r)^2)
lemma faint (hn : 4 ≤ n) {x y : Tree n ι} (hx : Pure r x) (hy : Pure r y) :
    ∃ u : Tree n ι, Pure r u ∧ ∀ a, prob a u =
      1/2 + atten r*(prob a x-1/2) + room r*(prob a y-1/2) := by
  obtain ⟨k,h⟩ : ∃ k, n=k+4 := ⟨n-4,by omega⟩
  subst n
  let pad : Fin k → Tree (k+4) ι := fun _ => .const false
  let z : Tree (k+4) ι := .node r (fun _ => false) (fun _ => .const false)
  have hz : Pure r z := ⟨rfl,fun _ => trivial⟩
  have law (a) : prob a z = noise r := by
    simp only [prob,z,channel,fixed,noise,flip,bit,Bool.false_eq_true,if_false]
    ring
  let xs := prepend z (prepend z (prepend x (prepend y pad)))
  let f := branch (branch (first (k+1)) (skip (first k))) (skip (skip (first k)))
  refine ⟨.node r f xs,⟨rfl,cons_pure hz (cons_pure hz (cons_pure hx (cons_pure hy (fun _ => trivial))))⟩,?_⟩
  intro a
  rw [prob]
  simp only [channel,xs,prob_cons,f,branch_ave,first_ave,skip_ave,law,atten,room,flip]
  ring
end Noisy.All
end
end Part41

/-! ## 42. Bank -/
section Part42
noncomputable section
namespace Noisy.All
open Set

variable {n k : ℕ} {ι : Type} {r : ℝ}

/-- All the constants realizable by finite noisy trees. Membership in
closure is used only to select a finite tree at a specified tolerance. -/
def bank (ι : Type) (n : ℕ) (r : ℝ) : Set ℝ :=
  {p | ∃ t : Tree n ι, Pure r t ∧ ∀ a, prob a t = p}
lemma bank_zero (ι : Type) (n : ℕ) (r : ℝ) : (0:ℝ) ∈ bank ι n r :=
  ⟨.const false,trivial,fun _ => rfl⟩
lemma bank_map (ι : Type) (r : ℝ) (f : Rule n) :
    MapsTo (channel r f) (univ.pi (fun _ => bank ι n r)) (bank ι n r) := by
  intro x hx
  choose t ht e using (show ∀ i, ∃ t : Tree n ι, Pure r t ∧ ∀ a, prob a t = x i
    from fun i => hx i (mem_univ _))
  refine ⟨.node r f t,⟨rfl,ht⟩,?_⟩
  intro a;rw [prob,show (fun i => prob a (t i)) = x from funext fun i => e i a]
lemma bank_closed (f : Rule n) {x : VectorR n} (hx : ∀ i, x i ∈ closure (bank ι n r)) :
    channel r f x ∈ closure (bank ι n r) := by
  have cont : Continuous (channel r f) := by have := cont_avg f;unfold channel flip;fun_prop
  exact (bank_map ι r f).closure cont (mem_closure_pi.mpr (fun i _ => hx i))

lemma dyadic (k : ℕ) {x : ℝ} (hx : InUnit x) :
    ∃ f : Rule k, |x-avg f (fun _ => 1/2)| ≤ (1/2:ℝ)^(k+1) := by
  induction k generalizing x with
  | zero =>
    rcases le_total x (1/2) with l|l
    · refine ⟨fun _ => false,?_⟩
      rw [fixed,abs_le];constructor <;> norm_num [bit] <;> linarith [hx.1]
    · refine ⟨fun _ => true,?_⟩
      rw [fixed,abs_le];constructor <;> norm_num [bit] <;> linarith [hx.2]
  | succ k ih =>
    rcases le_total x (1/2) with l|l
    · obtain ⟨g,e⟩ := ih (x:=2*x) ⟨by linarith [hx.1],by linarith⟩
      refine ⟨branch (fun _ => false) g,?_⟩
      rw [flat k,branch_ave,fixed,pow_succ _ (k+1),abs_le]
      rw [abs_le] at e
      simp only [bit,Bool.false_eq_true,if_false]
      constructor <;> linarith
    obtain ⟨g,e⟩ := ih (x:=2*x-1) ⟨by linarith,by linarith [hx.2]⟩
    refine ⟨branch (fun _ => true) g,?_⟩
    rw [flat k,branch_ave,fixed,pow_succ _ (k+1),abs_le]
    rw [abs_le] at e
    simp only [bit,if_true]
    constructor <;> linarith

lemma buffer (n : ℕ) (ι : Type) (r : ℝ) (j : ℕ) :
    1/2-r^j/2 ∈ bank ι (n+1) r := by
  induction j with
  | zero => simpa using bank_zero ι (n+1) r
  | succ j ih =>
    have f := bank_map ι r (first n) (show (fun _ : Fin (n+1) => 1/2-r^j/2) ∈ univ.pi (fun _ => bank ι (n+1) r) from fun _ _ => ih)
    unfold channel flip at f
    rw [flat,first_ave] at f
    rw [show 1/2-r^(j+1)/2 = 1/2+r*(1/2-r^j/2-1/2) by ring]
    exact f

lemma fair (n : ℕ) (ι : Type) (p : 0 < r) (q : r < 1) :
    (1/2:ℝ) ∈ closure (bank ι (n+1) r) := by
  apply Metric.mem_closure_iff.mpr
  intro ε he
  obtain ⟨j,e⟩ := exists_pow_lt_of_lt_one he q
  refine ⟨_,buffer n ι r j,?_⟩
  rw [Real.dist_eq,sub_sub_cancel,abs_of_pos (by positivity)]
  linarith [pow_pos p j]

lemma closed_digit (f : Rule k) (p : 0 < r) (q : r < 1) {y : ℝ}
    (hy : y ∈ closure (bank ι (k+2) r)) :
    flip r (1/2*y+(1-1/2)*avg f (fun _ => 1/2)) ∈ closure (bank ι (k+2) r) := by
  let x : VectorR k := fun _ => 1/2
  let w : VectorR (k+2) := Fin.cons (1/2) (Fin.cons y x)
  have l : ∀ i, w i ∈ closure (bank ι (k+2) r) := by
    intro i
    cases i using Fin.cases
    · exact fair (k+1) ι p q
    rename_i i
    cases i using Fin.cases
    · exact hy
    · exact fair (k+1) ι p q
  have h := bank_closed (branch (first k) (skip f)) l
  unfold channel w at h
  rw [branch_ave,first_ave,skip_ave] at h
  exact h
end Noisy.All
end
end Part42

/-! ## 43. Digits -/
section Part43
noncomputable section
namespace Noisy.All
open Set

variable {n k : ℕ} {ι : Type} {r : ℝ}
structure Usable (n : ℕ) (r : ℝ) : Prop where
  enough : 4 ≤ n
  pos : 0 < r
  lt : r < 1
  size : 1 ≤ (n:ℝ)*r^2
lemma Usable.att (hr : Usable n r) : 0 < atten r := by
  have p : 0 < noise r := by unfold noise;linarith [hr.lt]
  exact mul_pos hr.pos (sq_pos_of_pos p)
lemma Usable.room_pos (hr : Usable n r) : 0 < All.room r := by
  have w : 0 < 1-(noise r)^2 := by unfold noise;nlinarith [hr.pos,hr.lt]
  exact mul_pos hr.pos w
lemma Usable.unit (hr : Usable n r) : InUnit r := ⟨hr.pos.le,hr.lt.le⟩
lemma Usable.band (hr : Usable n r) : atten r ≤ All.room r ∧ atten r ≤ 1 := by
  have e : (noise r)^2 ≤ 1/2 := by unfold noise;nlinarith [hr.pos,hr.lt]
  unfold atten All.room
  constructor <;> nlinarith only [mul_le_mul_of_nonneg_left e hr.pos.le,hr.pos,hr.lt]
lemma digits_size (k : ℕ) (l : 2 ≤ k) :
    16*((k:ℝ)+2)*((1/2:ℝ)^(k+1))^2 ≤ 1 := by
  induction k,l using Nat.le_induction with
  | base => norm_num
  | succ k _ ih =>
    rw [Nat.cast_succ,pow_succ _ (k+1)]
    linarith only [ih,show 0 ≤ (3*(k:ℝ)+5)*((1/2:ℝ)^(k+1))^2 by positivity]
lemma Usable.grid (hr : Usable (k+2) r) : (1/2:ℝ)^(k+1) ≤ r/4 := by
  have u := hr.size
  push_cast at u
  have e := digits_size k (by have := hr.enough;omega)
  have d : 16*((1/2:ℝ)^(k+1))^2 ≤ r^2 := by
    apply le_of_mul_le_mul_left _ (show 0 < (k:ℝ)+2 by positivity)
    linarith only [u,e]
  nlinarith [hr.pos]

lemma Usable.tails (hr : Usable (k+2) r) (ι : Type) {z : ℝ} (hz : |z| ≤ r/4) (j : ℕ) :
    ∃ y ∈ closure (bank ι (k+2) r), |1/2+z-y| ≤ r^j := by
  have p := hr.pos
  have q := hr.lt
  induction j generalizing z with
  | zero =>
    refine ⟨0,subset_closure (bank_zero _ _ _),?_⟩
    rw [abs_le] at hz ⊢
    rw [pow_zero]
    constructor <;> linarith
  | succ j ih =>
    let x := 1/2+2*z/r
    have e : r*x=r/2+2*z := by unfold x;field_simp;ring
    have ux : InUnit x := by
      rw [abs_le] at hz
      constructor <;> apply le_of_mul_le_mul_left _ p <;> rw [e] <;> linarith only [hz.1,hz.2]
    obtain ⟨f,hf⟩ := dyadic k ux
    let d := avg f (fun _ => 1/2)
    obtain ⟨y,hy,m⟩ := ih (z:=x-d) (hf.trans hr.grid)
    refine ⟨_,closed_digit f p q hy,?_⟩
    have a : 1/2+z-flip r (1/2*y+(1-1/2)*d) = (1/2+(x-d)-y)*(r/2) := by
      unfold flip;linarith only [e]
    rw [a,abs_mul,abs_of_pos (show 0 < r/2 by positivity),pow_succ]
    exact mul_le_mul m (by linarith) (by positivity) (by positivity)

theorem Usable.coin (hr : Usable n r) {z ε : ℝ} (hz : |z| ≤ r/4) (p : 0 < ε) :
    ∃ t : Tree n ι, Pure r t ∧ ∀ a, |prob a t-(1/2+z)| < ε := by
  obtain ⟨k,h⟩ : ∃ k, n=k+2 := ⟨n-2,by have := hr.enough;omega⟩
  subst n
  obtain ⟨j,w⟩ := exists_pow_lt_of_lt_one (half_pos p) hr.lt
  obtain ⟨y,hy,m⟩ := hr.tails ι hz j
  obtain ⟨v,⟨t,ht,b⟩,e⟩ := Metric.mem_closure_iff.mp hy (ε/2) (half_pos p)
  refine ⟨t,ht,?_⟩
  intro a
  rw [Real.dist_eq,abs_lt] at e
  rw [b,abs_lt]
  rw [abs_le] at m
  constructor <;> linarith

lemma Usable.translate (hr : Usable n r) {x : Tree n ι} (hx : Pure r x)
    {s t d : ℝ} (hd : 0 < d) (h : |t-1/2-atten r*(s-1/2)| ≤ room r * (r/4)) :
    ∃ y : Tree n ι, Pure r y ∧ ∀ a, |prob a y-(t+atten r*(prob a x-s))| < d := by
  let z := (t-1/2-atten r*(s-1/2))/room r
  have k := hr.room_pos
  have hz : |z| ≤ r/4 := by
    unfold z;rw [abs_div,abs_of_pos k,div_le_iff₀ k];linarith
  obtain ⟨y,hy,eq⟩ := hr.coin (ι:=ι) hz (div_pos hd k)
  obtain ⟨u,hu,eu⟩ := faint hr.enough hx hy
  refine ⟨u,hu,?_⟩
  intro a
  have v : room r*z = t-1/2-atten r*(s-1/2) := mul_div_cancel₀ _ k.ne'
  have g : prob a u-(t+atten r*(prob a x-s)) = room r*(prob a y-(1/2+z)) := by
    linarith only [v,eu a]
  rw [g,abs_mul,abs_of_pos k,mul_comm]
  exact (lt_div_iff₀ k).mp (eq a)
end Noisy.All
end
end Part43

/-! ## 44. RestoreBase -/
section Part44
noncomputable section
namespace Noisy.All
open Set

/-- Strict majority and its diagonal derivative. -/
def M (m : ℕ) := F (2*m) (m+1)
def D (m : ℕ) (p : ℝ) := 2*(m:ℝ)*bin (2*m-1) m p
def K (m : ℕ) (p : ℝ) := (p-1/2)*D m p + M m p - 1/2
def beta (m : ℕ) (p : ℝ) := (1-1/D m p)/2
def rev (m : ℕ) (r x : ℝ) := flip r (1-M m x)
variable {m : ℕ} {h B u b C a R x y r : ℝ}
theorem derM (hm : 2 ≤ m) (p : ℝ) : HasDerivAt (M m) (D m p) p := by
  have v := VZ (2*m-1) m p 1
  rw [Z_bin,show ((2*m-1:ℕ):ℝ)+1=((2*m-1+1:ℕ):ℝ) by simp,
    show 2*m-1+1=2*m by omega,Nat.cast_mul,Nat.cast_ofNat,mul_one] at v
  unfold M D
  rw [← v]
  exact Fder _ _ _
lemma monoM (hm : 2 ≤ m) (hx : InUnit x) (hy : InUnit y) (le : x ≤ y) :
    M m x ≤ M m y := by
  apply incr (df:=D m) le (fun z _ => derM hm z)
  intro z hz
  unfold D
  rw [← Z_bin]
  exact mul_nonneg (by positivity) (Zpos ⟨hx.1.trans hz.1,hz.2.trans hy.2⟩ _ _)

lemma Kind.der_eq (k : Kind m h B) (x : ℝ) :
    D m (unitP h x) = 2*(m:ℝ)*B*ell m h x := by
  unfold D;rw [← Z_bin,k.Zmid];ring
lemma Kind.prob_eq (k : Kind m h B) (x : ℝ) :
    M m (unitP h x) = 1/2+B*tail m h B x := by
  unfold M tail
  rw [mul_div_cancel₀ _ k.bp.ne'];ring
lemma Kind.K_eq (k : Kind m h B) (x : ℝ) :
    K m (unitP h x) = B*(x*ell m h x+tail m h B x) := by
  unfold K
  rw [k.der_eq,k.prob_eq]
  have e : unitP h x-1/2 = h*x := by unfold unitP;ring
  rw [e]
  linarith only [congrArg (fun z => z*B*x*ell m h x) k.scale]
lemma Kind.from_coord (k : Kind m h B) (x : ℝ) :
    unitP h ((x-1/2)/h) = x := by
  unfold unitP;rw [mul_div_cancel₀ _ k.hp.ne'];ring
lemma Cert.der_inv (c : Cert m h B u b C a R) : R*D m (unitP h u) = 1 := by
  rw [c.k.der_eq]
  linarith only [c.k.scale,congrArg (fun z => 2*(m:ℝ)*z) c.inv]
lemma Kind.slope (k : Kind m h B) (u0 : 0 ≤ u) (l : unitP h u ≤ x)
    (v : x ≤ unitP h (1/2)) : D m (unitP h u) ≤ D m x := by
  have w : u ≤ (x-1/2)/h := by
    rw [le_div_iff₀ k.hp];unfold unitP at l;linarith only [l]
  have z : (x-1/2)/h ≤ 1/2 := by
    rw [div_le_iff₀ k.hp];unfold unitP at v;linarith only [v]
  have j := k.form.Lrise u0 w z
  rw [← k.from_coord x,k.der_eq,k.der_eq]
  exact mul_le_mul_of_nonneg_left j (by have := k.bp;positivity)
lemma Kind.rise (k : Kind m h B) (u0 : 0 ≤ u) (l : unitP h u ≤ x) (le : x ≤ y)
    (v : y ≤ unitP h (1/2)) :
    D m (unitP h u)*(y-x) ≤ M m y-M m x := by
  have d (t : ℝ) : HasDerivAt (fun z => D m (unitP h u)*(z-x)+M m x)
      (D m (unitP h u)) t := by
    simpa using ((((hasDerivAt_id' t).sub_const x).const_mul (D m (unitP h u))).add_const (M m x))
  have j := compare_der (df:=fun _ => D m (unitP h u)) (dg:=D m) le
    (fun z _ => d z) (fun z _ => derM k.m2 z) (by simp)
      (fun z hz => k.slope u0 (l.trans hz.1) (hz.2.trans v))
  linarith only [j]
lemma Cert.usable (c : Cert m h B u b C a R) (l : R < r) (q : r < 1) : Usable (2*m) r := by
  have i : h ≤ r^2 := c.r2.1.trans (pow_le_pow_left₀ c.rp.le l.le _)
  refine ⟨by have := c.k.m2;omega,c.rp.trans l,q,?_⟩
  push_cast
  linarith only [c.k.scale,mul_le_mul_of_nonneg_left i (show 0 ≤ 2*(m:ℝ) by positivity)]
end Noisy.All
end
end Part44

/-! ## 45. Fixed -/
section Part45
noncomputable section
namespace Noisy.All
open Set

variable {m : ℕ} {h B u b C a R x y r : ℝ}

/-- A bound uniform in arity for the displacement that needs to be implemented. -/
lemma shift_estimate (ph : 0 < h) (pr : 0 < r) (qr : r < 1) (ye : 8/9 ≤ y)
    (yr : r < 1/8 → 24/25 ≤ y) (c : h*y^2 ≤ 2/3*r^2)
    (xx : (1+y)*x ≤ y/2) : h*x ≤ room r*(r/4) := by
  have p : 0 < y := by linarith
  have k : 4/3 ≤ (1-(noise r)^2)*y*(1+y) := by
    rw [mul_assoc]
    rcases lt_or_ge r (1/8) with l|l
    · have v : 3/4 ≤ 1-(noise r)^2 := by unfold noise;nlinarith
      have t : 24/25*(1+24/25) ≤ y*(1+y) := by nlinarith [yr l]
      apply le_trans _ (mul_le_mul v t (by norm_num) (by linarith))
      norm_num
    · have v : 207/256 ≤ 1-(noise r)^2 := by unfold noise;nlinarith
      have t : 8/9*(1+8/9) ≤ y*(1+y) := by nlinarith
      apply le_trans _ (mul_le_mul v t (by norm_num) (by linarith))
      norm_num
  have w : 0 ≤ 1-(noise r)^2 := by unfold noise;nlinarith
  have e := mul_le_mul_of_nonneg_left k (show 0 ≤ h*y by positivity)
  have g := mul_le_mul_of_nonneg_right c (mul_nonneg w (show 0 ≤ 1+y by positivity))
  apply le_of_mul_le_mul_left _ (show 0 < 1+y by positivity)
  unfold room
  linarith only [mul_le_mul_of_nonneg_left xx ph.le,e,g]

lemma Cert.displacement (c : Cert m h B u b C a R) (l : R < r) (q : r < 1)
    (x0 : u ≤ x) (x1 : x ≤ 1/2) (eq : rev m r (unitP h x) = unitP h x) :
    unitP h x-1/2 ≤ room r*(r/4) := by
  have hr := c.usable l q
  have ph := c.k.hp
  have pr := hr.pos
  have bp := c.k.bp
  let y := r*B/h
  have yp : 0 < y := div_pos (mul_pos pr bp) ph
  have e : h*y = r*B := mul_div_cancel₀ _ ph.ne'
  have y1 : 1 < y*ell m h u := by
    apply lt_of_mul_lt_mul_left _ ph.le
    linarith only [congrArg (fun z => z*ell m h u) e,c.inv,
      mul_lt_mul_of_pos_right l (mul_pos bp c.s.u_pos)]
  have y2 := mul_le_mul_of_nonneg_left c.hi yp.le
  have y3 : 8/9 ≤ y := by
    linarith only [y1,y2,mul_le_mul_of_nonneg_left c.k.hq yp.le]
  have y4 : r < 1/8 → 24/25 ≤ y := by
    intro t
    have a : h ≤ 1/64 := by nlinarith [c.r2.1,c.rp]
    linarith only [y1,y2,mul_le_mul_of_nonneg_left a yp.le]
  have y5 : h*y^2 ≤ 2/3*r^2 := by
    apply le_of_mul_le_mul_left _ ph
    linarith only [mul_le_mul_of_nonneg_left c.k.upper (sq_nonneg r),congrArg (fun z => z^2) e]
  have v : x ∈ span := ⟨by linarith [c.s.ul],by linarith⟩
  have y6 : (1+y)*x ≤ y/2 := by
    apply le_of_mul_le_mul_left _ ph
    have j := mul_le_mul_of_nonneg_left (c.s.Hlo v) (mul_pos pr bp).le
    unfold rev flip at eq
    rw [c.k.prob_eq] at eq
    have h' : unitP h x = 1/2+h*x := rfl
    linarith only [j,eq,e,h',congrArg (fun z => z*x) e]
  linarith only [shift_estimate ph pr q y3 y4 y5 y6,show unitP h x=1/2+h*x from rfl]

lemma Cert.hot (c : Cert m h B u b C a R) (l : R < r) :
    1 < r*D m (unitP h u) := by
  have pd : 0 < D m (unitP h u) := pos_of_mul_pos_right
    (show 0 < R*D m (unitP h u) by rw [c.der_inv];norm_num) c.rp.le
  linarith only [mul_lt_mul_of_pos_right l pd,c.der_inv]
lemma Cert.fixed (c : Cert m h B u b C a R) (l : R < r) :
    ∃ x, u < x ∧ x < 1/2 ∧ rev m r (unitP h x) = unitP h x := by
  have pr := c.rp.trans l
  have ph := c.k.hp
  let f := fun x => rev m r (unitP h x)-unitP h x
  have l0 : 0 < f u := by
    have a : K m (unitP h u) = 0 := by rw [c.k.K_eq,c.s.root,mul_zero]
    have b := mul_lt_mul_of_pos_right (c.hot l)
      (show 0 < unitP h u-1/2 by unfold unitP;linarith [mul_pos ph c.s.ul])
    unfold K at a
    unfold f rev flip
    linarith only [b,congrArg (fun z => r*z) a]
  have h0 : f (1/2) < 0 := by
    have a : 0 ≤ tail m h B (1/2) := by
      linarith only [c.s.Hlo (show (1/2:ℝ) ∈ span by norm_num [span])]
    unfold f rev flip
    rw [c.k.prob_eq]
    linarith only [ph,mul_nonneg (mul_pos pr c.k.bp).le a,show unitP h (1/2)=1/2+h*(1/2) from rfl]
  have fc : Continuous f := by
    have ct : Continuous (M m) := continuous_iff_continuousAt.mpr
      (fun _ => (derM c.k.m2 _).continuousAt)
    unfold f rev flip unitP;fun_prop
  obtain ⟨z,⟨j,k⟩,v⟩ := intermediate_value_Icc' (show u ≤ 1/2 by linarith [c.s.ur])
    fc.continuousOn (show (0:ℝ) ∈ Icc _ _ from ⟨h0.le,l0.le⟩)
  refine ⟨z,j.lt_of_ne ?_,k.lt_of_ne ?_,sub_eq_zero.mp v⟩
  · intro e;rw [e] at l0;linarith
  · intro e;rw [← e] at h0;linarith
end Noisy.All
end
end Part45

/-! ## 46. Decision -/
section Part46
noncomputable section
namespace Noisy.All
variable {k : ℕ} {ι : Type}
/-- A complete decision tree gives exactly the same attenuated margin on every row. -/
lemma decision (nk : 3 ≤ k) (r : ℝ) (S : Finset ι) (f : Asn ι → Bool)
    (dep : ∀ a b, (∀ i ∈ S, a i = b i) → f a = f b) :
    ∃ t : Tree k ι, Pure r t ∧ ∀ a,
       prob a t = 1/2 + r^S.card*(bit (f a)-1/2) := by
  classical
  induction S using Finset.induction_on generalizing f with
  | empty =>
    let a0 : Asn ι := fun _ => false
    refine ⟨.const (f a0),trivial,fun a => ?_⟩
    rw [dep a a0 (by simp)]
    simp [prob]
  | @insert j S hj ih =>
    let g (d : Bool) (a : Asn ι) := f (Function.update a j d)
    have agrees (d : Bool) (a b : Asn ι) (h : ∀ i ∈ S, a i = b i) : g d a = g d b := by
      apply dep
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl|h'
      · simp
      · have e : i ≠ j := by rintro rfl;contradiction
        simp [e,h i h']
    obtain ⟨x,hx,px⟩ := ih (g true) (agrees true)
    obtain ⟨y,hy,py⟩ := ih (g false) (agrees false)
    obtain ⟨v,hv,ev⟩ := pick nk (s:=.var j) trivial hx hy
    refine ⟨v,hv,fun a => ?_⟩
    have e : g (a j) a = f a := by simp [g]
    rw [ev,px,py,Finset.card_insert_of_not_mem hj,pow_succ]
    cases h : a j <;> rw [h] at e <;> simp [prob,bit,h,e,flip] <;> ring

theorem tiny (nk : 3 ≤ k) (r : ℝ) (hr : 0 < r) [Finite ι] (f : Asn ι → Bool) :
    ∃ t : Tree k ι, Pure r t ∧ ∃ d : ℝ, 0 < d ∧
      ∀ a, prob a t = if f a then 1/2+d else 1/2-d := by
  classical
  letI := Fintype.ofFinite ι
  obtain ⟨t,ht,p⟩ := decision nk r Finset.univ f fun a b h => congrArg f (funext fun i => h i (Finset.mem_univ i))
  refine ⟨t,ht,r^(Fintype.card ι)/2,by positivity,fun a => ?_⟩
  rw [p]
  cases f a <;> simp [bit] <;> ring

theorem noiseless (nk : 3 ≤ k) : uniform k 0 := by
  refine ⟨1/4,by norm_num,?_⟩
  intro I _
  letI := Fintype.ofFinite I
  intro f
  obtain ⟨t,ht,p⟩ := decision nk 1 Finset.univ f fun a b h => congrArg f (funext fun i => h i (Finset.mem_univ i))
  rw [show (1:ℝ)-2*0=1 by ring]
  refine ⟨t,ht,fun a => ?_⟩
  rw [p]
  cases f a <;> norm_num [bit]
end Noisy.All
end
end Part46

/-! ## 47. Restore -/
section Part47
noncomputable section
namespace Noisy.All
open Set

variable {m : ℕ} {h B u b C a R x t d g r : ℝ}
structure Restores (m : ℕ) (r t d g : ℝ) : Prop where
  width : 0 < d
  gain : 1 < g
  left : 1/2 < t
  shift : t-1/2 ≤ room r*(r/4)
  low : ∀ w x, 0 < w → w ≤ d → InUnit x → x ≤ t-w → t+g*w ≤ rev m r x
  high : ∀ w x, 0 < w → w ≤ d → InUnit x → t+w ≤ x → rev m r x ≤ t-g*w

theorem Cert.restore (c : Cert m h B u b C a R) (l : R < r) (q : r < 1) :
    ∃ t d, Restores m r t d (r*D m (unitP h u)) := by
  have hr := c.usable l q
  obtain ⟨x,le,ri,e⟩ := c.fixed l
  let t := unitP h x
  have ph := c.k.hp
  have left : unitP h u < t := by
    unfold t unitP;linarith only [mul_lt_mul_of_pos_left le ph]
  have right : t < unitP h (1/2) := by
    unfold t unitP;linarith only [mul_lt_mul_of_pos_left ri ph]
  have z0 : 1/2 < unitP h u := by unfold unitP;linarith only [mul_pos ph c.s.ul]
  have z1 := (c.k.pu (show (1/2:ℝ) ∈ span by norm_num [span])).2
  have fixed : flip r (1-M m t) = t := e
  unfold flip at fixed
  let d := min (t-unitP h u) (unitP h (1/2)-t)
  have dp : 0 < d := lt_min (sub_pos.mpr left) (sub_pos.mpr right)
  have bl : d ≤ t-unitP h u := min_le_left _ _
  have bh : d ≤ unitP h (1/2)-t := min_le_right _ _
  refine ⟨t,d,dp,c.hot l,z0.trans left,c.displacement l q le.le ri.le e,?_,?_⟩
  · intro w y hw wd hy s
    have ma := monoM c.k.m2 hy (show InUnit (t-w) from ⟨by linarith,by linarith⟩) s
    have mb := c.k.rise (x:=t-w) c.s.ul.le (by linarith) (by linarith) right.le
    unfold rev flip
    linarith only [fixed,mul_le_mul_of_nonneg_left ma hr.pos.le,
      mul_le_mul_of_nonneg_left mb hr.pos.le]
  · intro w y hw wd hy s
    have ma := monoM c.k.m2 (show InUnit (t+w) from ⟨by linarith,by linarith⟩) hy s
    have mb := c.k.rise (y:=t+w) c.s.ul.le left.le (by linarith) (by linarith)
    unfold rev flip
    linarith only [fixed,mul_le_mul_of_nonneg_left ma hr.pos.le,
      mul_le_mul_of_nonneg_left mb hr.pos.le]

variable {ι : Type}
def invert (r : ℝ) (t : Tree (2*m) ι) : Tree (2*m) ι :=
  .node r (fun w => !(cut _ (m+1) w)) (fun _ => t)
lemma pure_invert {y : Tree (2*m) ι} (h : Pure r y) : Pure r (invert r y) := ⟨rfl,fun _ => h⟩
lemma invavg {n : ℕ} (f : Rule n) (p : VectorR n) :
    avg (fun w => !(f w)) p = 1-avg f p := by
  unfold avg
  rw [← mu_sum p,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro w _
  cases a : f w <;> simp [row,a]
lemma invert_law (z : Asn ι) (r : ℝ) (y : Tree (2*m) ι) :
    prob z (invert r y) = rev m r (prob z y) := by
  unfold invert
  rw [prob,channel,invavg];rfl
end Noisy.All
end
end Part47

/-! ## 48. Amplify -/
section Part48
noncomputable section
namespace Noisy.All
variable {ι : Type} {m : ℕ} {v p R r t s b g : ℝ}
def Band (t d : ℝ) (f : Asn ι → Bool) (x : Tree (2*m) ι) :=
  ∀ a, if f a then t+d ≤ prob a x else prob a x ≤ t-d

variable {d : ℝ} {f : Asn ι → Bool} {x : Tree (2*m) ι}
lemma Band.weaken {e : ℝ} (h : Band t d f x) (le : e ≤ d) : Band t e f x := by
  intro a
  have q := h a
  cases z : f a <;> simp [z] at q ⊢ <;> linarith

lemma amplify (hr : Usable (2*m) r) (s : Restores m r t b g) (hd : 0 < d) (db : d ≤ b)
    (hx : Pure r x) (h : Band t d f x) :
    Band t (g*d) (fun a => !(f a)) (invert r x) := by
  intro a
  have q := h a
  have hu := prob_unit a x (hx.valid hr.unit)
  rw [invert_law]
  cases z : f a <;> simp [z] at q ⊢
  · exact s.low d _ hd db hu q
  · exact s.high d _ hd db hu q

theorem restored (hr : Usable (2*m) r) (s : Restores m r t b g) (hd : 0 < d)
    (hx : Pure r x) (h : Band t d f x) :
    ∃ y : Tree (2*m) ι, Pure r y ∧ Band t b f y := by
  have pg : 0 < g := by linarith [s.gain]
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (b/d) (show 1 < g*g by nlinarith [s.gain])
  rw [div_lt_iff₀ hd] at hn
  induction n generalizing x d with
  | zero =>
    simp only [pow_zero,one_mul] at hn
    exact ⟨x,hx,h.weaken hn.le⟩
  | succ n ih =>
    by_cases h0 : b ≤ d
    · exact ⟨x,hx,h.weaken h0⟩
    have hb1 := amplify hr s hd ((lt_of_not_ge h0).le) hx h
    have hb2 := amplify hr s (lt_min (mul_pos pg hd) s.width) (min_le_right _ _)
      (pure_invert hx) (hb1.weaken (min_le_left _ _))
    simp only [Bool.not_not] at hb2
    by_cases h1 : b ≤ g*d
    · rw [min_eq_right h1] at hb2
      exact ⟨_,pure_invert (pure_invert hx),hb2.weaken (by nlinarith [s.width,s.gain])⟩
    rw [min_eq_left ((lt_of_not_ge h1).le)] at hb2
    apply ih (d:=g*(g*d)) (by positivity) (pure_invert (pure_invert hx)) hb2
    rw [pow_succ] at hn
    linarith
lemma shift_band (hr : Usable (2*m) r) {x : Tree (2*m) ι} (hx : Pure r x)
    {f : Asn ι → Bool} (hd : 0 < d) (hf : Band s d f x)
    (h : |t-1/2-atten r*(s-1/2)| ≤ room r*(r/4)) :
    ∃ u : Tree (2*m) ι, Pure r u ∧ Band t (atten r*d/2) f u := by
  have hpos := hr.att
  obtain ⟨y,hy,l⟩ := hr.translate hx (show 0 < atten r*d/2 by positivity) h
  refine ⟨y,hy,fun a => ?_⟩
  have e := hf a
  obtain ⟨hl,hu⟩ := abs_lt.mp (l a)
  cases ha : f a <;> simp only [ha,if_true,Bool.false_eq_true,if_false] at e ⊢
  · linarith only [hu,mul_le_mul_of_nonneg_left e hpos.le]
  · linarith only [hl,mul_le_mul_of_nonneg_left e hpos.le]

end Noisy.All
end
end Part48

/-! ## 49. Conclusion -/
section Part49
noncomputable section
namespace Noisy.All
open Set

variable {m : ℕ} {h B u b C a R r e : ℝ}
theorem Cert.lower (c : Cert m h B u b C a R) (pe : 0 ≤ e) (le : e < (1-R)/2) :
    uniform (2*m) e := by
  have en : 3 ≤ 2*m := by have := c.k.m2;omega
  rcases pe.eq_or_lt with k|k
  · rw [← k];exact noiseless en
  let r := 1-2*e
  have l : R < r := by unfold r;linarith
  have q : r < 1 := by unfold r;linarith
  have hr := c.usable l q
  obtain ⟨z,d,w⟩ := c.restore l q
  have ap := hr.att
  have dp := w.width
  have up : |z-1/2-atten r*(1/2-1/2)| ≤ room r*(r/4) := by
    rw [sub_self,mul_zero,sub_zero,abs_of_pos (sub_pos.mpr w.left)]
    exact w.shift
  have down : |1/2-1/2-atten r*(z-1/2)| ≤ room r*(r/4) := by
    rw [sub_self,zero_sub,abs_neg,abs_of_pos (mul_pos ap (sub_pos.mpr w.left))]
    exact (mul_le_of_le_one_left (sub_nonneg.mpr w.left.le) hr.band.2).trans w.shift
  refine ⟨atten r*d/4,by positivity,?_⟩
  intro I _ f
  obtain ⟨x,hx,v,p,e0⟩ := tiny en r hr.pos f
  have sx : Band (1/2) v f x := by
    intro a
    rw [e0]
    cases f a <;> simp
  obtain ⟨y,hy,sy⟩ := shift_band hr hx p sx up
  obtain ⟨t,ht,st⟩ := restored hr w (by positivity) hy sy
  obtain ⟨v,hv,sv⟩ := shift_band hr ht dp st down
  refine ⟨v,hv,fun a => ?_⟩
  have j := sv a
  cases z0 : f a <;> simp [z0] at j ⊢ <;> linarith [mul_pos ap dp]

/-- The isolating interval is specified for the input probability, not
for its rescaled displacement. -/
def Root (m : ℕ) (p : ℝ) :=
  1/2 < p ∧ p < 1/2+1/(4*(2*(m:ℝ))) ∧ K m p = 0

lemma Kind.endpoints (k : Kind m h B) : 1/2+1/(4*(2*(m:ℝ))) = unitP h (1/4) := by
  have v : 0 < (m:ℝ) := by linarith [k.mp]
  unfold unitP
  congr 1
  rw [div_eq_iff (by positivity)]
  linarith only [k.scale]

lemma Cert.is_root (c : Cert m h B u b C a R) : Root m (unitP h u) := by
  unfold Root
  rw [c.k.endpoints,c.k.K_eq,c.s.root,mul_zero]
  unfold unitP
  exact ⟨by linarith [mul_pos c.k.hp c.s.ul],
    by linarith [mul_lt_mul_of_pos_left c.s.ur c.k.hp],rfl⟩
lemma Cert.unique_root (c : Cert m h B u b C a R) {p : ℝ} (w : Root m p) :
    p = unitP h u := by
  obtain ⟨l,r,eq⟩ := w
  rw [c.k.endpoints] at r
  unfold unitP at r
  let x := (p-1/2)/h
  have hx : x ∈ Icc (0:ℝ) (1/4) :=
    ⟨div_nonneg (sub_nonneg.mpr l.le) c.k.hp.le,by
      unfold x;rw [div_le_iff₀ c.k.hp];linarith only [r]⟩
  have g : unitP h x = p := c.k.from_coord p
  rw [← g,c.k.K_eq] at eq
  have e := (mul_eq_zero.mp eq).resolve_left c.k.bp.ne'
  have d := c.s.unique.injOn hx ⟨c.s.ul.le,c.s.ur.le⟩ (e.trans c.s.root.symm)
  rw [← d,g]
lemma Cert.invD (c : Cert m h B u b C a R) : 1/D m (unitP h u) = R := by
  have e : D m (unitP h u) ≠ 0 := by
    intro f;have v := c.der_inv;rw [f,mul_zero] at v;norm_num at v
  exact (div_eq_iff e).mpr c.der_inv.symm

/-- Exact threshold for every even arity 2m at least four. Gate tables
are unrestricted. Noise is homogeneous for the equivalence. The bounded
support statement also allows different errors in [beta,1/2] at each gate. -/
theorem all_even_threshold (m : ℕ) (hm : 2 ≤ m) :
    ∃ p : ℝ, Root m p ∧ (∀ q, Root m q → q = p) ∧
      0 < beta m p ∧ beta m p < 1/2 ∧ bounded (2*m) (beta m p) ∧
      ∀ e : ℝ, 0 ≤ e → e ≤ 1/2 → (uniform (2*m) e ↔ e < beta m p) := by
  have mp : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  let h := 1/(2*(m:ℝ))
  have k : Kind m h (central m) := ⟨hm,mul_div_cancel₀ _ (by positivity),rfl⟩
  obtain ⟨u,b,C,a,R,c⟩ := k.make
  refine ⟨unitP h u,c.is_root,fun _ => c.unique_root,?_⟩
  unfold beta
  rw [c.invD]
  refine ⟨by linarith [c.rh],by linarith [c.rp],c.upper,?_⟩
  exact fun _ pe qe => ⟨fun w => lt_of_not_ge fun l => upper_excludes c.upper qe l w,
    c.lower pe⟩
end Noisy.All
end
end Part49

#print axioms Noisy.All.all_even_threshold
#print axioms Noisy.All.Cert.is_root
#print axioms Noisy.All.Cert.unique_root
#print axioms Noisy.All.derM
#print axioms Noisy.All.Kind.K_eq
#print axioms Noisy.All.Kind.make
#print axioms Noisy.All.Cert.der_inv
#print axioms Noisy.All.Cert.upper
#print axioms Noisy.All.Cert.lower
#print axioms Noisy.All.Cert.at_depth
#print axioms Noisy.All.Cert.uniform_step
#print axioms Noisy.All.Cert.strict_step
#print axioms Noisy.All.Cert.all_gates
#print axioms Noisy.All.Cert.contact
#print axioms Noisy.All.Kind.support
#print axioms Noisy.All.Kind.at_vote
#print axioms Noisy.All.Kind.relax_cut
#print axioms Noisy.All.strict_rank
#print axioms Noisy.All.rank_compare
#print axioms Noisy.All.clamp_all
#print axioms Noisy.All.relax_all
#print axioms Noisy.All.equalize
#print axioms Noisy.All.part_le
#print axioms Noisy.All.both_gain
#print axioms Noisy.All.Kind.force
#print axioms Noisy.All.Kind.far
#print axioms Noisy.All.Kind.form
#print axioms Noisy.All.central_bounds
#print axioms Noisy.All.Shape.tuned
#print axioms Noisy.All.Tune.touch_only
#print axioms Noisy.All.Tune.maximum
#print axioms Noisy.All.Tune.window
#print axioms Noisy.All.Tune.outer
#print axioms Noisy.All.Bern.side00
#print axioms Noisy.All.Bern.side01
#print axioms Noisy.All.Bern.side10
#print axioms Noisy.All.Bern.side11
#print axioms Noisy.All.Bern.endcap
#print axioms Noisy.All.Bern.exterior
#print axioms Noisy.All.Bern.ratioCap
#print axioms Noisy.All.decision
#print axioms Noisy.All.tiny
#print axioms Noisy.All.dyadic
#print axioms Noisy.All.bank_closed
#print axioms Noisy.All.Usable.coin
#print axioms Noisy.All.Usable.translate
#print axioms Noisy.All.Cert.fixed
#print axioms Noisy.All.Cert.displacement
#print axioms Noisy.All.Cert.restore
#print axioms Noisy.All.restored
#print axioms Noisy.fault_law
#print axioms Noisy.normalized
#print axioms Noisy.weights_nonneg
#print axioms Noisy.upper_excludes
