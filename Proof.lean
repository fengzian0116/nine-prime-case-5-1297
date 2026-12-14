import Mathlib

namespace PM51
open Finset

def invGuess : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | k+1, a, b => if b ≤ 1 then a-1 else (a*(b-invGuess k b (a % b))-1)/b

def scan (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | k + 1 => f k && scan f k

def fullScan (f : ℕ → Bool) (n : ℕ) :=
  scan (fun i => scan (fun j => f (512*i+j)) (min 512 (n-512*i))) (n/512+1)

def nonres (p m x : ℕ) := (m >>> (x % p)) % 2 == 0

def fastSquare (s P : ℕ) :=
  let D := s*s-4*P
  nonres 105 0x1808328041100a409042218213 D ||
  nonres 143 0x24420611901906682501a304500ec1521b D ||
  nonres 323 0x20853400e2003c1816880a4221020401898041b02232116400bc8857020aa301500828c58460b0213 D ||
  nonres 667 0x5000b0a6224144150209298011590a448a0448240812d002319080038044408081a205231d0226380081780900884230200663c100d38289078430480866a204c53c000a384011708640814c52001823812253 D ||
  (Nat.sqrt D)^2 + 4*P != s*s

def pair (a b l : ℕ) :=
  let d := a-b
  let v := a/d+1
  let L := max (l+1) v
  let X := max L (v + Nat.sqrt (v*v/d))
  let z := invGuess 96 (4*a) b
  let P := X*(a*(X-1)+1)/(d*X-a)
  decide (0 < z) && decide (z ≤ 4*a) && (b*z+1) % (4*a)==0 &&
    fullScan (fun j =>
      let x := L+j
      (a*(x-1)+1) % (a*(x-1)-b*x) != 0) (X-L) &&
    fullScan (fun j =>
      let M := z+4*a*j
      fastSquare ((d*M+a-1)/a) M) ((P+4*a-z)/(4*a))


def sieve (p : ℕ) : Bool :=
  if 423 < p then 1 < p.gcd (Nat.factorial 423)
  else if 19 < p then 1 < p.gcd (Nat.factorial 19)
  else p != 11 && p != 13 && p != 17 && p != 19

def wheel (f : ℕ → Bool) (t H : ℕ) :=
  if H < t then true else
    fullScan (fun j =>
      let v := 6*(t/6+j)
      (v+1 < t || H < v+1 || f (v+1)) &&
      (v+5 < t || H < v+5 || f (v+5))) (H/6-t/6+1)

def step (g : ℕ → ℕ → ℕ → Bool) (a b p : ℕ) : Bool :=
  let A := a*(p-1)
  let B := b*p
  1 < A.gcd B || p == 37 || p == 1297 || sieve p || g A B p

def search : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, a, b, l => pair a b l
  | k+1, a, b, l =>
    let t := max l (a/(a-b)) + 1
    let H := (a*(k+3)+1)/(a-b)
    wheel (step (search k) a b) t H

theorem scan_false {f : ℕ → Bool} {k j : ℕ} (hj : j < k) (hf : f j = false) :
    scan f k = false := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [scan]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with h | h
    · rw [ih h, Bool.and_false]
    · rw [← h, hf, Bool.false_and]


theorem scan_get {f : ℕ → Bool} {n j : ℕ} (hj : j < n) (h : scan f n = true) :
    f j = true := by
  cases hfj : f j
  · rw [scan_false hj hfj] at h
    contradiction
  · rfl

theorem full_get {f : ℕ → Bool} {n j : ℕ} (hj : j < n) (h : fullScan f n = true) :
    f j = true := by
  unfold fullScan at h
  have hh := scan_get (show j/512 < n/512+1 by omega) h
  have h' := scan_get (show j % 512 < min 512 (n-512*(j/512)) by omega) hh
  rwa [show 512*(j/512)+j % 512=j by omega] at h'

theorem nonres_sq (x p m : ℕ) (hp : 0 < p)
    (h : scan (fun i => !(nonres p m (i*i))) p = true) : nonres p m (x*x) = false := by
  have h' := scan_get (Nat.mod_lt x hp) h
  simp only [Bool.not_eq_true', nonres] at h'
  unfold nonres
  rw [Nat.mul_mod x x p]
  exact h'

theorem square_105 (x : ℕ) : nonres 105 0x1808328041100a409042218213 (x*x) = false :=
  nonres_sq x _ _ (by decide) (by decide +kernel)

theorem square_143 (x : ℕ) : nonres 143 0x24420611901906682501a304500ec1521b (x*x) = false :=
  nonres_sq x _ _ (by decide) (by decide +kernel)

theorem square_323 (x : ℕ) : nonres 323 0x20853400e2003c1816880a4221020401898041b02232116400bc8857020aa301500828c58460b0213 (x*x) = false :=
  nonres_sq x _ _ (by decide) (by decide +kernel)

theorem square_667 (x : ℕ) : nonres 667 0x5000b0a6224144150209298011590a448a0448240812d002319080038044408081a205231d0226380081780900884230200663c100d38289078430480866a204c53c000a384011708640814c52001823812253 (x*x) = false :=
  nonres_sq x _ _ (by decide) (by decide +kernel)

theorem sum_identity {a b x y : ℕ} (hgt : b < a) (hx : 0 < x) (hy : 0 < y)
    (he : a*(x-1)*(y-1) = b*x*y+1) :
    (a-b)*(x*y)+a = a*(x+y)+1 := by
  obtain ⟨x,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hx.ne'
  obtain ⟨y,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hy.ne'
  simp only [Nat.succ_sub_one] at he
  linarith only [he, congrArg (fun v => v * ((x+1)*(y+1))) (Nat.sub_add_cancel hgt.le)]

theorem square_false {a b x y : ℕ} (hgt : b < a) (hx : 0 < x) (hy : 0 < y)
    (he : a*(x-1)*(y-1) = b*x*y+1) :
    fastSquare (((a-b)*(x*y)+a-1)/a) (x*y) = false := by
  obtain ⟨d,hd⟩ : ∃ d, (x+y)*(x+y) = d*d + 4*(x*y) := by
    rcases le_total x y with h | h
    · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
      exact ⟨d, by ring⟩
    · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
      exact ⟨d, by ring⟩
  rw [sum_identity hgt hx hy he, Nat.add_sub_cancel, Nat.mul_div_cancel_left _ (by omega : 0 < a)]
  simp only [fastSquare, hd, Nat.add_sub_cancel, square_105, square_143, square_323,
    square_667, Nat.sqrt_eq, pow_two, bne_self_eq_false, Bool.or_false]

theorem split_bound {a b x y X : ℕ} (hgt : b < a) (hp : 0 < X)
    (hpos : a < (a-b)*X) (hx : X ≤ x) (hy : X ≤ y)
    (he : a*(x-1)*(y-1) = b*x*y+1) :
    x*y ≤ X*(a*(X-1)+1)/((a-b)*X-a) := by
  apply (Nat.le_div_iff_mul_le (Nat.sub_pos_of_lt hpos)).mpr
  have hxy : X*(x+y) ≤ x*y + X*X := by
    obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le hx
    obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le hy
    nlinarith
  have hs := sum_identity hgt (hp.trans_le hx) (hp.trans_le hy) he
  linarith only [Nat.mul_le_mul_left a hxy, congrArg (fun t => X*t) hs,
    congrArg (fun t => x*y*t) (Nat.sub_add_cancel hpos.le),
    congrArg (fun t => a*X*t) (Nat.sub_add_cancel hp)]

theorem inverse_lower {a b P z : ℕ} (hP : 0 < P) (hz : z ≤ a)
    (hd : a ∣ b*z+1) (hv : a ∣ b*P+1) : z ≤ P := by
  by_contra! h
  have hm : a ∣ z - P := by
    have hdiff := Nat.dvd_sub (dvd_mul_of_dvd_right hv z) (dvd_mul_of_dvd_right hd P)
    rwa [show z*(b*P+1) = b*z*P+z by ring,
         show P*(b*z+1) = b*z*P+P by ring, Nat.add_sub_add_left] at hdiff
  have := Nat.le_of_dvd (by omega : 0 < z - P) hm
  omega


theorem inverse_index {a b P z : ℕ} (hP : 0 < P) (hz : z ≤ a)
    (hd : a ∣ b*z+1) (hv : a ∣ b*P+1) : ∃ i, P = z+a*i := by
  have hle := inverse_lower hP hz hd hv
  have hm : a ∣ P-z := by
    have hdiff := Nat.dvd_sub (dvd_mul_of_dvd_right hd P) (dvd_mul_of_dvd_right hv z)
    rwa [show P*(b*z+1) = b*z*P+P by ring,
         show z*(b*P+1) = b*z*P+z by ring, Nat.add_sub_add_left] at hdiff
  obtain ⟨i,hi⟩ := hm
  exact ⟨i, by omega⟩

theorem pair_false {a b x y l : ℕ} (hgt : b < a) (hxl : l < x)
    (hxy : x ≤ y) (hoddx : 2 ∣ x-1) (hoddy : 2 ∣ y-1)
    (hxlo : a/(a-b) < x)
    (he : a*(x-1)*(y-1) = b*x*y+1) :
    pair a b l = false := by
  let d := a-b
  let v := a/d+1
  let L := max (l+1) v
  let X := max L (v + Nat.sqrt (v*v/d))
  let z := invGuess 96 (4*a) b
  let P := X*(a*(X-1)+1)/(d*X-a)
  have ha : 0 < a := by omega
  have hx : 0 < x := by omega
  have hy : 0 < y := by omega
  have hd := Nat.sub_pos_of_lt hgt
  have hXL : L ≤ X := le_max_left _ _
  have hv : v ≤ L := le_max_right _ _
  have hp : 0 < X := by unfold v at hv; omega
  have hl : L ≤ x := max_le hxl hxlo
  apply Bool.eq_false_iff.mpr
  intro heval
  simp only [pair, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at heval
  obtain ⟨⟨⟨⟨_, hz⟩, hm⟩, hleft⟩, hright⟩ := heval
  by_cases hxx : x < X
  · have bad := full_get (show x-L < X-L by omega) hleft
    change ((a*(L+(x-L)-1)+1) % (a*(L+(x-L)-1)-b*(L+(x-L))) != 0) = true at bad
    have ht : a*(x-1)*y = b*x*y+1 + a*(x-1) := by
      rw [← he, ← mul_add_one, show y-1+1=y by omega]
    have hdiv : a*(x-1)-b*x ∣ a*(x-1)+1 := by
      refine ⟨y, ?_⟩
      rw [Nat.sub_mul, ht]
      omega
    rw [Nat.add_sub_of_le hl, Nat.mod_eq_zero_of_dvd hdiv] at bad
    contradiction
  have hh : 4*a ∣ b*(x*y)+1 := by
    rw [← mul_assoc, ← he, mul_assoc, mul_comm 4]
    exact Nat.mul_dvd_mul (dvd_refl a) (Nat.mul_dvd_mul hoddx hoddy)
  obtain ⟨i, hi⟩ := inverse_index (Nat.mul_pos hx hy) hz (Nat.dvd_of_mod_eq_zero hm) hh
  have hdx : a < d*X := by
    rw [mul_comm]
    exact (Nat.div_lt_iff_lt_mul hd).mp (hv.trans hXL)
  have hpx : x*y ≤ P :=
    split_bound hgt hp hdx (le_of_not_gt hxx) ((le_of_not_gt hxx).trans hxy) he
  have hidx : i < (P+4*a-z)/(4*a) := by
    apply (Nat.le_div_iff_mul_le (by omega : 0 < 4*a)).mpr
    rw [Nat.succ_mul, mul_comm i]
    change x*y = z + 4*a*i at hi
    omega
  have bad := full_get hidx hright
  change fastSquare ((d*(z+4*a*i)+a-1)/a) (z+4*a*i) = true at bad
  change x*y = z+4*a*i at hi
  rw [← hi, square_false hgt hx hy he] at bad
  contradiction

theorem sieve_gcd {p m : ℕ} (hp : p.Prime) (hmp : m < p) : p.gcd m.factorial ≤ 1 := by
  rcases hp.eq_one_or_self_of_dvd _ (Nat.gcd_dvd_left p m.factorial) with h | h
  · exact h.le
  · have hd := Nat.gcd_dvd_right p m.factorial
    rw [h] at hd
    exact (hmp.not_ge (hp.dvd_factorial.mp hd)).elim

theorem sieve_false {p : ℕ} (hp : p.Prime) (h7 : 7 < p) : sieve p = false := by
  unfold sieve
  split
  next h => simpa only [decide_eq_false_iff_not] using not_lt.mpr (sieve_gcd hp h)
  split
  next h => simpa only [decide_eq_false_iff_not] using not_lt.mpr (sieve_gcd hp h)
  next h => interval_cases p <;> norm_num at *

theorem wheel_get {f : ℕ → Bool} {t H p : ℕ} (ht : t ≤ p) (hh : p ≤ H)
    (hp : p.Prime) (h7 : 7 < p) (hw : wheel f t H = true) : f p = true := by
  have h3 : ¬ 3 ∣ p := by
    intro hd
    have := hp.eq_one_or_self_of_dvd 3 hd
    omega
  have h2 := hp.eq_two_or_odd
  unfold wheel at hw
  rw [ite_eq_right (by omega : ¬ H < t)] at hw
  have hw' := full_get (show p/6-t/6 < H/6-t/6+1 by omega) hw
  have hp' : p % 6=1 ∨ p % 6=5 := by omega
  rw [Nat.add_sub_of_le (by omega : t/6 ≤ p/6)] at hw'
  rcases hp' with h | h
  · have hv := (Bool.and_eq_true _ _).mp hw' |>.1
    rw [show 6*(p/6)+1=p by omega] at hv
    simpa only [show ¬ p < t by omega, show ¬ H < p by omega, decide_false, Bool.false_or] using hv
  · have hv := (Bool.and_eq_true _ _).mp hw' |>.2
    rw [show 6*(p/6)+5=p by omega] at hv
    simpa only [show ¬ p < t by omega, show ¬ H < p by omega, decide_false, Bool.false_or] using hv

theorem prod_pred_le (S : Finset ℕ) : ∏ x ∈ S, (x-1) ≤ ∏ x ∈ S, x :=
  Finset.prod_le_prod fun _ _ => Nat.sub_le _ _

/-- Bound the loss from replacing all factors by their predecessors. -/
theorem prod_loss (S : Finset ℕ) (t : ℕ) (ht : ∀ x ∈ S, t ≤ x) :
    t * (∏ x ∈ S, x) ≤ t * (∏ x ∈ S, (x-1)) + S.card * (∏ x ∈ S, x) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert q S hq ih =>
    have htq := ht q (Finset.mem_insert_self q S)
    have h := ih fun x hx => ht x (Finset.mem_insert_of_mem hx)
    rw [Finset.prod_insert hq, Finset.prod_insert hq, Finset.card_insert_of_notMem hq]
    have hb := Nat.mul_le_mul htq (prod_pred_le S)
    have hc := Nat.mul_le_mul_right (t * ∏ x ∈ S, (x-1)) (show q ≤ q - 1 + 1 by omega)
    linarith only [Nat.mul_le_mul_left q h, hb, hc]

theorem greater {S : Finset ℕ} {A B : ℕ}
    (he : A * (∏ x ∈ S, (x-1)) = B * (∏ x ∈ S, x) + 1) : B < A := by
  by_contra! h
  have hle := Nat.mul_le_mul h (prod_pred_le S)
  omega

theorem gcd_le {S : Finset ℕ} {A B : ℕ}
    (he : A * (∏ x ∈ S, (x-1)) = B * (∏ x ∈ S, x) + 1) :
    Nat.gcd A B ≤ 1 := by
  apply Nat.le_of_dvd Nat.one_pos
  apply (Nat.dvd_add_right (dvd_mul_of_dvd_left (Nat.gcd_dvd_right A B) (∏ x ∈ S, x))).mp
  rw [← he]
  exact dvd_mul_of_dvd_left (Nat.gcd_dvd_left A B) _

theorem smaller {S : Finset ℕ} {A B t : ℕ}
    (ht : t ∈ S) (hp : 0 < t) (hm : ∀ x ∈ S, t ≤ x)
    (he : A * (∏ x ∈ S, (x-1)) = B * (∏ x ∈ S, x) + 1) :
    t ≤ (A * S.card + 1) / (A - B) := by
  have hgt := greater he
  have htle : t ≤ ∏ x ∈ S, x :=
    Finset.single_le_prod (f := fun x : ℕ => x) (fun x hx => hp.trans_le (hm x hx)) ht
  apply (Nat.le_div_iff_mul_le (Nat.sub_pos_of_lt hgt)).mpr
  apply Nat.le_of_mul_le_mul_right _ (hp.trans_le htle)
  have hAB := Nat.sub_add_cancel hgt.le
  linarith only [htle, Nat.mul_le_mul_left A (prod_loss S t hm),
    congrArg (fun v => t * v) he,
    congrArg (fun v => t * v * (∏ x ∈ S, x)) hAB]

theorem erase_eq {S : Finset ℕ} {A B t : ℕ} (ht : t ∈ S)
    (he : A * (∏ x ∈ S, (x-1)) = B * (∏ x ∈ S, x) + 1) :
    A * (t - 1) * (∏ x ∈ S.erase t, (x-1)) = B * t * (∏ x ∈ S.erase t, x) + 1 := by
  rw [mul_assoc, mul_assoc, S.mul_prod_erase (fun x => x-1) ht,
    S.mul_prod_erase (fun x => x) ht]
  exact he

theorem lower {A B t : ℕ} (hgt : B < A) (h : B * t < A * (t - 1)) (ht : 0 < t) :
    A / (A - B) < t := by
  apply (Nat.div_lt_iff_lt_mul (Nat.sub_pos_of_lt hgt)).mpr
  linarith only [h, congrArg (fun v => t * v) (Nat.sub_add_cancel hgt.le),
    congrArg (fun v => A * v) (Nat.sub_add_cancel ht)]


def Valid (p : ℕ) := p.Prime ∧ 7 < p ∧ p ≠ 37 ∧ p ≠ 1297

def Blocked (k a b l : ℕ) : Prop :=
  ∀ S : Finset ℕ, S.card = k+2 → (∀ p ∈ S, Valid p) → (∀ p ∈ S, l < p) →
    a*(∏ p ∈ S, (p-1)) = b*(∏ p ∈ S, p) + 1 → False

theorem valid_two {p : ℕ} (hp : Valid p) : 2 ∣ p - 1 := by
  obtain ⟨hp,hp7,_⟩ := hp
  have := hp.eq_two_or_odd
  omega

theorem blocked_pair {a b l : ℕ} (hy : pair a b l = true) : Blocked 0 a b l := by
  intro S hc hv hs he
  have hS : S.Nonempty := card_pos.mp (by omega)
  let x := S.min' hS
  have hx : x ∈ S := S.min'_mem hS
  have hxl := hs x hx
  have hup := lower (greater he) (greater (erase_eq hx he)) (by omega)
  obtain ⟨y, hyS⟩ := card_eq_one.mp (show (S.erase x).card = 1 by
    rw [card_erase_of_mem hx, hc])
  have hym : y ∈ S := mem_of_mem_erase (a := x) (by rw [hyS]; exact mem_singleton_self _)
  have he' := erase_eq hx he
  rw [hyS, prod_singleton, prod_singleton] at he'
  have hbad := pair_false (greater he) hxl (show x ≤ y from S.min'_le y hym)
    (valid_two (hv x hx)) (valid_two (hv y hym)) hup he'
  rw [hbad] at hy
  contradiction

theorem blocked_step {k a b l : ℕ} {g : ℕ → ℕ → ℕ → Bool}
    (sound : ∀ p, Valid p → g (a*(p-1)) (b*p) p = true → Blocked k (a*(p-1)) (b*p) p)
    (hw : wheel (step g a b) (max l (a/(a-b))+1) ((a*(k+3)+1)/(a-b)) = true) :
    Blocked (k+1) a b l := by
  intro S hc hv hs he
  have hS : S.Nonempty := card_pos.mp (by omega)
  let p := S.min' hS
  have hp : p ∈ S := S.min'_mem hS
  have hpm : ∀ x ∈ S, p ≤ x := fun x hx => S.min'_le x hx
  have hpl := hs p hp
  have hpp : 0 < p := by omega
  have he' := erase_eq hp he
  have hg := gcd_le he'
  have hlo := lower (greater he) (greater he') hpp
  have hhi := smaller hp hpp hpm he
  rw [hc] at hhi
  obtain ⟨hpr,hp7,h37,h1297⟩ := hv p hp
  have hj := wheel_get (show max l (a/(a-b))+1 ≤ p by omega) hhi hpr hp7 hw
  simp [step, not_lt.mpr hg, h37, h1297, sieve_false hpr hp7] at hj
  exact sound p (hv p hp) hj (S.erase p) (by rw [card_erase_of_mem hp,hc]; omega)
    (fun x hx => hv x (mem_of_mem_erase hx))
    (fun x hx => lt_of_le_of_ne (hpm x (mem_of_mem_erase hx)) (mem_erase.mp hx).1.symm)
    he'

theorem blocked_search {k a b l : ℕ} (hs : search k a b l = true) : Blocked k a b l := by
  induction k generalizing a b l with
  | zero => exact blocked_pair hs
  | succ k ih => exact blocked_step (g := search k) (fun _ _ h => ih h) hs

def Slice (k a b t H : ℕ) : Prop :=
  ∀ p, Valid p → t ≤ p → p ≤ H → (a*(p-1)).gcd (b*p) ≤ 1 → Blocked k (a*(p-1)) (b*p) p

theorem slice_check {k a b t H : ℕ}
    (hw : wheel (step (search k) a b) t H = true) : Slice k a b t H := by
  intro p hv ht hh hg
  obtain ⟨hp,hp7,h37,h1297⟩ := hv
  have h := wheel_get ht hh hp hp7 hw
  simp [step, not_lt.mpr hg, h37, h1297, sieve_false hp hp7] at h
  exact blocked_search h

theorem slice_one {k a b p : ℕ} (h : Blocked k (a*(p-1)) (b*p) p) : Slice k a b p p := by
  intro q _ hpq hqp _
  exact (le_antisymm hpq hqp) ▸ h

theorem slice_join {k a b t H c : ℕ} (h : Slice k a b t c) (h' : Slice k a b (c+1) H) :
    Slice k a b t H := by
  intro p hv hlo hhi hg
  rcases le_or_gt p c with hp | hp
  · exact h p hv hlo hp hg
  · exact h' p hv hp hhi hg

theorem blocked_slice {k a b l : ℕ}
    (hw : Slice k a b (max l (a/(a-b))+1) ((a*(k+3)+1)/(a-b))) :
    Blocked (k+1) a b l := by
  intro S hc hv hs he
  have hS : S.Nonempty := card_pos.mp (by omega)
  let p := S.min' hS
  have hp : p ∈ S := S.min'_mem hS
  have hpm : ∀ x ∈ S, p ≤ x := fun x hx => S.min'_le x hx
  have hpl := hs p hp
  have hpp : 0 < p := by omega
  have he' := erase_eq hp he
  have hg := gcd_le he'
  have hlo := lower (greater he) (greater he') hpp
  have hhi := smaller hp hpp hpm he
  rw [hc] at hhi
  exact hw p (hv p hp) (by omega) hhi hg (S.erase p)
    (by rw [card_erase_of_mem hp,hc]; omega)
    (fun x hx => hv x (mem_of_mem_erase hx))
    (fun x hx => lt_of_le_of_ne (hpm x (mem_of_mem_erase hx)) (mem_erase.mp hx).1.symm)
    he'

theorem fixed_no37 {S : Finset ℕ} (hs : S.card = 9)
    (hp : ∀ q ∈ S, q.Prime ∧ 5 ≤ q)
    (heq : 3*(∏ q ∈ S, (q-1)) = 2*((∏ q ∈ S, q)+1))
    (hcase : 5 ∈ S ∧ ¬(7 ∈ S) ∧ ¬(37 ∈ S) ∧ 1297 ∈ S)
    (proof : Blocked 5 7776 6485 7) : False := by
  let P : Finset ℕ := {5,1297}
  have hP : P ⊆ S := by
    intro p h
    simp only [P, mem_insert, mem_singleton] at h
    rcases h with rfl | rfl
    · exact hcase.1
    · exact hcase.2.2.2
  have hc : (S \ P).card = 5+2 := by
    rw [card_sdiff_of_subset hP, hs, show P.card = 2 by unfold P; decide +kernel]
  have hv (p : ℕ) (hm : p ∈ S \ P) : Valid p := by
    obtain ⟨h₁, h₂⟩ := mem_sdiff.mp hm
    obtain ⟨hprime, hsmall⟩ := hp p h₁
    have h₅ : p ≠ 5 := by rintro rfl; exact h₂ (by simp [P])
    have h₆ : p ≠ 6 := by rintro rfl; norm_num at hprime
    have h₇ : p ≠ 7 := fun h => hcase.2.1 (h ▸ h₁)
    exact ⟨hprime, by omega, fun h => hcase.2.2.1 (h ▸ h₁),
      fun h => h₂ (by simp [P,h])⟩
  have he : 7776 * (∏ x ∈ S \ P, (x-1)) = 6485 * (∏ x ∈ S \ P, x) + 1 := by
    rw [← prod_sdiff (f := fun x => x-1) hP, ← prod_sdiff (f := fun x => x) hP,
        show (∏ x ∈ P, (x-1)) = 5184 by unfold P; decide +kernel,
        show (∏ x ∈ P, x) = 6485 by unfold P; decide +kernel] at heq
    omega
  exact proof _ hc hv (fun t ht => (hv t ht).2.1) he

theorem seg0 : Slice 4 7776 6485 8 12 := slice_check (by decide +kernel)
theorem seg1 : Slice 3 93312 84305 14 16 := slice_check (by decide +kernel)
theorem seg2 : Slice 2 1492992 1433185 25 28 := slice_check (by decide +kernel)
theorem seg3 : Slice 1 41803776 41562365 174 178 := slice_check (by decide +kernel)
theorem seg4 : Blocked 1 7441072128 7439663335 179 := blocked_search (by decide +kernel)
theorem seg5 : Slice 1 41803776 41562365 180 226 := slice_check (by decide +kernel)
theorem seg6 : Blocked 0 6858996350976 6858995533585 727 := blocked_search (by decide +kernel)
theorem seg7 : Slice 0 9447653376 9434656855 728 2180 := slice_check (by decide +kernel)
theorem seg8 : Slice 1 41803776 41562365 228 372 := slice_check (by decide +kernel)
theorem seg9 : Slice 1 41803776 41562365 373 692 := slice_check (by decide +kernel)
theorem seg10 : Slice 2 1492992 1433185 30 42 := slice_check (by decide +kernel)
theorem seg11 : Blocked 1 3636928512 3635990345 59 := blocked_search (by decide +kernel)
theorem seg12 : Slice 1 62705664 61626955 60 232 := slice_check (by decide +kernel)
theorem seg13 : Slice 2 1492992 1433185 44 124 := slice_check (by decide +kernel)
theorem seg14 : Slice 3 93312 84305 18 18 := slice_check (by decide +kernel)
theorem seg15 : Slice 2 1679616 1601795 22 22 := slice_check (by decide +kernel)
theorem seg16 : Slice 1 36951552 36841285 336 336 := slice_check (by decide +kernel)
theorem seg17 : Slice 0 12415721472 12415513045 59569 59626 := slice_check (by decide +kernel)
theorem seg18 : Blocked 0 740299808489472 740299796334215 59627 := blocked_search (by decide +kernel)
theorem seg19 : Slice 0 12415721472 12415513045 59628 59628 := slice_check (by decide +kernel)
theorem seg20 : Blocked 0 740324639932416 740324627360305 59629 := blocked_search (by decide +kernel)
theorem seg21 : Slice 0 12415721472 12415513045 59630 59658 := slice_check (by decide +kernel)
theorem seg22 : Blocked 0 740697111576576 740697092751655 59659 := blocked_search (by decide +kernel)
theorem seg23 : Slice 0 12415721472 12415513045 59660 59668 := slice_check (by decide +kernel)
theorem seg24 : Blocked 0 740821268791296 740821247882105 59669 := blocked_search (by decide +kernel)
theorem seg25 : Slice 0 12415721472 12415513045 59670 59706 := slice_check (by decide +kernel)
theorem seg26 : Slice 0 12415721472 12415513045 59707 59742 := slice_check (by decide +kernel)
theorem seg27 : Slice 0 12415721472 12415513045 59743 59778 := slice_check (by decide +kernel)
theorem seg28 : Slice 0 12415721472 12415513045 59779 59862 := slice_check (by decide +kernel)
theorem seg29 : Slice 0 12415721472 12415513045 59863 60102 := slice_check (by decide +kernel)
theorem seg30 : Slice 0 12415721472 12415513045 60103 60526 := slice_check (by decide +kernel)
theorem seg31 : Slice 0 12415721472 12415513045 60527 61842 := slice_check (by decide +kernel)
theorem seg32 : Slice 0 12415721472 12415513045 61843 66028 := slice_check (by decide +kernel)
theorem seg33 : Slice 0 12415721472 12415513045 66029 75678 := slice_check (by decide +kernel)
theorem seg34 : Slice 0 12415721472 12415513045 75679 89386 := slice_check (by decide +kernel)
theorem seg35 : Slice 0 12415721472 12415513045 89387 104578 := slice_check (by decide +kernel)
theorem seg36 : Slice 0 12415721472 12415513045 104579 121228 := slice_check (by decide +kernel)
theorem seg37 : Slice 0 12415721472 12415513045 121229 139366 := slice_check (by decide +kernel)
theorem seg38 : Slice 0 12415721472 12415513045 139367 157258 := slice_check (by decide +kernel)
theorem seg39 : Slice 0 12415721472 12415513045 157259 175948 := slice_check (by decide +kernel)
theorem seg40 : Slice 0 12415721472 12415513045 175949 178706 := slice_check (by decide +kernel)
theorem seg41 : Slice 1 36951552 36841285 338 346 := slice_check (by decide +kernel)
theorem seg42 : Slice 0 12785236992 12783925895 9752 20296 := slice_check (by decide +kernel)
theorem seg43 : Slice 0 12785236992 12783925895 20297 29254 := slice_check (by decide +kernel)
theorem seg44 : Slice 1 36951552 36841285 348 348 := slice_check (by decide +kernel)
theorem seg45 : Slice 0 12859140096 12857608465 8396 20326 := slice_check (by decide +kernel)
theorem seg46 : Slice 0 12859140096 12857608465 20327 25187 := slice_check (by decide +kernel)
theorem seg47 : Slice 1 36951552 36841285 350 352 := slice_check (by decide +kernel)
theorem seg48 : Slice 0 13006946304 13004973605 6594 15558 := slice_check (by decide +kernel)
theorem seg49 : Slice 0 13006946304 13004973605 15559 19780 := slice_check (by decide +kernel)
theorem seg50 : Slice 1 36951552 36841285 354 358 := slice_check (by decide +kernel)
theorem seg51 : Slice 0 13228655616 13226021315 5022 5022 := slice_check (by decide +kernel)
theorem seg52 : Blocked 0 66434308503552 66434305065245 5023 := blocked_search (by decide +kernel)
theorem seg53 : Slice 0 13228655616 13226021315 5024 15065 := slice_check (by decide +kernel)
theorem seg54 : Slice 1 36951552 36841285 360 366 := slice_check (by decide +kernel)
theorem seg55 : Blocked 0 52014334851072 52014331385965 3847 := blocked_search (by decide +kernel)
theorem seg56 : Slice 0 13524268032 13520751595 3848 11538 := slice_check (by decide +kernel)
theorem seg57 : Slice 1 36951552 36841285 368 382 := slice_check (by decide +kernel)
theorem seg58 : Slice 1 36951552 36841285 383 396 := slice_check (by decide +kernel)
theorem seg59 : Slice 1 36951552 36841285 397 438 := slice_check (by decide +kernel)
theorem seg60 : Slice 1 36951552 36841285 439 478 := slice_check (by decide +kernel)
theorem seg61 : Slice 1 36951552 36841285 479 522 := slice_check (by decide +kernel)
theorem seg62 : Slice 1 36951552 36841285 523 606 := slice_check (by decide +kernel)
theorem seg63 : Slice 1 36951552 36841285 607 682 := slice_check (by decide +kernel)
theorem seg64 : Slice 1 36951552 36841285 683 796 := slice_check (by decide +kernel)
theorem seg65 : Slice 1 36951552 36841285 797 976 := slice_check (by decide +kernel)
theorem seg66 : Slice 1 36951552 36841285 977 1340 := slice_check (by decide +kernel)
theorem seg67 : Slice 2 1679616 1601795 24 28 := slice_check (by decide +kernel)
theorem seg68 : Slice 1 47029248 46452055 82 82 := slice_check (by decide +kernel)
theorem seg69 : Blocked 1 3856398336 3855520565 83 := blocked_search (by decide +kernel)
theorem seg70 : Slice 1 47029248 46452055 84 325 := slice_check (by decide +kernel)
theorem seg71 : Slice 2 1679616 1601795 30 107 := slice_check (by decide +kernel)
theorem seg72 : Slice 3 93312 84305 20 62 := slice_check (by decide +kernel)
theorem seg73 : Slice 4 7776 6485 14 42 := slice_check (by decide +kernel)

theorem single_seg4 : Slice 1 41803776 41562365 179 179 := slice_one seg4
theorem single_seg6 : Slice 0 9447653376 9434656855 727 727 := slice_one seg6
theorem sub_13_17_29_227 : Blocked 1 9447653376 9434656855 227 := blocked_slice (slice_join single_seg6 seg7)
theorem single_sub_13_17_29_227 : Slice 1 41803776 41562365 227 227 := slice_one sub_13_17_29_227
theorem sub_13_17_29 : Blocked 2 41803776 41562365 29 := blocked_slice (slice_join (slice_join seg3 (slice_join single_seg4 seg5)) (slice_join single_sub_13_17_29_227 (slice_join seg8 seg9)))
theorem single_sub_13_17_29 : Slice 2 1492992 1433185 29 29 := slice_one sub_13_17_29
theorem single_seg11 : Slice 1 62705664 61626955 59 59 := slice_one seg11
theorem sub_13_17_43 : Blocked 2 62705664 61626955 43 := blocked_slice (slice_join single_seg11 seg12)
theorem single_sub_13_17_43 : Slice 2 1492992 1433185 43 43 := slice_one sub_13_17_43
theorem sub_13_17 : Blocked 3 1492992 1433185 17 := blocked_slice (slice_join (slice_join seg2 single_sub_13_17_29) (slice_join seg10 (slice_join single_sub_13_17_43 seg13)))
theorem single_sub_13_17 : Slice 3 93312 84305 17 17 := slice_one sub_13_17
theorem single_seg18 : Slice 0 12415721472 12415513045 59627 59627 := slice_one seg18
theorem single_seg20 : Slice 0 12415721472 12415513045 59629 59629 := slice_one seg20
theorem single_seg22 : Slice 0 12415721472 12415513045 59659 59659 := slice_one seg22
theorem single_seg24 : Slice 0 12415721472 12415513045 59669 59669 := slice_one seg24
theorem sub_13_19_23_337 : Blocked 1 12415721472 12415513045 337 := blocked_slice (slice_join (slice_join (slice_join (slice_join seg17 (slice_join single_seg18 seg19)) (slice_join single_seg20 (slice_join seg21 single_seg22))) (slice_join (slice_join seg23 (slice_join single_seg24 seg25)) (slice_join seg26 (slice_join seg27 seg28)))) (slice_join (slice_join (slice_join seg29 (slice_join seg30 seg31)) (slice_join seg32 (slice_join seg33 seg34))) (slice_join (slice_join seg35 (slice_join seg36 seg37)) (slice_join seg38 (slice_join seg39 seg40)))))
theorem single_sub_13_19_23_337 : Slice 1 36951552 36841285 337 337 := slice_one sub_13_19_23_337
theorem sub_13_19_23_347 : Blocked 1 12785236992 12783925895 347 := blocked_slice (slice_join seg42 seg43)
theorem single_sub_13_19_23_347 : Slice 1 36951552 36841285 347 347 := slice_one sub_13_19_23_347
theorem sub_13_19_23_349 : Blocked 1 12859140096 12857608465 349 := blocked_slice (slice_join seg45 seg46)
theorem single_sub_13_19_23_349 : Slice 1 36951552 36841285 349 349 := slice_one sub_13_19_23_349
theorem sub_13_19_23_353 : Blocked 1 13006946304 13004973605 353 := blocked_slice (slice_join seg48 seg49)
theorem single_sub_13_19_23_353 : Slice 1 36951552 36841285 353 353 := slice_one sub_13_19_23_353
theorem single_seg52 : Slice 0 13228655616 13226021315 5023 5023 := slice_one seg52
theorem sub_13_19_23_359 : Blocked 1 13228655616 13226021315 359 := blocked_slice (slice_join seg51 (slice_join single_seg52 seg53))
theorem single_sub_13_19_23_359 : Slice 1 36951552 36841285 359 359 := slice_one sub_13_19_23_359
theorem single_seg55 : Slice 0 13524268032 13520751595 3847 3847 := slice_one seg55
theorem sub_13_19_23_367 : Blocked 1 13524268032 13520751595 367 := blocked_slice (slice_join single_seg55 seg56)
theorem single_sub_13_19_23_367 : Slice 1 36951552 36841285 367 367 := slice_one sub_13_19_23_367
theorem sub_13_19_23 : Blocked 2 36951552 36841285 23 := blocked_slice (slice_join (slice_join (slice_join (slice_join seg16 single_sub_13_19_23_337) (slice_join seg41 (slice_join single_sub_13_19_23_347 seg44))) (slice_join (slice_join single_sub_13_19_23_349 (slice_join seg47 single_sub_13_19_23_353)) (slice_join seg50 (slice_join single_sub_13_19_23_359 seg54)))) (slice_join (slice_join (slice_join single_sub_13_19_23_367 seg57) (slice_join seg58 (slice_join seg59 seg60))) (slice_join (slice_join seg61 (slice_join seg62 seg63)) (slice_join seg64 (slice_join seg65 seg66)))))
theorem single_sub_13_19_23 : Slice 2 1679616 1601795 23 23 := slice_one sub_13_19_23
theorem single_seg69 : Slice 1 47029248 46452055 83 83 := slice_one seg69
theorem sub_13_19_29 : Blocked 2 47029248 46452055 29 := blocked_slice (slice_join seg68 (slice_join single_seg69 seg70))
theorem single_sub_13_19_29 : Slice 2 1679616 1601795 29 29 := slice_one sub_13_19_29
theorem sub_13_19 : Blocked 3 1679616 1601795 19 := blocked_slice (slice_join (slice_join seg15 single_sub_13_19_23) (slice_join seg67 (slice_join single_sub_13_19_29 seg71)))
theorem single_sub_13_19 : Slice 3 93312 84305 19 19 := slice_one sub_13_19
theorem sub_13 : Blocked 4 93312 84305 13 := blocked_slice (slice_join (slice_join seg1 single_sub_13_17) (slice_join seg14 (slice_join single_sub_13_19 seg72)))
theorem single_sub_13 : Slice 4 7776 6485 13 13 := slice_one sub_13
theorem complete : Blocked 5 7776 6485 7 := blocked_slice (slice_join seg0 (slice_join single_sub_13 seg73))

end PM51

theorem main_result (S : Finset ℕ) (hc : S.card = 9)
    (hp : ∀ p ∈ S, p.Prime ∧ 5 ≤ p)
    (hs : 5 ∈ S ∧ ¬(7 ∈ S) ∧ ¬(37 ∈ S) ∧ 1297 ∈ S) :
    3 * (∏ p ∈ S, (p-1)) ≠ 2 * ((∏ p ∈ S, p) + 1) := by
  intro he
  exact PM51.fixed_no37 hc hp he hs PM51.complete

#print axioms main_result
