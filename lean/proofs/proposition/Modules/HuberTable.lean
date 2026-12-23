import Target
import Mathlib

-- Build finite arithmetic progressions of bits by repeated doubling.
namespace HB

def stripe (s : ℕ) : ℕ → ℕ
  | 0 => 1
  | m+1 => let b := stripe s m; b ||| (b <<< (s * 2^m))

theorem stripe_bit (s m i : ℕ) (hs : 0 < s) :
    (stripe s m).testBit i = true ↔ s ∣ i ∧ i < s * 2^m := by
  induction m generalizing i with
  | zero =>
    have hone : (1 : ℕ) = 2^0 := by simp
    rw [stripe,hone,Nat.testBit_two_pow,pow_zero,mul_one,decide_eq_true_eq]
    constructor
    · rintro rfl; exact ⟨dvd_zero _,hs⟩
    · rintro ⟨d,h⟩
      by_contra e
      exact (not_le_of_gt h) (Nat.le_of_dvd (by omega) d)
  | succ m ih =>
    rw [stripe,Nat.testBit_or,Nat.testBit_shiftLeft]
    simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,ih,pow_succ,← mul_assoc]
    by_cases e : s * 2^m ≤ i
    · have d : s ∣ (i - s * 2^m) ↔ s ∣ i := by
        constructor
        · intro a
          simpa [Nat.sub_add_cancel e] using dvd_add a (dvd_mul_right s (2^m))
        · exact fun a => Nat.dvd_sub a (dvd_mul_right _ _)
      rw [d]
      omega
    · omega

def depth (d : ℕ) := if d < 4 then 13 else if d < 8 then 12 else if d < 16 then 11 else
  if d < 32 then 10 else if d < 64 then 9 else 8

theorem depth_bound (d : ℕ) (hd : 2 ≤ d) : 9000 ≤ d * 2^depth d := by
  unfold depth
  split_ifs <;> norm_num <;> omega

def mults (s : ℕ) : ℕ → ℕ
  | 0 => 0
  | m+1 => mults s m ||| (stripe (s * (m+2)) (depth (m+2)) <<< (s * (m+2) * 2))

theorem mult_bit (s m q : ℕ) (hs : 0 < s) (hq : q < 9000) :
    (mults s m).testBit (s*q) = true ↔ ∃ d, 2 ≤ d ∧ d ≤ m+1 ∧ d*2 ≤ q ∧ d ∣ q := by
  induction m with
  | zero => simp [mults]; omega
  | succ m ih =>
    rw [mults,Nat.testBit_or,Nat.testBit_shiftLeft]
    simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,ih,
      stripe_bit _ _ _ (by positivity : 0 < s * (m+2)),mul_assoc s,
      ← Nat.mul_sub, Nat.mul_le_mul_left_iff hs,Nat.mul_dvd_mul_iff_left hs]
    constructor
    · rintro (⟨d,a,b,c,e⟩|⟨a,b,_⟩)
      · exact ⟨d,a,by omega,c,e⟩
      · refine ⟨m+2,by omega,le_rfl,a,?_⟩
        simpa [Nat.sub_add_cancel a] using dvd_add b (dvd_mul_right (m+2) 2)
    · rintro ⟨d,a,b,c,e⟩
      by_cases l : d ≤ m+1
      · exact Or.inl ⟨d,a,l,c,e⟩
      have hd : d = m+2 := by omega
      subst d
      exact Or.inr ⟨c,Nat.dvd_sub e (dvd_mul_right _ _),by apply Nat.mul_lt_mul_of_pos_left _ hs; have := depth_bound (m+2) (by omega); omega⟩
end HB

-- Remove proper multiples of divisors 2 through 95. All inputs are below 9000.
namespace HB

def sieve (s : ℕ) : ℕ :=
  let a := stripe s 14 <<< (2*s)
  a ^^^ (a &&& mults s 94)

theorem prime_bit (s q : ℕ) (hs : 0 < s) (hq : q < 9000) :
    (sieve s).testBit (s*q) = true ↔ q.Prime := by
  have eq : (stripe s 14 <<< (2*s)).testBit (s*q) = true ↔ 2 ≤ q := by
    rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,stripe_bit _ _ _ hs,
      mul_comm 2 s, ge_iff_le, Nat.mul_le_mul_left_iff hs, ← Nat.mul_sub]
    exact ⟨fun h => h.1,fun h => ⟨h,dvd_mul_right _ _,
      Nat.mul_lt_mul_of_pos_left (by norm_num; omega) hs⟩⟩
  have aux (a b : Bool) : (a ^^ (a && b)) = true ↔ a = true ∧ ¬ b = true := by
    cases a <;> cases b <;> decide
  rw [sieve,Nat.testBit_xor,Nat.testBit_and,aux,eq,mult_bit s _ _ hs hq]
  constructor
  · rintro ⟨a,b⟩
    by_contra e
    have hq' : q.minFac ≤ 95 := by
      have h := Nat.minFac_sq_le_self (by omega : 0 < q) e
      nlinarith
    have p := Nat.minFac_prime (by omega : q ≠ 1)
    exact b ⟨_,p.two_le,hq',by
      have h := Nat.minFac_sq_le_self (by omega : 0 < q) e
      nlinarith [p.two_le],Nat.minFac_dvd q⟩
  · intro p
    refine ⟨p.two_le,?_⟩
    rintro ⟨d,a,_,b,e⟩
    have := (Nat.prime_def_lt.mp p).2 d (by omega) e
    omega

theorem sieve_support (s i : ℕ) (hs : 0 < s) (h : (sieve s).testBit i = true) : s ∣ i := by
  have a : (stripe s 14 <<< (2*s)).testBit i = true := by
    rw [sieve,Nat.testBit_xor,Nat.testBit_and] at h
    cases e : (stripe s 14 <<< (2*s)).testBit i <;> simp [e] at h ⊢
  rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,stripe_bit _ _ _ hs] at a
  simpa [Nat.sub_add_cancel a.1] using dvd_add a.2.1 (dvd_mul_left s 2)
end HB

-- A base-16384 digit sum is exact modulo 16383 for these short binary sequences.
namespace HB
def digits (v i : ℕ) := v / 2^(14*i) % 16384
def total (v n : ℕ) := v % 2^(14*n) % 16383

theorem total_succ (v n : ℕ) :
    total v (n+1) = (total v n + digits v n) % 16383 := by
  have e : 2^(14*n) % 16383 = 1 := by
    rw [pow_mul,Nat.pow_mod]
    norm_num
  unfold total digits
  rw [Nat.mul_add,mul_one,pow_add,Nat.mod_mul,Nat.add_mod,
    Nat.mul_mod,e,one_mul,Nat.mod_mod]
  rw [Nat.add_mod_mod]
  rfl
theorem total_count (v n : ℕ) (P : ℕ → Prop) [DecidablePred P]
    (hn : n < 16383) (h : ∀ i < n, digits v i = if P i then 1 else 0) :
    total v n = Nat.count P n := by
  induction n with
  | zero => simp [total,Nat.mod_one]
  | succ n ih =>
    rw [total_succ,ih (by omega) (fun i hi => h i (by omega)),h _ (by omega),
      ← Nat.count_succ, Nat.mod_eq_of_lt]
    exact lt_of_le_of_lt (Nat.count_le _) hn
theorem count_list (P : ℕ → Prop) [DecidablePred P] (n : ℕ) :
    Nat.count P n = ((List.range n).filter fun i => decide (P i)).length := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.count_succ,ih,List.range_succ]
    by_cases e : P n <;> simp [e]
end HB

-- Align the bit for the prime q with the bit for a prime at (p+q)/4.
namespace HB
theorem digit_iff (v i j : ℕ) :
    (digits v i).testBit j = true ↔ j < 14 ∧ v.testBit (14*i+j) = true := by
  change (v / 2^(14*i) % 2^14).testBit j = true ↔ _
  rw [← Nat.shiftRight_eq_div_pow, Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,
    Bool.and_eq_true,decide_eq_true_eq]

theorem digit_value (v i : ℕ) (P : Prop) [Decidable P]
    (h : v.testBit (14*i) = true ↔ P)
    (hs : ∀ j, v.testBit j = true → 14 ∣ j) :
    digits v i = if P then 1 else 0 := by
  apply Nat.eq_of_testBit_eq
  intro j
  apply Bool.eq_iff_iff.mpr
  rw [digit_iff]
  have only : j < 14 → v.testBit (14*i+j) = true → j = 0 := by
    intro l b
    have dj := hs _ b
    omega
  by_cases e : j = 0
  · subst j
    split <;> simp_all
  · have zero : (1 : ℕ).testBit j = false :=
      Nat.testBit_eq_false_of_lt (by exact one_lt_pow₀ (by decide) e)
    split <;> simp [zero] <;> grind

def inter (p : ℕ) := sieve 14 &&& (sieve 56 >>> (14*p))
theorem inter_bit (p q : ℕ) (hp : p < 9000) (hq : q < p) :
    (inter p).testBit (14*q) = true ↔ q.Prime ∧ 4 ∣ p+q ∧ ((p+q)/4).Prime := by
  rw [inter,Nat.testBit_and,Nat.testBit_shiftRight,Bool.and_eq_true,prime_bit _ _ (by decide) (by omega)]
  by_cases h : 4 ∣ p+q
  · rw [show 14*p + 14*q = 56*((p+q)/4) by omega,prime_bit _ _ (by decide) (by omega)]
    simp [h]
  have no : ¬ (sieve 56).testBit (14*p+14*q) = true := by
    intro e
    have := sieve_support _ _ (by decide) e
    omega
  simp [no,h]
end HB

-- Untrusted packed witnesses in little-endian fields of 14, 7 and 11 bits.
namespace HB
def primes : ℕ := 0x220f882620387ee1f587c61e987961dd875e1c787061b586ce1af8686197865618585f6173857e15b856614f852614184d611384360ff83ee0ef83b60e7838e0c5830e0b982c60ab828608981f607781a6065818e05f814604d811e03380b6029809e01d806e0117ffdff37fadfe77f85fd37eedfb57ebdfa57e75f997e5df917e15f7b7dd5f677d45f4b7d25f397c6df0f7c35f017bf5ef77bbdee37b75ecb7b1dec57b05ebb7ab5ea17a55e8f7a25e7179b5e4f7935e4978f5e2f78ade25785de13782de077805df977d5de1776ddd77715db776cdda77695d9f7665d957625d8775f5d7b75d5d7175a5d637575d53752dd4174fdd3974d5d237485d1b7425cf973cdce17325cb772d5ca5728dc997235c8b7205c737155c4f712dc4570f5c3370b5c2b709dc19704dc096fddbef6f65bd76f45bc56efdba76e75b916e0db7f6dcdb6b6d95b596d55b4f6d1db416cedb376cc5b2f6c95b236c15aff6bedaf36b8dad76b55acf6b25ab96ac5aad6aadaa76a4da896a1da7d69eda6b69a5a516935a3f68d5a2f68b5a236885a176845a05680d9fd67b59db673d9c766d59b166ad9a9668d999665d9936605979656d951652594564cd931646d91563f58f563ad8e5637d8d9635d8d1631d8c162e58b362b58a7627589b623d88561fd87d61dd871619d8556135849610d83b60dd8356075813601d7ff5fd57f35fa57e15f557cb5f257bf5ee57b35e9579f5e6d7955e3577b5ddd7635d757415ccd7275c8d70f5c256f95bdd6ed5bad6e55b856db5b656d35b3d6c35af56b55abd6a95a7d6975a4d67559bd66d59a5655593d64558f563958cd625586d6195855613583d609581d5f7575d5cd57155c156ed5b5566d597564558f560d57f55f556b559d565557d549550d54154f553754ad529549551f545d511542d505539d4e353554cb52f54b752c54a1527d499523547551c546f51ad459513544550ed43350bd421506d3ff4fe53f34fb53eb4f7d3d94f553c34eed3af4e7d39d4e4d3914e2d3874e0537b4db53694d9d35d4d5d34f4d253454d0d3374cb53274c6530d4c1d2fd4b7d2d14b352c14afd2b94ad52b34abd2974a3d27d49e527349c525f494d247490523748c522b48a5223487d21d48351fb47d51ef479d1d747451c5470d1ab469d1a5468519b4635183460516f45a5163457d159451d14544e512d449d115442d10543f50f343c50e743250c142ed0b142bd0a5428d09d424d091421d08541ed07941cd069414503f40f503940ad025408501f403d0033ff4ffb3fbcfe93f64fd33f44fbb3ed4fb33eb4fa73e8cfa13e54f7f3dacf673d6cf593d4cf4f3d34f473d0cf313ca4f253c5cf0d3c2cf073be4eef3bb4edb3b54ed13b0ceb93adceb13a6ce953a3ce8739f4e7539c4e6b3974e59395ce4b38ece3538bce273884e1d385ce0937fcdfd37ccde73794ddb3754dd33734dc9371cdbd36dcdab368cd8d362cd873614d8135e4d693554d4f34fcd3d34b4d2b3484d1f344cd0f340cd0133eccf733c4ceb3394ce3331ccbb32e4cb532ccc9d3254c913224c8331dcc7331b4c61317cc5b3104c3130bcc253044c0b301cbfb2fd4be92f84bdd2f3cbcb2f0cbb92edcb9b2e64b932e34b892decb6f2d94b5d2d5cb512d1cb3f2cb4b292c8cb1b2c54b112c0caf32bc4aed2b9cae52b64acf2b04abd2ad4aab2aa4a9f2a64a972a4ca8b2a14a8129fca7b29d4a6f299ca632984a572924a3d28e4a312884a1f284c9fd27dc9f527bc9eb278c9d9271c9ad26a49a3266c98f262498525dc97125ac95f2564955253c94d252494324d492f24ac925248c91d241c90523e48f523bc8e923848dd236c8cb230c8bf22f48ad229489f226c88321c4869217c85d2164853214484120fc83320a4827208c821205480f20147f71fb47eb1f847db1f4c7cf1f347c91f0c7bb1ed479f1e7478d1e2c7791dcc76d1d847571d547511d3c74b1d147371c9c71f1c4c7091bf46fb1bdc6f11b7c6d91b4c6cd1b146bb1ae46ad1a8c6a11a746851a0c67f19e4665196c655194c64d1924647190463d18bc62b188c61f185c611183460717ec5f3179c5db17545d1173c5cb17245bf16cc5ad16ac5a7167c5991654593163c58115dc5651574557154452f14a4527146c5171454511142c509140c4ff13f44eb13844d5133c4cd131c4c112f44b112a44a31274493122c48111fc469118c45d115444f1124445110c43f10b4427109441b106440f10244070ff43fb0fd43f10f943df0f5c3d10f2c3c70ee43b30eb43a90e843970e3c38b0ddc3730dc436d0d7c35b0d643550d1c33d0cec3370cd432b0ca431d0c4c3050c042f90bd42ef0b9c2e30b742d70b3c2c50af42b30aac2a50a842950a4c28d0a1c2830a0427709ac269099425f0964257094424b090423b08e423308b4223087420b08241fd07dc1f307ac1e7077c1d3073c1cd07241c106ec1b706c41af06941a30664191063418505fc17b05d416f059c161057415b054414b04f413904dc133049411b0464115043c10d041c10103ec0f103bc0e903940e3037c0d3031c0c503040bf02d40b302b40a7028c09d025c095022c089020c07f01c406d01ac06701940610164053013c049011c04300f403b00d402f00ac029009401f0074017004c011003400b001c005000c002
def values : ℕ := 0xcd6264ead52f5aa56ad68bd6b050a56a85cad8b05ac94ae60a553048a13ad56a96a954a14306aa97ac60c56a752a54ac56b572c509d42950a13a350b952d50ad62956a552a4cb93a95cb94aa529d4a65a9951d5e954aa46b97294ca4fa644a932c429d3aa50a13af4a9922748994a5548d7a752a56a3568922f42a952252a93ac4ea9725549d4ab4a88fa442b12ab4aa122548952265ac12a444991a1509d0a03e9562350894a74ca1225549122c488501e4a991a74aad1a34e994254a811a74e8531b468d1254a912a24c854a3488cfa24a891a24e8d02246a10a438994254688e2246890244474fa84a7d227528519d3c911a04480fa34c7d0a3429129e487909f4878e9c3a8911e4c891214680f9e3c990a8467d3a13c8511e48852254485027367d09f4e891a63a990a13e74fa93a7d4213a7902140791a43c70e22388cf22367cfa0387501c4270f1d3a6d11d3464f9e3880c9c346cda03e6909d3a94e9e446521d3a74f1e3878c1a3480e213a58d9d3680d9d3a94e1a466ce1e3874e99387cf213e6cc9d4868e1a446ce1b4260d9c3c64e993c58f1f4264d9e3a78c13365cc972e74d953460e9d3858c1b2854e9f3868f9b3874d1a3464b1c326cc9b366ce1a266cb9d3268e993660d1a3a4cd162e70d992a64c14285ce9f3664b9b2050a992e58d99345cc1938589992c50a183060d19344cb982e5899a2e60d9b3264b973050a1028649972a54c942c5cb122c58a9a2660a192c54c162460c172a58c922e68b95305891126609962c44b17264c818264ca972c3ca912654a91285c9912e408982a5cb962e60a9526509912a4898d245499328509912048a122444612244c90e22549102a5478e2248a922448a122430994284490e2450a1522548932040a942238713124ca0f284c80f1e3ca14263c8111c509911e348101e4c711223870d24403931c3c88e1c4490c1a487101838790183478d1e30710183458a203470f264088c183c8940e48709224068c183878f203058e163058a203c78c1a3848b1e3c48c183c60f1c2c70b1a2c58b162c68e1a3870c183458c162c60b1a3038d142860a163460a182c48b102c4860e3048c0a2c58712285091234485162c68b122450a1430388142838a122c409120c384101c487102050816203880e182881224408101428a0e1838712143880e2030510243870a1c3880e143850a1c2830e1430310143870a141070a182060a103050e143860a0c2060c10204080c20608081020a142040a141840c1428308081830808203020c0840604103060c1830408182060410304001010208002040408100080800204000
def starts : ℕ := 0x20a43487f09e07b9376aea9ca3796dedf172ae25e0bad49a805209f13629744299d112103f273ce91a3348694b111123043c860fc1da378570a71202043986009c0d01902502a01c01801
def pAt (k : ℕ) := digits primes (k-1)
def valAt (k : ℕ) := (values >>> (7*(k-1))) % 128
def start (n : ℕ) := (starts >>> (11*n)) % 2048
def valid (k : ℕ) : Bool :=
  let p := pAt k
  let v := valAt k
  decide (p < 9000) && (sieve 14).testBit (14*p) &&
    total (sieve 14) p == k-1 &&
    total (sieve 14 &&& (sieve 56 >>> (14*p))) p == v &&
    decide (start v ≤ k)
def batch (f : ℕ → Bool) (a : ℕ) : ℕ → Bool
  | 0 => f a
  | m+1 => batch f a m && batch f (a + 2^m) m
def listed (n : ℕ) : Bool :=
  let k := start n
  decide (0 < k) && decide (k ≤ 1087) && valAt k == n &&
    huberFirstTable[n]? == some (k : ℤ)
end HB

-- Convert successful bit tests to prime indices, exact counts and lower bounds.
namespace HB

theorem batch_ok (f : ℕ → Bool) (a m : ℕ) (h : batch f a m = true)
    (k : ℕ) (lo : a ≤ k) (hi : k < a + 2^m) : f k = true := by
  induction m generalizing a with
  | zero =>
    rw [pow_zero] at hi
    rwa [show k = a by omega]
  | succ m ih =>
    rw [batch,Bool.and_eq_true] at h
    rw [pow_succ] at hi
    by_cases e : k < a + 2^m
    · exact ih a h.1 lo e
    · exact ih _ h.2 (by omega) (by omega)

theorem countP (p : ℕ) (hp : p < 9000) : total (sieve 14) p = Nat.count Nat.Prime p := by
  apply total_count _ _ _ (by omega)
  intro q hq
  exact digit_value _ _ _ (prime_bit _ _ (by decide) (by omega)) (fun j => sieve_support _ j (by decide))

theorem countQ (p : ℕ) (hp : p < 9000) : total (inter p) p =
    ((List.range p).filter (fun q =>
      decide (q.Prime ∧ 4 ∣ p+q ∧ ((p+q)/4).Prime))).length := by
  let P := fun q : ℕ => q.Prime ∧ 4 ∣ p+q ∧ ((p+q)/4).Prime
  rw [← count_list P]
  apply total_count _ _ _ (by omega)
  intro q hq
  apply digit_value _ _ _ (inter_bit p q hp hq)
  intro j hj
  rw [inter,Nat.testBit_and,Bool.and_eq_true] at hj
  exact sieve_support _ _ (by decide) hj.1

theorem valid_spec {k : ℕ} (h : valid k = true) :
    huberCount k = valAt k ∧ start (valAt k) ≤ k := by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  obtain ⟨⟨⟨⟨hp,b⟩,c⟩,v⟩,l⟩ := h
  have pr := (prime_bit 14 _ (by decide) hp).mp b
  have eq : huberPrime k = pAt k := by
    rw [huberPrime,← c,countP _ hp,Nat.nth_count pr]
  refine ⟨?_,l⟩
  unfold huberCount
  rw [eq]
  exact (countQ _ hp).symm.trans v

end HB

-- Kernel evaluation covers all indices 1 through 1087 and all 54 table cells.
namespace HB
theorem valid_all (k : ℕ) (lo : 1 ≤ k) (hi : k ≤ 1087) : valid k = true := by
  by_cases e : k ≤ 512
  · exact batch_ok valid 1 9 (by decide +kernel) k lo (by norm_num;omega)
  by_cases g : k ≤ 1024
  · exact batch_ok valid 513 9 (by decide +kernel) k (by omega) (by norm_num;omega)
  exact batch_ok valid 1024 6 (by decide +kernel) k (by omega) (by norm_num;omega)
theorem listed_all (n : ℕ) (h : n < 54) : listed n = true := by
  by_cases b : n < 32
  · exact batch_ok listed 0 5 (by decide +kernel) n (Nat.zero_le _) (by norm_num;omega)
  by_cases c : n < 48
  · exact batch_ok listed 32 4 (by decide +kernel) n (by omega) (by norm_num;omega)
  exact batch_ok listed 46 3 (by decide +kernel) n (by omega) (by norm_num;omega)
end HB
