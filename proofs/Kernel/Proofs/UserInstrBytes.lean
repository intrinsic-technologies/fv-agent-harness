import Kernel.Proofs.UserInstrScan
import Kernel.Proofs.Translate

namespace Kernel.Proofs.Direct.UserInstr.Prefix
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open scoped X86.Machine.Hardware X86.Runtime.Syntax
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 850000

abbrev SM := Runtime.SpecM X86.Exception BusCpu

variable {i : Fin 16} {s : BusCpu} {n : Nat} {α β : Type}

def Reads (i : Fin 16) (s : BusCpu) (n : Nat) (a : SM α) : Prop :=
  ∃ r j, (∀ err, r = .error err → Fault err) ∧ ∀ z, Variant i s z →
    a.run (afterFetches z n) = (r,afterFetches z j)

theorem Reads.done (a : SM α) (x : α)
    (run : ∀ z : BusCpu, a.run z = (.ok x,z)) : Reads i s n a :=
  ⟨.ok x,n,fun _ e => by contradiction,fun _ _ => run _⟩

theorem Reads.bind (a : SM α) (k : α → SM β)
    (h : Reads i s n a) (rest : ∀ x j, Reads i s j (k x)) : Reads i s n (a >>= k) := by
  obtain ⟨r,j,f,run⟩ := h
  cases r with
  | error e =>
    refine ⟨.error e,j,?_, fun z v => specM_bind_run_error _ _ (run z v)⟩
    intro err eq
    cases eq
    exact f e rfl
  | ok x =>
    obtain ⟨out,l,g,later⟩ := rest x j
    exact ⟨out,l,g, fun z v => (specM_bind_run _ _ (run z v)).trans (later z v)⟩

theorem Reads.add (ip : Addr) (k : Nat) (next : Addr → SM α)
    (rest : Reads i s n (next (BitVec.add ip (BitVec.ofNat 64 k)))) :
    Reads i s n (liftM (Std.Bits.Add_int (n := 64) ip k) >>= next) := by
  obtain ⟨r,j,f,run⟩ := rest
  exact ⟨r,j,f,fun z v => (specM_bind_run (liftM (Std.Bits.Add_int (n := 64) ip k)) _
    (value := BitVec.add ip (BitVec.ofNat 64 k)) rfl).trans (run z v)⟩

variable [Bindings]

theorem lengthError (s : BusCpu) (ip : Addr)
    (long : 15 < (BitVec.add (BitVec.sub ip s.RIP) 1#64).toNat) :
    (Mem_Fetch ip 8).run s = (.error (.raised (.Exception_Info ⟨GP_Exception,0,0⟩)),s) := by
  unfold Mem_Fetch
  rw [accelerated_eq_self]
  unfold Mem_Fetch.source
  simp only [assert_of_true, Int.reduceLE, decide_true, pure_bind, Int.reduceBEq, Bool.true_or]
  refine (specM_bind_run _ _ (show (get : SM BusCpu).run s = (.ok s,s) from rfl)).trans ?_
  refine (specM_bind_run _ _ (value := 1) rfl).trans ?_
  refine (specM_bind_run _ _
    (value := BitVec.add (BitVec.sub ip s.RIP) 1#64) rfl).trans ?_
  have check : Runtime.Unsigned (BitVec.add (BitVec.sub ip s.RIP) 1#64) > 15 :=
    Int.ofNat_lt.mpr long
  simp only [check,decide_true,↓reduceIte]
  rfl

theorem Bytes.fetch (mem : Bytes i s) (ip : Addr) : Reads i s n (Mem_Fetch ip 8) := by
  by_cases small : (BitVec.add (BitVec.sub ip s.RIP) 1#64).toNat ≤ 15
  · obtain ⟨r,f,run⟩ := mem n ip small
    exact ⟨r,n+1,f,run⟩
  · have long : 15 < (BitVec.add (BitVec.sub ip s.RIP) 1#64).toNat := by omega
    refine ⟨.error (.raised (.Exception_Info ⟨GP_Exception,0,0⟩)),n,?_,?_⟩
    · intro err eq
      cases eq
      exact ⟨_,rfl,.inl rfl⟩
    · intro z v
      rw [← v.rip] at long
      exact lengthError (afterFetches z n) ip long

theorem Bytes.legacyMap (mem : Bytes i s) (ip : Addr) (x : Byte) :
    Reads i s n (Decode_Legacy_Map ip x) := by
  cases hx : (x == 15) with
  | false => exact .done _ (.Map_Legacy_0,ip) (decodeLegacyMap_run_legacy0 _ _ hx)
  | true =>
    unfold Decode_Legacy_Map
    simp only [hx,↓reduceIte]
    refine Reads.add ip 1 _ ?_
    refine Reads.bind _ _ (mem.fetch _) ?_
    intro b j
    split
    · exact .done _ (.Map_Legacy_2, BitVec.add ip 2#64) (fun _ => rfl)
    · split
      · exact .done _ (.Map_Legacy_3, BitVec.add ip 2#64) (fun _ => rfl)
      · exact .done _ (.Map_Legacy_1, BitVec.add ip 1#64) (fun _ => rfl)

def ReadsUd (i : Fin 16) (s : BusCpu) (n : Nat) (a : SM α) : Prop :=
  ∃ r j, (∀ err, r = .error err →
      Fault err ∨ err = .raised (.Exception_Info ⟨UD_Exception,0,0⟩)) ∧
    ∀ z, Variant i s z → a.run (afterFetches z n) = (r,afterFetches z j)

omit [Bindings] in
theorem Reads.orUd {a : SM α} (h : Reads i s n a) : ReadsUd i s n a := by
  obtain ⟨r,j,f,run⟩ := h
  exact ⟨r,j,fun e he => .inl (f e he),run⟩

omit [Bindings] in
theorem ReadsUd.bind (a : SM α) (k : α → SM β)
    (h : ReadsUd i s n a) (rest : ∀ x j, ReadsUd i s j (k x)) : ReadsUd i s n (a >>= k) := by
  obtain ⟨r,j,f,run⟩ := h
  cases r with
  | error e =>
    refine ⟨.error e,j,?_, fun z v => specM_bind_run_error _ _ (run z v)⟩
    intro err eq
    cases eq
    exact f e rfl
  | ok x =>
    obtain ⟨out,l,g,later⟩ := rest x j
    exact ⟨out,l,g, fun z v => (specM_bind_run _ _ (run z v)).trans (later z v)⟩

omit [Bindings] in
theorem ReadsUd.add (ip : Addr) (k : Nat) (next : Addr → SM α)
    (rest : ReadsUd i s n (next (BitVec.add ip (BitVec.ofNat 64 k)))) :
    ReadsUd i s n (liftM (Std.Bits.Add_int (n := 64) ip k) >>= next) := by
  obtain ⟨r,j,f,run⟩ := rest
  exact ⟨r,j,f,fun z v => (specM_bind_run (liftM (Std.Bits.Add_int (n := 64) ip k)) _
    (value := BitVec.add ip (BitVec.ofNat 64 k)) rfl).trans (run z v)⟩

omit [Bindings] in
theorem ReadsUd.ud (k : Unit → SM α) :
    ReadsUd i s n (liftM (Report_Invalid_Opcode) >>= k) :=
  ⟨.error (.raised (.Exception_Info ⟨UD_Exception,0,0⟩)),n,
    fun _ eq => .inr (Except.error.inj eq).symm,fun _ _ => rfl⟩

theorem ReadsUd.apx (env : Walk.PlatformControls ‹Bindings›) (k : Bool → SM α)
    (rest : ∀ b, ReadsUd i s n (k b)) : ReadsUd i s n (CPUID_APX_F >>= k) := by
  obtain ⟨b,feat⟩ := env.features s CPUID_APX_F_Encoding
  obtain ⟨r,j,f,run⟩ := rest b
  refine ⟨r,j,f,fun z v => (specM_bind_run _ _ ?_).trans (run z v)⟩
  have same : SameControls s (afterFetches z n) := by
    obtain ⟨_,_,_,_,rfl⟩ := v
    exact SameControls.of_fixedPart rfl
  unfold CPUID_APX_F
  exact readCPUIDFeature_run (reportsCPUFeature_of_sameControls same feat)

omit [Bindings] in
theorem ReadsUd.branch (p : Prop) [Decidable p] (a b : SM α)
    (yes : ReadsUd i s n a) (no : ReadsUd i s n b) : ReadsUd i s n (if p then a else b) := by
  split <;> assumption

theorem Bytes.extended (env : Walk.PlatformControls ‹Bindings›) (mem : Bytes i s)
    (ip : Addr) (x : Byte) :
    ReadsUd i s n (Fetch_Extended_Prefix_Bytes x ip true) := by
  unfold Fetch_Extended_Prefix_Bytes
  simp only [HOr.hOr,OrOp.or,strictOr,Bool.true_or,HAnd.hAnd,AndOp.and,strictAnd,
    Bool.and_true,↓reduceIte]
  split
  · refine ReadsUd.add ip 1 _ ?_
    refine ReadsUd.bind _ _ (mem.fetch _).orUd ?_
    intro b j
    refine ReadsUd.branch _ _ _
      (ReadsUd.apx env _ fun apx => ReadsUd.branch _ _ _ (ReadsUd.ud _) ?_) ?_
    all_goals
      refine ReadsUd.add ip 2 _ ?_
      refine ReadsUd.bind _ _ (mem.fetch _).orUd ?_
      intro c l
      refine ReadsUd.add ip 3 _ ?_
      refine ReadsUd.bind _ _ (mem.fetch _).orUd ?_
      intro d u
      exact (Reads.done _ (true,b,c,d) (fun _ => rfl)).orUd
  split
  · refine ReadsUd.add ip 1 _ ?_
    refine ReadsUd.bind _ _ (mem.fetch _).orUd ?_
    intro b j
    refine ReadsUd.branch _ _ _ (ReadsUd.ud _) ?_
    refine ReadsUd.add ip 2 _ ?_
    refine ReadsUd.bind _ _ (mem.fetch _).orUd ?_
    intro c l
    exact (Reads.done _ (true,b,c,0) (fun _ => rfl)).orUd
  split
  · refine ReadsUd.add ip 1 _ ?_
    refine ReadsUd.bind _ _ (mem.fetch _).orUd ?_
    intro b j
    exact (Reads.done _ (true,b,0,0) (fun _ => rfl)).orUd
  split
  · refine ReadsUd.add ip 1 _ ?_
    refine ReadsUd.bind _ _ (mem.fetch _).orUd ?_
    intro b j
    exact (Reads.done _ (true,b,0,0) (fun _ => rfl)).orUd
  exact (Reads.done _ (false,0,0,0) (fun _ => rfl)).orUd

end Kernel.Proofs.Direct.UserInstr.Prefix
