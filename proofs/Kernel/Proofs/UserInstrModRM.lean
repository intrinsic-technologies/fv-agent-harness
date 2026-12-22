import Kernel.Proofs.UserInstrImmByte
import Kernel.Proofs.UserInstrAddress

namespace Kernel.Proofs.Direct.UserInstr
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable [inst : Bindings] {i : Fin 16} {s : BusCpu} {n j : Nat}
  {ip : Addr} {c : Instruction_Context} {keep esc : Bool} {x : BitVec 8}

def Opcode.RunsForm (_op : Opcode i s esc c ip x n j keep) (k : Nat) (body : Prefix.SM Unit) : Prop :=
  ∀ z, Prefix.Variant i s z → (decoder esc ip c).run (afterFetches z n) =
    some (body.run (afterFetches z k))

theorem Opcode.modRM (op : Opcode i s esc c ip x n j keep) (d : DecoderState inst i s)
    (body : Prefix.SM Unit) (dispatch : op.RunsForm j body)
    (fail : ∀ (z t : BusCpu) (e : Prefix.Error),
      (Mem_Fetch (BitVec.add ip 1#64) 8).run z = (.error e,t) → body.run z = (.error e,t))
    (selected : BitVec 8 → Prefix.SM Unit)
    (ok : ∀ (z t : BusCpu) (b : BitVec 8),
      (Mem_Fetch (BitVec.add ip 1#64) 8).run z = (.ok b,t) → In64BitMode t →
      DecoderFeatures t → body.run z = (selected b).run t) :
    PathReplay i s ∨ ∃ b k, op.RunsForm k (selected b) := by
  obtain ⟨r,k,f,read⟩ := d.bytes.fetch (n := j) (BitVec.add ip 1#64)
  cases r with
  | error e =>
    left
    refine op.fetchError d k (f e rfl) ?_
    intro z v
    rw [dispatch z v,fail _ _ _ (read z v)]
  | ok b =>
    right
    refine ⟨b,k,?_⟩
    intro z v
    rw [dispatch z v,ok _ _ _ (read z v) (d.mode.after v k) (features d.hardware.machine.env _)]

theorem Opcode.unselected (op : Opcode i s esc c ip x n j keep) (k : Nat)
    (form : op.RunsForm k (Unimplemented_Feature "unselected instruction form" false true)) :
    PathReplay i s := by
  refine (FullReplay.gap (msg := "unimplemented feature: unselected instruction form")
    (by decide +kernel) k ?_).path
  intro z v
  exact op.error v (form z v)

omit inst in
theorem Canonical.afterModRM {next : Addr} (low : ip.toNat < 2^46)
    (adv : Prefix.Advanced (BitVec.add ip 2#64) next) : Canonical next := by
  obtain ⟨k,h,rfl⟩ := adv
  have hc := Canonical.next low (k := 2+k) (by omega)
  rw [BitVec.ofNat_add,← BitVec.add_assoc] at hc
  exact hc

theorem Opcode.nopAt (op : Opcode i s esc c ip x n j keep)
    (d : DecoderState inst i s) (k : Nat) (a : Addr) (next : Canonical a)
    (form : op.RunsForm k (Instructions.NOP_90 a c)) : PathReplay i s := by
  cases lock : c.lock_prefix_present
  · refine (op.registers d.ready d.mode.lma (Regs.linear s a s.RFLAGS) (.refl _) k
      (.straight rfl next) ?_).path
    intro z v
    rw [form z v]
    unfold Instructions.NOP_90
    rw [lock]
    obtain ⟨_,_,_,_,rfl⟩ := v
    rfl
  · refine op.locked d k ?_
    intro z v
    rw [form z v]
    unfold Instructions.NOP_90
    rw [lock]
    rfl

namespace Prefix
variable {α β : Type}

def ReadsTo (i : Fin 16) (s : BusCpu) (n : Nat) (a : SM α) (P : α → Prop) : Prop :=
  ∃ r j, (∀ err, r = .error err → Fault err ∨ err = ud) ∧ (∀ x, r = .ok x → P x) ∧
    ∀ z, Variant i s z → a.run (afterFetches z n) = (r,afterFetches z j)

omit inst in
theorem ReadsUd.to {a : SM α} (h : ReadsUd i s n a) : ReadsTo i s n a fun _ => True := by
  obtain ⟨r,j,f,run⟩ := h
  exact ⟨r,j,f,fun _ _ => trivial,run⟩

omit inst in
theorem ReadsTo.bind {P : β → Prop} {Q : α → Prop} (a : SM α) (k : α → SM β)
    (h : ReadsTo i s n a Q) (rest : ∀ x j, Q x → ReadsTo i s j (k x) P) :
    ReadsTo i s n (a >>= k) P := by
  obtain ⟨r,j,f,q,run⟩ := h
  cases r with
  | error e =>
    refine ⟨.error e,j,?_,?_,fun z v => specM_bind_run_error _ _ (run z v)⟩
    · rintro _ ⟨⟩
      exact f e rfl
    · rintro _ ⟨⟩
  | ok x =>
    obtain ⟨r,l,g,p,later⟩ := rest x j (q x rfl)
    exact ⟨r,l,g,p,fun z v => (specM_bind_run _ _ (run z v)).trans (later z v)⟩

omit inst in
theorem ReadsTo.add {P : α → Prop} (ip : Addr) (k : Nat) (next : Addr → SM α)
    (rest : ReadsTo i s n (next (BitVec.add ip (BitVec.ofNat 64 k))) P) :
    ReadsTo i s n (liftM (Std.Bits.Add_int (n := 64) ip k) >>= next) P := by
  obtain ⟨r,j,f,p,run⟩ := rest
  exact ⟨r,j,f,p,fun z v => (specM_bind_run (liftM (Std.Bits.Add_int (n := 64) ip k)) _
    (value := BitVec.add ip (BitVec.ofNat 64 k)) rfl).trans (run z v)⟩

private theorem addressTail (mem : Bytes i s) (ip next : Addr) (a b : Nat) (h : a + b ≤ 5)
    (start : next = ip + BitVec.ofNat 64 a) :
    ReadsTo i s n (do
      Fetch_Bytes next (b : Int)
      liftM (Std.Bits.Add_int (n := 64) next (b : Int)) : SM Addr) (Advanced ip) := by
  refine ReadsTo.bind _ _ (mem.fetchBytes _ _).to fun _ j _ => ?_
  refine ⟨.ok (BitVec.add next (BitVec.ofNat 64 b)),j,?_,?_,fun z v => rfl⟩
  · rintro _ ⟨⟩
  · rintro _ ⟨⟩
    refine ⟨a + b,h,?_⟩
    rw [start,BitVec.ofNat_add,← BitVec.add_assoc]
    rfl

theorem Bytes.addressEnd (mem : Bytes i s) (ip : Addr) (mod : BitVec 2) (rm : BitVec 3) :
    ReadsTo i s n (Fetch_Address_Bytes ip mod rm) (Advanced ip) := by
  unfold Fetch_Address_Bytes
  extract_lets disp next jp
  obtain ⟨d,hd,eq⟩ : ∃ d : Nat, d ≤ 4 ∧ disp = (d : Int) := by
    dsimp only [disp]
    split
    · exact ⟨1,by decide,rfl⟩
    · split
      · exact ⟨4,by decide,rfl⟩
      · exact ⟨0,by decide,rfl⟩
  have tail (a b : Nat) (h : a + b ≤ 5) (nx : Addr) (start : nx = ip + BitVec.ofNat 64 a)
      (j : Nat) : ReadsTo i s j (jp () (b : Int) nx) (Advanced ip) :=
    addressTail mem ip nx a b h start
  have first : next = ip + BitVec.ofNat 64 0 := by simp [next]
  clear_value disp next jp
  subst eq
  split
  · refine ReadsTo.bind _ _ (mem.fetch _).orUd.to fun sib j _ => ?_
    refine ReadsTo.add ip 1 _ ?_
    dsimp only
    split
    · exact tail 1 4 (by decide) _ rfl j
    · exact tail 1 d (by omega) _ rfl j
  · exact tail 0 d (by omega) _ first n

end Prefix

theorem DecoderState.addressEnd (d : DecoderState inst i s) (legacy : Prefix.Legacy s c)
    (n : Nat) (ip : Addr) (mod : BitVec 2) (rm : BitVec 3) :
    Prefix.ReadsTo i s n (Instructions.NOP_Address_End ip c mod rm) (Prefix.Advanced ip) := by
  have big : (c.address_size == 16) = false := by
    rcases legacy.address with h | h <;> rw [h] <;> rfl
  unfold Instructions.NOP_Address_End
  simp only [big,Bool.false_eq_true,↓reduceIte]
  exact d.bytes.addressEnd ip mod rm

theorem Opcode.addressError (op : Opcode i s esc c ip x n j keep) (d : DecoderState inst i s)
    (k : Nat) {e : Prefix.Error} (f : Prefix.Fault e ∨ e = Prefix.ud)
    (run : ∀ z, Prefix.Variant i s z →
      (decoder esc ip c).run (afterFetches z n) = some (.error e,afterFetches z k)) :
    PathReplay i s := by
  rcases f with fault | rfl
  · exact op.fetchError d k fault run
  · exact op.locked d k run

theorem Opcode.nopMemory (op : Opcode i s esc c ip x n j keep)
    (d : DecoderState inst i s) (k : Nat) (mod : BitVec 2) (rm : BitVec 3) (_hm : mod ≠ 3)
    (form : op.RunsForm k (Instructions.NOP_MEMv_0F1F (BitVec.add ip 2#64) c mod rm)) :
    PathReplay i s := by
  obtain ⟨r,l,f,ok,run⟩ := d.addressEnd op.legacy k (BitVec.add ip 2#64) mod rm
  cases r with
  | error e =>
    refine op.addressError d l (f e rfl) ?_
    intro z v
    rw [form z v]
    unfold Instructions.NOP_MEMv_0F1F
    exact congrArg some (specM_bind_run_error _ _ (run z v))
  | ok next =>
    refine op.nopAt d l next (.afterModRM (op.low d) (ok next rfl)) ?_
    intro z v
    rw [form z v]
    unfold Instructions.NOP_MEMv_0F1F
    apply congrArg some
    spec_bind_with (run z v)
    rfl

end Kernel.Proofs.Direct.UserInstr
