import Harness.Proofs.ServiceDecodeEmitState
set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2200000
namespace JobChannel.HTTPS.Agent.ServiceElf.Decode
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open _root_.JobChannel.Harness
open ToolsArgs (slotSP savedMemory libSpill writePrefix)
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ]
  {s t u v : X86.State σ} {m m' : σ} {i j k a stop pc : Nat} {x : Word}
  {raw buf bs xs ys : Bytes} {chunks : List Bytes}

variable {ix : Word} {n l : Nat}

structure Reference (m : σ) (idx pos : Nat) (data : Bytes) : Prop where
  small : idx ≤ 65536
  off : field32 m (cell idx 12) pos
  fits : pos + data.length ≤ 4194304
  bytes : Resident m (bump decoded pos) data

omit [Bindings] translation events in
theorem Reference.size (ref : Reference m i l xs) : xs.length < 2^32 := by
  have := ref.fits
  omega

variable [Separate σ]

theorem Emitting.save (p : Emitting s t m i bs ix)
    (w : PutBlock t u j (gpr t 5 + (-48#64)) x) : Emitting s u m j bs x := by
  have := p.args.depth
  have := p.args.room.2
  have := p.args.localNat 48 (by decide)
  have := p.size
  have bb : batchBase.toNat = 0x1003666b0 := rfl
  have eq : gpr t 5 + (-48#64) = frameAt s 48 := by rw [p.bp]; rfl
  rw [eq] at w
  have ch : Changed t.external u.external (SpanAt (frameAt s 48) 8) := by
    rw [w.mem]; exact change _ _ _ (by omega)
  refine ⟨p.toInReply.put w (by omega) (by unfold SpanAt ReplyLocal; intros; omega),
    p.diff.trans (ch.widen (by unfold SpanAt EmitWrites; intros; omega)),?_,
    by rw [w.regs]; exact p.table,ch.bytes p.bytes (by omega) (by unfold SpanAt; intros; omega)⟩
  rw [w.mem]
  exact p.loaded.self (s := t) _ _ (.inr (.inl (by omega))) (by decide) (by decide)

section
omit [Bindings] translation events
theorem field32.byte (h : field32 m x n) : memLoad m x 8 = n.toUInt8.toBitVec := by
  apply memLoad_eq_of_memByte (by decide)
  intro i hi
  obtain rfl : i = 0 := by omega
  rw [← storedByte_memLoad (n := 32) _ _ _ (by decide),show memLoad m x 32 = _ from h]
  apply UInt8.toNat_inj.mp
  simp only [storedByte,Nat.mul_zero,Nat.shiftRight_zero,BitVec.toNat_ofNat,UInt8.toNat_toBitVec]
  change n % 2^32 % 256 = n % 256 % 256
  omega

theorem lowByte (n : Nat) :
    (BitVec.ofNat 64 n).setWidth 8 = n.toUInt8.toBitVec := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth,BitVec.toNat_ofNat,UInt8.toNat_toBitVec]
  change n % 2^64 % 256 = n % 256
  omega

theorem byteTag (b : UInt8) : b.toNat.toUInt8.toBitVec = b.toBitVec := by simp

theorem scaledIndex (i : Nat) :
    ((BitVec.ofNat 64 i <<< (2 : Nat)) + 0) + BitVec.ofNat 64 i = rowIndex i := by
  rw [show (0 : Word) = 0#64 from rfl,BitVec.add_zero,BitVec.add_comm,← rowAddress,BitVec.add_zero]

theorem rowStep (i : Nat) :
    BitVec.ofNat 64 i + 1 = BitVec.ofNat 64 (i+1) := (BitVec.ofNat_add i 1).symm
end

end JobChannel.HTTPS.Agent.ServiceElf.Decode
