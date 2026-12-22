import Kernel.Proofs.UserInstrGetpid
import Kernel.Proofs.UserAccessMappedByte

namespace Kernel.Proofs.Direct.UserInstr
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.PageTable
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 250000
set_option pp.structureInstances false

variable [inst : Bindings] {i : Fin 16} {s : BusCpu}

private theorem firstByte (d : DecoderState inst i s) {x : UInt8}
    (atRip : userMappedByte s.external.ram s.RIP.toNat x i) :
    ((Mem_Fetch s.RIP 8).run s).1 = .ok x.toBitVec := by
  have read := UserAccess.fetch8_mapped d.hardware d.code (ip := s.RIP) (.inl rfl) atRip 0
  rw [afterFetches_zero] at read
  exact read

theorem DecoderState.mappedCall (d : DecoderState inst i s)
    (b0 : userMappedByte s.external.ram s.RIP.toNat 0x0f i)
    (b1 : userMappedByte s.external.ram (BitVec.add s.RIP 1#64).toNat 5 i) :
    Opcode i s true (legacyContext s.DS) (BitVec.add s.RIP 1#64) 5 2 3 false := by
  have read := UserAccess.fetch8_mapped d.hardware d.code
    (ip := BitVec.add s.RIP 1#64) (.inr rfl) b1
  exact d.callOpcode (firstByte d b0) (read 1) (read 2)

theorem DecoderState.mappedGetpid (d : DecoderState inst i s)
    (b0 : userMappedByte s.external.ram s.RIP.toNat 0xb8 i)
    (b1 : userMappedByte s.external.ram (BitVec.add s.RIP 1#64).toNat 31 i)
    (b2 : userMappedByte s.external.ram (BitVec.add s.RIP 2#64).toNat 0 i)
    (b3 : userMappedByte s.external.ram (BitVec.add s.RIP 3#64).toNat 0 i)
    (b4 : userMappedByte s.external.ram (BitVec.add s.RIP 4#64).toNat 0 i) :
    Opcode i s false (legacyContext s.DS) s.RIP 0xb8 1 2 false ∧
      ∀ z, Prefix.Variant i s z →
        (decoder false s.RIP (legacyContext s.DS)).run (afterFetches z 1) =
          some (.ok (),writeResult (afterFetches z 6) (.reg 0) 31#32 (BitVec.add s.RIP 5#64)) := by
  have read := UserAccess.fetch8_mapped d.hardware d.code (ip := s.RIP) (.inl rfl) b0 1
  have op := d.movOpcode (firstByte d b0) read
  exact ⟨op,op.getpidRequest d (UserAccess.fetch32_mapped d.hardware d.code b1 b2 b3 b4 2)⟩

end Kernel.Proofs.Direct.UserInstr
