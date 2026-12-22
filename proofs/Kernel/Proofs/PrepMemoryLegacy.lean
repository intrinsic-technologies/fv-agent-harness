import Kernel.Proofs.StoreSmall

namespace Kernel.Proofs.Direct.PrepMemory.Legacy
open X86 X86.Helpers X86.Machine X86Proofs
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

def bytes (am : AddrMode) (v : BitVec 32) : List UInt8 :=
  0xc7 :: am.modrm 0 :: (am.tail ++ immBytes 32 v)

theorem length (am : AddrMode) (v : BitVec 32) :
    (bytes am v).length = 6 + am.tail.length := by simp [bytes]; omega

structure Checked (pc : Addr) (am : AddrMode) (v : BitVec 32) : Prop where
  valid : am.Valid
  x : am.rexX = 0
  b : am.rexB = 0
  code : Encoded pc (bytes am v)
  running : pc ≠ 0x208000 ∧ pc ≠ 0x2074a0

theorem store [Bindings] [mm : MemoryModel Ram] [DataModel Ram] (s : X86.State Ram)
    (h : IRQ.Armed s) (am : AddrMode) (v : BitVec 32) (hv : am.Valid)
    (hx : am.rexX = 0) (hb : am.rexB = 0)
    (code : BytesAt s s.RIP (bytes am v))
    (lo : s.RIP.toNat + (bytes am v).length ≤ mm.limit)
    (wr : DataWritable s (am.addrAt s (6+am.tail.length)) 4) :
    let k := 6 + am.tail.length
    X86.Machine.step s = some (.next (afterStep s k fun t =>
      writeResult (dataAccess t "store") (.mem (am.addrAt s k) : Operand 32)
        (movSpec (v.signExtend 32)) (BitVec.add s.RIP (BitVec.ofNat 64 k)))) := by
  rw [length] at lo
  exact IRQ.Library.X86Proofs.mov_m32_imm32_step s h [] (by simp) (by decide)
    rfl rfl rfl rfl am hv (AddrContext.legacy s.DS am hx hb).toSeg v code lo wr

theorem at20ad28 : Checked 0x20ad28 (.abs none 0 0x802000) 0x900000 :=
  ⟨by unfold AddrMode.Valid; decide,rfl,rfl,by decide +kernel,by decide⟩

theorem at20ad3a : Checked 0x20ad3a (.abs none 0 0x802008) 0x0 :=
  ⟨by unfold AddrMode.Valid; decide,rfl,rfl,by decide +kernel,by decide⟩

theorem at20ad45 : Checked 0x20ad45 (.abs none 0 0x80200c) 0x0 :=
  ⟨by unfold AddrMode.Valid; decide,rfl,rfl,by decide +kernel,by decide⟩

theorem at20ad50 : Checked 0x20ad50 (.abs none 0 0x802010) 0xb00000 :=
  ⟨by unfold AddrMode.Valid; decide,rfl,rfl,by decide +kernel,by decide⟩

theorem at20ad63 : Checked 0x20ad63 (.abs none 0 0x802018) 0x0 :=
  ⟨by unfold AddrMode.Valid; decide,rfl,rfl,by decide +kernel,by decide⟩

theorem at20ad6e : Checked 0x20ad6e (.abs none 0 0x80201c) 0x0 :=
  ⟨by unfold AddrMode.Valid; decide,rfl,rfl,by decide +kernel,by decide⟩

theorem at20ad79 : Checked 0x20ad79 (.abs none 0 0x802020) 0x0 :=
  ⟨by unfold AddrMode.Valid; decide,rfl,rfl,by decide +kernel,by decide⟩

theorem at20ad8f : Checked 0x20ad8f (.abs none 0 0x802028) 0x0 :=
  ⟨by unfold AddrMode.Valid; decide,rfl,rfl,by decide +kernel,by decide⟩

theorem at20ad9a : Checked 0x20ad9a (.abs none 0 0x80202c) 0x0 :=
  ⟨by unfold AddrMode.Valid; decide,rfl,rfl,by decide +kernel,by decide⟩

theorem at20ada5 : Checked 0x20ada5 (.abs none 0 0x802030) 0xd00000 :=
  ⟨by unfold AddrMode.Valid; decide,rfl,rfl,by decide +kernel,by decide⟩

theorem at20adb8 : Checked 0x20adb8 (.abs none 0 0x802038) 0x0 :=
  ⟨by unfold AddrMode.Valid; decide,rfl,rfl,by decide +kernel,by decide⟩

theorem at20adc3 : Checked 0x20adc3 (.abs none 0 0x80203c) 0x0 :=
  ⟨by unfold AddrMode.Valid; decide,rfl,rfl,by decide +kernel,by decide⟩

theorem at20ae05 : Checked 0x20ae05 (.abs none 0 0x800000) 0xc :=
  ⟨by unfold AddrMode.Valid; decide,rfl,rfl,by decide +kernel,by decide⟩

theorem at20ae10 : Checked 0x20ae10 (.abs none 0 0x800010) 0x801000 :=
  ⟨by unfold AddrMode.Valid; decide,rfl,rfl,by decide +kernel,by decide⟩

theorem at20ae26 : Checked 0x20ae26 (.abs none 0 0x800018) 0x802000 :=
  ⟨by unfold AddrMode.Valid; decide,rfl,rfl,by decide +kernel,by decide⟩

end Kernel.Proofs.Direct.PrepMemory.Legacy
