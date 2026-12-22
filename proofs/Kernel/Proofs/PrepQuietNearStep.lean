import Kernel.Proofs.BranchJump

namespace Kernel.Proofs.Direct.PrepQuiet

open X86 X86.Machine X86.Helpers X86Proofs
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

variable {σ : Type} [PhysicalMemory σ]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ]

theorem jcc_rel32 [Bindings] [MemoryModel σ] [DataModel σ] (s : X86.State σ)
    (h : IRQ.Armed s) (cc : BitVec 4)
    (disp : BitVec 32) (hcode : BytesAt s s.RIP (0x0F :: jccOpcode32 cc :: immBytes 32 disp))
    (hlow : s.RIP.toNat + 6 ≤ memoryLimit σ)
    (htarget : condHolds cc (StatusFlags.ofRFLAGS s.RFLAGS) = true →
      (BitVec.add (BitVec.add s.RIP 6#64) (disp.signExtend 64)).toNat < memoryLimit σ) :
    X86.Machine.step s translation events = some (.next (afterStep s 6 fun t =>
      branchState t (condHolds cc (StatusFlags.ofRFLAGS s.RFLAGS)) (BitVec.add s.RIP 6#64)
        (BitVec.add (BitVec.add s.RIP 6#64) (disp.signExtend 64)))) :=
  IRQ.Library.X86Proofs.jcc_rel32_step s h cc disp hcode hlow htarget

theorem jmp_rel32 [Bindings] [MemoryModel σ] [DataModel σ] [StackModel σ] (s : X86.State σ)
    (h : IRQ.Armed s) (disp : BitVec 32)
    (hcode : BytesAt s s.RIP (0xE9 :: immBytes 32 disp)) (hlow : s.RIP.toNat + 5 ≤ memoryLimit σ)
    (htarget : (BitVec.add (BitVec.add s.RIP 5#64) (disp.signExtend 64)).toNat < memoryLimit σ) :
    X86.Machine.step s translation events = some (.next (afterStep s 5 fun t =>
      branchState t true (BitVec.add s.RIP 5#64)
        (BitVec.add (BitVec.add s.RIP 5#64) (disp.signExtend 64)))) :=
  IRQ.Library.X86Proofs.jmp_rel32_step s h disp hcode hlow htarget

end Kernel.Proofs.Direct.PrepQuiet
