import Kernel.Proofs.NicAdminGetcwdSegEnd

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold.Fresh
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b h c : PlatformState} {l l2 : Nat}

theorem SegEnd.ofTrap {D : Addr → Prop} {J : Addr → UInt8 → Prop} {Q : View → Prop}
    (kc : SlotModel.KernelState h)
    (body : Span e sig (Tick w e sig b) l h l2 c)
    (secure : Span e sig (SlotModel.HighCert.TrapSecure D J w e sig) l h l2 c)
    (mxB : FxState.ValidMXCSR h.cpu.MXCSR → FxState.ValidMXCSR c.cpu.MXCSR)
    (res : SlotModel.HighCert.TrapResult D w e h Q c)
    (kc2 : Direct.SysTransition.kernelCode c.cpu.CS) :
    SegEnd w e sig b l h l2 c ∧ ∃ z, Q z ∧ Frame Inputs z.ram (view c).ram ∧
      (view c).pc = z.pc ∧ (view c).regs = z.regs := by
  have kst := SlotModel.SysTransition.KernelState.ofTrapResult kc res kc2
  obtain ⟨post,_,kept2,data2,_,backing,z,out,rel,_⟩ := res
  exact ⟨⟨body,post.toReady,kst,kept2,data2,backing,SlotModel.HighCert.TrapSecure.tables secure,
    fun old => SlotModel.HighCert.TrapSecure.memory secure kept2 old,
    fun old => SlotModel.HighCert.TrapSecure.priorBlock secure old,mxB⟩,
    z,out,rel.mem.mono fun _ hp => Direct.HighCert.Support.inputs _ hp,rel.pc,rel.regs⟩

end Kernel.Proofs.Direct.RunGuardCold.Fresh
