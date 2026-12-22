import Kernel.Proofs.RunGuardHostShutdown

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions Registry NicAdmin.Submit NicExec.AttrReturn
open scoped X86.Machine.Hardware

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x z d a : PlatformState} {i j l u : Nat}

theorem AttrReply.fields (out : AttrReply w e sig b x l d u a) :
    a.cpu.RIP = 0x2099ce ∧ a.cpu.GPR[4] = 0x123fd60 ∧ a.cpu.GPR[3] = 0x123fe98 ∧
    a.cpu.GPR[14] = 0 ∧ a.cpu.GPR[5] = 0x123fe80 ∧ a.cpu.GPR[12] = 0xb2d05e00 ∧
    memLoad a.cpu.external 0x62a9e0 16 = 2 := by
  obtain ⟨_,_,req,_,ret⟩ := out.result
  exact ⟨ret.pc,ret.sp,(ret.keep 3 (by decide) (by decide)).trans req.bx,
    (ret.keep 14 (by decide) (by decide)).trans req.zero,
    (ret.keep 5 (by decide) (by decide)).trans req.bp,
    (ret.keep 12 (by decide) (by decide)).trans req.base,ret.tail⟩

theorem AttrReply.accepted (out : AttrReply w e sig b x l d u a)
    (ok : a.cpu.GPR[0].setWidth 32 ≠ 0) :
    FlowCert.AdminIdle a.nic.dev ∧ a.nic.dev.adminHead = 2 ∧ a.nic.dev.ctrl.failed = false ∧
    MacLog.Prior w (traceWith e sig b) u ∧ NicAdmin.Mac.Copy.Source w a.cpu.external := by
  obtain ⟨_,_,_,_,ret⟩ := out.result
  obtain ⟨accepted,bytes⟩ := ret.ok ok
  exact out.watch.accepted out.armed.polling accepted bytes

theorem HostArmed.fromAttributes (out : HostArmed w e sig b i x j z) (hb : Booted pin w e b)
    (next : ∀ {l d u a}, HostReply w e sig b i x j z l d → d.cpu.GPR[0].setWidth 32 ≠ 0 →
      AttrReply w e sig b x l d u a →
      Resume.Plan e sig (Assembly.Tick w e sig b) u a (Assembly.Slice.AtAdminReport w e sig b)) :
    Resume.Plan e sig (Assembly.Tick w e sig b) j z (Assembly.Slice.AtAdminReport w e sig b) := by
  apply (out.commands hb).bind
  rintro _ _ ⟨_,_,reply,branch⟩
  rcases branch with ⟨_,down⟩ | ⟨ok,attrs⟩
  · exact down.report hb reply.tail
  · exact next reply ok attrs

end Kernel.Proofs.Direct.RunGuardCold
