import Kernel.Proofs.NicBarAdminRegs
import Kernel.Proofs.World

namespace Kernel.Proofs.Direct.FlowCert
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Proofs.Checked.Ena
open scoped Service
openEnaInternals
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

variable {cfg : Ena.Config} {m : Ram} {h : Nat} {s t : Kernel.Proofs.Checked.Ena.Step cfg m} {i : Ena.Input}

theorem notifyResult (dma : cfg.dma = c6iMetalLayout.nicDma) (regs : NicBar.AdminRegs cfg s.ram)
    (head : s.nic.adminHead = h) (early : h < 11) :
    adminNotify i s (h+1) = (adminOne i enaAqBase enaAcqBase 32 32 s).getD s := by
  cases wedge : s.nic.ctrl.wedged
  case true =>
    simp only [adminNotify,adminOne,wedge,Id.run,pure,ite_true]
    rfl
  have small : h+1 < 65536 := by omega
  have delta : (h+1+65536-h%65536)%65536 = 1 := by omega
  have step : advance h (h+1) 32 = some 1 := by simp [advance,guard,small,delta]
  have valid : ringValid cfg 0x1601000 32 64 = true ∧ ringValid cfg 0x1602000 32 64 = true := by
    unfold ringValid Config.inDma Config.dmaEnd Config.dmaBase
    rw [dma]
    decide
  have cap : 0x400020 % 65536 = 32 := rfl
  have skip : (0x400020 / 65536 != 64 || 0x400020 / 65536 != 64 ||
      !ringValid cfg 0x1601000 32 64 || !ringValid cfg 0x1602000 32 64) = false := by
    rw [valid.1,valid.2]; rfl
  simp only [adminNotify,Id.run,pure,regs.aq,regs.acq,regs.aqCaps,regs.acqCaps,
    wedge,head,cap,skip,Bool.false_eq_true,ite_false,show min 32 32 = 32 by decide,step]
  change consume (adminOne i enaAqBase enaAcqBase 32 32) s 1 =
    (adminOne i enaAqBase enaAcqBase 32 32 s).getD s
  rw [consume]
  cases adminOne i enaAqBase enaAcqBase 32 32 s <;> rfl

theorem notifyOne (dma : cfg.dma = c6iMetalLayout.nicDma) (regs : NicBar.AdminRegs cfg s.ram)
    (head : s.nic.adminHead = h) (early : h < 11)
    (run : adminOne i enaAqBase enaAcqBase 32 32 s = some t) :
    adminNotify i s (h+1) = t := by
  rw [notifyResult dma regs head early,run]
  rfl

end Kernel.Proofs.Direct.FlowCert
