import Kernel.Proofs.FlowCertHostRead
import Kernel.Proofs.FlowCertHostPath

namespace Kernel.Proofs.Direct.FlowCert
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

open Kernel.Proofs.Checked.Ena NicAdmin
open scoped Service
openEnaInternals

variable {cfg : Ena.Config} {m : Ram}

theorem HostData.valid (_h : HostData m) (back : HostBacked m) (dma : cfg.dma = c6iMetalLayout.nicDma) :
    hostValid cfg m 0x1608000 = true := by
  have fits : cfg.inDma 0x1608000 196 = true := by
    unfold Config.inDma Config.dmaEnd Config.dmaBase
    rw [dma]; rfl
  rw [hostValid,fits,back.read]
  rfl

theorem HostData.enable (s : Kernel.Proofs.Checked.Ena.Step cfg m) (h : HostData s.ram) (back : HostBacked s.ram)
    (dma : cfg.dma = c6iMetalLayout.nicDma) (_regs : NicBar.AenqRegs cfg s.ram)
    (_head : s.nic.adminHead = 0) (_ready : s.nic.resetFinished = true)
    (_ok : s.nic.ctrl.failed = false) (out : Nat) :
    adminCommand s (wire 0 hostBytes) out =
      (withCtrl s {s.nic.ctrl with hostSet := true}, 0) := by
  exact hostCommandBody s out (h.valid back dma)

theorem hostStep (s : Kernel.Proofs.Checked.Ena.Step cfg m) (dma : cfg.dma = c6iMetalLayout.nicDma) :
    Frame (Window 0x1608000 196) s.ram (putField s (slot 0 + 4) 60 0).ram := by
  apply (clearedInput s dma 0).mono
  intro p hp
  change 0x1602000 + 2048 ≤ p.toNat
  unfold Window at hp
  omega

theorem hostClearAenq (s : Kernel.Proofs.Checked.Ena.Step cfg m) (dma : cfg.dma = c6iMetalLayout.nicDma)
    (regs : NicBar.AenqRegs cfg s.ram) :
    NicBar.AenqRegs cfg (putField s (slot 0 + 4) 60 0).ram := by
  apply regs.keep
  apply (clearedInput s dma 0).mono
  intro p hp
  change 0x1602000 + 2048 ≤ p.toNat
  unfold NicBar.ConfigBytes Window at hp
  omega

theorem hostNotify (s : Kernel.Proofs.Checked.Ena.Step cfg m) (i : Ena.Input) (dma : cfg.dma = c6iMetalLayout.nicDma)
    (regs : NicBar.AdminRegs cfg s.ram) (aenq : NicBar.AenqRegs cfg s.ram)
    (head : s.nic.adminHead = 0) (ready : s.nic.resetFinished = true)
    (ok : s.nic.ctrl.failed = false) (openAQ : s.nic.ctrl.wedged = false)
    (bytes : AqBytes s.ram 0 (wire 0 hostBytes))
    (host : HostData s.ram) (back : HostBacked s.ram) :
    (adminNotify i s 1).nic =
      completedDevice (if i.adminError != 0 then s.nic
        else {s.nic with ctrl := {s.nic.ctrl with hostSet := true}}) i 1 := by
  let u := putField s (slot 0 + 4) 60 0
  have same : u.nic = s.nic := clearedSlot s dma 0
  have frame := hostStep s dma
  have effect := HostData.enable u (host.frame frame) (back.frame frame) dma
    (hostClearAenq s dma aenq) (by rw [same,head]) (by rw [same,ready]) (by rw [same,ok]) (slot 0)
  refine (wireDevice (d := {s.nic with ctrl := {s.nic.ctrl with hostSet := true}})
    s i dma regs head (by decide) openAQ bytes ?_).1
  change (adminCommand u (wire 0 hostBytes) (slot 0)).2 = 0 ∧
    (adminCommand u (wire 0 hostBytes) (slot 0)).1.nic =
      {s.nic with ctrl := {s.nic.ctrl with hostSet := true}}
  rw [effect]
  simp [withCtrl,same]

end Kernel.Proofs.Direct.FlowCert
