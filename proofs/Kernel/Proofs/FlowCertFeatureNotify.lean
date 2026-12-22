import Kernel.Proofs.FlowCertAdminRead
import Kernel.Proofs.FlowCertFeature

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

theorem getGroupsDevice (s : Kernel.Proofs.Checked.Ena.Step cfg m) (i : Ena.Input) (dma : cfg.dma = c6iMetalLayout.nicDma)
    (regs : NicBar.AdminRegs cfg s.ram) (head : s.nic.adminHead = 2)
    (ready : s.nic.resetFinished = true) (ok : s.nic.ctrl.failed = false)
    (groups : s.nic.ctrl.groups = 0xff)
    (openAQ : s.nic.ctrl.wedged = false)
    (bytes : AqBytes s.ram 2 (wire 2 getGroupsBytes)) :
    let t := adminNotify i s 3
    t.nic = completedDevice s.nic i 3 ∧ adminOne i enaAqBase enaAcqBase 32 32 s = some t := by
  let u := putField s (slot 2 + 4) 60 0
  have same : u.nic = s.nic := clearedSlot s dma 2
  have effect := getGroupsCommand u (by rw [same,head]) (by rw [same,ready])
    (by rw [same,ok]) (by rw [same,groups]) (slot 2)
  have effect' : (adminCommand u (wire 2 getGroupsBytes) (slot 2)).2 = 0 ∧
      (adminCommand u (wire 2 getGroupsBytes) (slot 2)).1.nic = s.nic := by
    rw [effect]
    refine ⟨rfl,?_⟩
    rw [(acqStored dma _ 0xff (a := slot 2+12) (n := 4) (by decide) (by decide)).nic,
        (acqStored dma _ 0xff (a := slot 2+8) (n := 4) (by decide) (by decide)).nic,same]
  obtain ⟨dev,run⟩ := wireDevice (d := s.nic) s i dma regs head (by decide) openAQ bytes effect'
  rw [show (if i.adminError != 0 then s.nic else s.nic) = s.nic by split <;> rfl] at dev
  exact ⟨dev,run⟩

theorem setGroupsNotify (s : Kernel.Proofs.Checked.Ena.Step cfg m) (i : Ena.Input) (dma : cfg.dma = c6iMetalLayout.nicDma)
    (regs : NicBar.AdminRegs cfg s.ram) (head : s.nic.adminHead = 3)
    (ready : s.nic.resetFinished = true) (ok : s.nic.ctrl.failed = false)
    (openAQ : s.nic.ctrl.wedged = false)
    (bytes : AqBytes s.ram 3 (wire 3 setGroupsBytes)) :
    (adminNotify i s 4).nic =
      completedDevice (if i.adminError != 0 then s.nic
        else {s.nic with ctrl := {s.nic.ctrl with aenqConfigured := true, groups := 0x1f, disabled := false}}) i 4 := by
  let u := putField s (slot 3 + 4) 60 0
  have same : u.nic = s.nic := clearedSlot s dma 3
  have effect := setGroupsCommand u (by rw [same,head]) (by rw [same,ready])
    (by rw [same,ok]) (slot 3)
  refine (wireDevice (d := {s.nic with ctrl := {s.nic.ctrl with aenqConfigured := true, groups := 0x1f, disabled := false}})
    s i dma regs head (by decide) openAQ bytes ?_).1
  change (adminCommand u (wire 3 setGroupsBytes) (slot 3)).2 = 0 ∧
    (adminCommand u (wire 3 setGroupsBytes) (slot 3)).1.nic =
      {s.nic with ctrl := {s.nic.ctrl with aenqConfigured := true, groups := 0x1f, disabled := false}}
  rw [effect]
  simp [withCtrl,same]

theorem setMtuNotify (s : Kernel.Proofs.Checked.Ena.Step cfg m) (i : Ena.Input) (dma : cfg.dma = c6iMetalLayout.nicDma)
    (regs : NicBar.AdminRegs cfg s.ram) (head : s.nic.adminHead = 4)
    (ready : s.nic.resetFinished = true) (ok : s.nic.ctrl.failed = false)
    (credit : s.nic.ctrl.credits = 16) (openAQ : s.nic.ctrl.wedged = false)
    (bytes : AqBytes s.ram 4 (wire 4 setMtuBytes)) :
    (adminNotify i s 5).nic =
      completedDevice (if i.adminError != 0 then s.nic
        else {s.nic with ctrl := {s.nic.ctrl with mtu := 1500}}) i 5 := by
  let u := putField s (slot 4 + 4) 60 0
  have same : u.nic = s.nic := clearedSlot s dma 4
  have effect := setMtuCommand u (by rw [same,head]) (by rw [same,ready])
    (by rw [same,ok]) (by rw [same,credit]) (slot 4)
  refine (wireDevice (d := {s.nic with ctrl := {s.nic.ctrl with mtu := 1500}})
    s i dma regs head (by decide) openAQ bytes ?_).1
  change (adminCommand u (wire 4 setMtuBytes) (slot 4)).2 = 0 ∧
    (adminCommand u (wire 4 setMtuBytes) (slot 4)).1.nic =
      {s.nic with ctrl := {s.nic.ctrl with mtu := 1500}}
  rw [effect]
  simp [withCtrl,same]

theorem disableNotify (s : Kernel.Proofs.Checked.Ena.Step cfg m) (i : Ena.Input) (dma : cfg.dma = c6iMetalLayout.nicDma)
    (regs : NicBar.AdminRegs cfg s.ram) (head : s.nic.adminHead = 10)
    (ready : s.nic.resetFinished = true) (ok : s.nic.ctrl.failed = false)
    (posted : s.nic.rx.map (·.posted) = some 32) (openAQ : s.nic.ctrl.wedged = false)
    (bytes : AqBytes s.ram 10 (wire 10 disableBytes)) :
    (adminNotify i s 11).nic =
      completedDevice (if i.adminError != 0 then s.nic
        else {s.nic with ctrl := {s.nic.ctrl with aenqConfigured := true, groups := 0, disabled := true}}) i 11 := by
  let u := putField s (slot 10 + 4) 60 0
  have same : u.nic = s.nic := clearedSlot s dma 10
  have effect := disableCommand u (by rw [same,head]) (by rw [same,ready])
    (by rw [same,ok]) (by rw [same,posted]) (slot 10)
  refine (wireDevice (d := {s.nic with ctrl := {s.nic.ctrl with aenqConfigured := true, groups := 0, disabled := true}})
    s i dma regs head (by decide) openAQ bytes ?_).1
  change (adminCommand u (wire 10 disableBytes) (slot 10)).2 = 0 ∧
    (adminCommand u (wire 10 disableBytes) (slot 10)).1.nic =
      {s.nic with ctrl := {s.nic.ctrl with aenqConfigured := true, groups := 0, disabled := true}}
  rw [effect]
  simp [withCtrl,same]

end Kernel.Proofs.Direct.FlowCert
