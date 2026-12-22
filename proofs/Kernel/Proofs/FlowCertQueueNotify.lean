import Kernel.Proofs.RunServiceFields
import Kernel.Proofs.FlowCertQueuePublish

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

theorem txCqNotify (s : Kernel.Proofs.Checked.Ena.Step cfg m) (i : Ena.Input) (dma : cfg.dma = c6iMetalLayout.nicDma)
    (regs : NicBar.AdminRegs cfg s.ram) (head : s.nic.adminHead = 5)
    (ready : s.nic.resetFinished = true) (ok : s.nic.ctrl.failed = false)
    (prior : s.nic.tx = none) (idle : s.nic.ctrl.txPending = [])
    (host : s.nic.ctrl.hostSet = true)
    (rx : s.nic.rx = none)
    (extra : s.nic.ctrl.extraCqs = [])
    (openAQ : s.nic.ctrl.wedged = false)
    (bytes : AqBytes s.ram 5 (wire 5 txCqBytes)) :
    let t := adminNotify i s 6
    t.nic = completedDevice (if i.adminError != 0 then s.nic else txCqReady s.nic) i 6 ∧
      (t.nic.ctrl.failed = false → CqReply 5 0 t.ram) := by
  let u := putField s (slot 5 + 4) 60 0
  have same : u.nic = s.nic := clearedSlot s dma 5
  have effect := txCqCommand u dma (by rw [same,head]) (by rw [same,ready])
    (by rw [same,ok]) (by rw [same,prior]) (by rw [same,idle])
    (by rw [same,host]) (by rw [same,rx]) (by rw [same,extra]) (slot 5)
  refine queueNotify (d := txCqReady s.nic) (post := CqReply 5 0)
    s i dma regs head (by decide) openAQ bytes ?_ ?_
  · intro r r' rep fr
    exact rep.frame (fr.mono (by intro p hp; unfold Window at hp ⊢; omega))
  · change (adminCommand u (wire 5 txCqBytes) (slot 5)).2 = 0 ∧
      (adminCommand u (wire 5 txCqBytes) (slot 5)).1.nic = txCqReady s.nic ∧
      CqReply 5 0 (adminCommand u (wire 5 txCqBytes) (slot 5)).1.ram
    rw [effect]
    refine ⟨rfl,?_,?_⟩
    · simp only [cqBody,RunService.field_nic,same]
    · exact cqWords (h := 5) {u with nic := txCqReady u.nic} dma 0 (clearedWord s dma 5)

theorem txSqNotify (s : Kernel.Proofs.Checked.Ena.Step cfg m) (i : Ena.Input) (dma : cfg.dma = c6iMetalLayout.nicDma)
    (regs : NicBar.AdminRegs cfg s.ram) (head : s.nic.adminHead = 6)
    (ready : s.nic.resetFinished = true) (ok : s.nic.ctrl.failed = false)
    (prior : s.nic.tx = some txCq)
    (host : s.nic.ctrl.hostSet = true)
    (openAQ : s.nic.ctrl.wedged = false)
    (bytes : AqBytes s.ram 6 (wire 6 txSqBytes)) :
    let t := adminNotify i s 7
    t.nic = completedDevice (if i.adminError != 0 then s.nic else txSqReady s.nic) i 7 ∧
      (t.nic.ctrl.failed = false → SqReply 6 0x1040 t.ram) := by
  let u := putField s (slot 6 + 4) 60 0
  have same : u.nic = s.nic := clearedSlot s dma 6
  have effect := txSqCommand u dma (by rw [same,head]) (by rw [same,ready])
    (by rw [same,ok]) (by rw [same,prior])
    (by rw [same,host]) (slot 6)
  refine queueNotify (d := txSqReady s.nic) (post := SqReply 6 0x1040)
    s i dma regs head (by decide) openAQ bytes ?_ ?_
  · intro r r' rep fr
    exact rep.frame (fr.mono (by intro p hp; unfold Window at hp ⊢; omega))
  · change (adminCommand u (wire 6 txSqBytes) (slot 6)).2 = 0 ∧
      (adminCommand u (wire 6 txSqBytes) (slot 6)).1.nic = txSqReady s.nic ∧
      SqReply 6 0x1040 (adminCommand u (wire 6 txSqBytes) (slot 6)).1.ram
    rw [effect]
    refine ⟨rfl,?_,?_⟩
    · simp only [sqBody,RunService.field_nic,same]
    · exact sqWords {u with nic := txSqReady u.nic} dma 6 0x1040

theorem rxCqNotify (s : Kernel.Proofs.Checked.Ena.Step cfg m) (i : Ena.Input) (dma : cfg.dma = c6iMetalLayout.nicDma)
    (regs : NicBar.AdminRegs cfg s.ram) (head : s.nic.adminHead = 7)
    (ready : s.nic.resetFinished = true) (ok : s.nic.ctrl.failed = false)
    (prior : s.nic.rx = none)
    (host : s.nic.ctrl.hostSet = true)
    (tx : s.nic.tx = some txSq)
    (extra : s.nic.ctrl.extraCqs = [])
    (openAQ : s.nic.ctrl.wedged = false)
    (bytes : AqBytes s.ram 7 (wire 7 rxCqBytes)) :
    let t := adminNotify i s 8
    t.nic = completedDevice (if i.adminError != 0 then s.nic else rxCqReady s.nic) i 8 ∧
      (t.nic.ctrl.failed = false → CqReply 7 1 t.ram) := by
  let u := putField s (slot 7 + 4) 60 0
  have same : u.nic = s.nic := clearedSlot s dma 7
  have effect := rxCqCommand u dma (by rw [same,head]) (by rw [same,ready])
    (by rw [same,ok]) (by rw [same,prior])
    (by rw [same,host]) (by rw [same,tx]) (by rw [same,extra]) (slot 7)
  refine queueNotify (d := rxCqReady s.nic) (post := CqReply 7 1)
    s i dma regs head (by decide) openAQ bytes ?_ ?_
  · intro r r' rep fr
    exact rep.frame (fr.mono (by intro p hp; unfold Window at hp ⊢; omega))
  · change (adminCommand u (wire 7 rxCqBytes) (slot 7)).2 = 0 ∧
      (adminCommand u (wire 7 rxCqBytes) (slot 7)).1.nic = rxCqReady s.nic ∧
      CqReply 7 1 (adminCommand u (wire 7 rxCqBytes) (slot 7)).1.ram
    rw [effect]
    refine ⟨rfl,?_,?_⟩
    · simp only [cqBody,RunService.field_nic,same]
    · exact cqWords (h := 7) {u with nic := rxCqReady u.nic} dma 1 (clearedWord s dma 7)

theorem rxSqNotify (s : Kernel.Proofs.Checked.Ena.Step cfg m) (i : Ena.Input) (dma : cfg.dma = c6iMetalLayout.nicDma)
    (regs : NicBar.AdminRegs cfg s.ram) (head : s.nic.adminHead = 8)
    (ready : s.nic.resetFinished = true) (ok : s.nic.ctrl.failed = false)
    (prior : s.nic.rx = some rxCq)
    (host : s.nic.ctrl.hostSet = true)
    (openAQ : s.nic.ctrl.wedged = false)
    (bytes : AqBytes s.ram 8 (wire 8 rxSqBytes)) :
    let t := adminNotify i s 9
    t.nic = completedDevice (if i.adminError != 0 then s.nic else rxSqReady s.nic) i 9 ∧
      (t.nic.ctrl.failed = false → SqReply 8 0x1044 t.ram) := by
  let u := putField s (slot 8 + 4) 60 0
  have same : u.nic = s.nic := clearedSlot s dma 8
  have effect := rxSqCommand u dma (by rw [same,head]) (by rw [same,ready])
    (by rw [same,ok]) (by rw [same,prior])
    (by rw [same,host]) (slot 8)
  refine queueNotify (d := rxSqReady s.nic) (post := SqReply 8 0x1044)
    s i dma regs head (by decide) openAQ bytes ?_ ?_
  · intro r r' rep fr
    exact rep.frame (fr.mono (by intro p hp; unfold Window at hp ⊢; omega))
  · change (adminCommand u (wire 8 rxSqBytes) (slot 8)).2 = 0 ∧
      (adminCommand u (wire 8 rxSqBytes) (slot 8)).1.nic = rxSqReady s.nic ∧
      SqReply 8 0x1044 (adminCommand u (wire 8 rxSqBytes) (slot 8)).1.ram
    rw [effect]
    refine ⟨rfl,?_,?_⟩
    · simp only [sqBody,RunService.field_nic,same]
    · exact sqWords {u with nic := rxSqReady u.nic} dma 8 0x1044

end Kernel.Proofs.Direct.FlowCert
