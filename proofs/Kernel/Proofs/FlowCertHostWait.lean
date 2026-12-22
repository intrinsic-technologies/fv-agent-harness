import Kernel.Proofs.FlowCertHostValid
import Kernel.Proofs.FlowCertDoorbell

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

variable {cfg : Ena.Config} {m : Ram} {s : Kernel.Proofs.Checked.Ena.Step cfg m} {d : Ena.Device} {n : Nat}

def unarmed (d : Ena.Device) : Ena.Device := {d with ctrl := {d.ctrl with adminTail := none}}
def consumeTail (s : Kernel.Proofs.Checked.Ena.Step cfg m) (i : Ena.Input) (n : Nat) :=
  adminNotify i (withCtrl s {s.nic.ctrl with adminTail := none}) n

theorem controlAdmin (i : Ena.Input) (read : s.nic.ctrl.readRequest = none)
    (tail : s.nic.ctrl.adminTail = some n) (credit : s.nic.ctrl.credits = 0)
    (after : (consumeTail s i n).nic.ctrl.credits = 0) :
    serviceControl s i = if i.adminReady then consumeTail s i n else s := by
  have same : NicBar.readPhase s i = s := by simp only [NicBar.readPhase,read]
  rw [NicBar.control_split,same]
  simp only [NicBar.adminPhase,tail]
  split
  · exact eventSuffix_zero _ i after
  · exact eventSuffix_zero _ i credit

def afterHost (d : Ena.Device) (i : Ena.Input) : Ena.Device :=
  if i.adminReady then
    let u := unarmed d
    completedDevice (if i.adminError != 0 then u
      else {u with ctrl := {u.ctrl with hostSet := true}}) i 1
  else d

theorem afterHost_quiet (h : NoTraffic d) (i : Ena.Input) : NoTraffic (afterHost d i) := by
  unfold afterHost completedDevice
  repeat' split
  all_goals exact ⟨h.tx,h.rx,h.pool,h.tail,h.pending,h.pendingRx⟩

theorem hostControl (i : Ena.Input) (dma : cfg.dma = c6iMetalLayout.nicDma)
    (regs : NicBar.AdminRegs cfg s.ram) (aenq : NicBar.AenqRegs cfg s.ram)
    (early : Early s.nic) (head : s.nic.adminHead = 0) (ready : s.nic.resetFinished = true)
    (ok : s.nic.ctrl.failed = false) (tail : s.nic.ctrl.adminTail = some 1)
    (bytes : AqBytes s.ram 0 (wire 0 hostBytes)) (host : HostData s.ram) (back : HostBacked s.ram) :
    (serviceControl s i).nic = afterHost s.nic i := by
  let a := withCtrl s {s.nic.ctrl with adminTail := none}
  have effect : (consumeTail s i 1).nic =
      completedDevice (if i.adminError != 0 then a.nic
        else {a.nic with ctrl := {a.nic.ctrl with hostSet := true}}) i 1 :=
    hostNotify a i dma regs aenq head ready ok early.openAQ bytes host back
  have post : (consumeTail s i 1).nic.ctrl.credits = 0 := by
    rw [effect]
    unfold completedDevice
    repeat' split
    all_goals exact early.credit
  rw [controlAdmin i early.read tail early.credit post,afterHost]
  split
  · exact effect
  · rfl

theorem afterHost_success {i : Ena.Input} (now : i.adminReady = true)
    (clean : (afterHost d i).ctrl.failed = false) :
    (afterHost d i).adminHead = 1 ∧ (afterHost d i).ctrl.hostSet = true ∧
      (afterHost d i).ctrl.adminTail = none := by
  rw [afterHost,ite_eq_left now] at clean ⊢
  simp only [completedDevice] at clean ⊢
  split
  · simp_all
  · rename_i good
    have noError : (i.adminError != 0) = false := by
      have valid : rejected i i.adminError.toNat = false := by simpa using good
      simp [rejected] at valid
      have err : i.adminError = 0 := UInt8.toNat_inj.mp valid.1.1.1.1
      simp [err]
    simp [noError,unarmed]

end Kernel.Proofs.Direct.FlowCert
