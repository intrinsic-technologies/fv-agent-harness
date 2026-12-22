import Kernel.Proofs.NicBarControlStep
import Kernel.Proofs.FlowCertFeatureNotify
import Kernel.Proofs.FlowCertNoticeNotify

namespace Kernel.Proofs.Direct.NicBar.LinkDisable
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Proofs.Checked.Ena Kernel.Spec.Guarantees
open Kernel.Spec.Platform Kernel.Spec.Execution
open FlowCert (disableBytes completedDevice)
open NicAdmin (wire AqBytes)
open scoped Kernel.Proofs.Direct.Service
openEnaInternals
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

structure Request (d : Ena.Device) : Prop where
  read : d.ctrl.readRequest = none
  tail : d.ctrl.txTail = none
  pending : d.ctrl.txPending = []
  tx : ∃ q, d.tx = some q ∧ q.sqBase.isSome
  head : d.adminHead = 10
  reset : d.resetFinished = true
  clean : d.ctrl.failed = false
  was : d.ctrl.disabled = false
  openAQ : d.ctrl.wedged = false

structure Answered (d : Ena.Device) : Prop where
  idle : DmaRun.BootIdle d
  tx : ∃ q, d.tx = some q ∧ q.sqBase.isSome
  head : d.adminHead = 11
  ok : d.ctrl.failed = false → d.ctrl.disabled = true ∧ d.ctrl.groups = 0

def Action (d : Ena.Device) : Prop :=
  (Request d ∧ d.ctrl.adminTail = some 11) ∨ Answered d

variable {cfg : Ena.Config} {m : Ram} {d z : Ena.Device}

theorem Request.keep (req : Request d) (same : persistent z = persistent d) : Request z := by
  refine ⟨(congrArg (fun a => a.ctrl.readRequest) same).trans req.read,
    (congrArg (fun a => a.ctrl.txTail) same).trans req.tail,
    (congrArg (fun a => a.ctrl.txPending) same).trans req.pending,?_,
    (congrArg Ena.Device.adminHead same).trans req.head,
    (congrArg Ena.Device.resetFinished same).trans req.reset,
    (congrArg (fun a => a.ctrl.failed) same).trans req.clean,
    (congrArg (fun a => a.ctrl.disabled) same).trans req.was,
    (congrArg (fun a => a.ctrl.wedged) same).trans req.openAQ⟩
  obtain ⟨q,eq,on⟩ := req.tx
  exact ⟨q,(congrArg Ena.Device.tx same).trans eq,on⟩

theorem Answered.keep (ans : Answered d) (same : persistent z = persistent d) : Answered z := by
  obtain ⟨q,eq,on⟩ := ans.tx
  refine ⟨keepIdle ans.idle same,⟨q,(congrArg Ena.Device.tx same).trans eq,on⟩,
    (congrArg Ena.Device.adminHead same).trans ans.head,?_⟩
  intro ok
  obtain ⟨off,groups⟩ := ans.ok ((congrArg (fun a => a.ctrl.failed) same).symm.trans ok)
  exact ⟨(congrArg (fun a => a.ctrl.disabled) same).trans off,
    (congrArg (fun a => a.ctrl.groups) same).trans groups⟩

theorem Action.keep (a : Action d) (same : persistent z = persistent d) : Action z :=
  a.imp (fun h => ⟨h.1.keep same,(congrArg (fun r => r.ctrl.adminTail) same).trans h.2⟩)
    (fun h => h.keep same)

theorem Action.quiet (a : Action d) : d.ctrl.txTail = none ∧ d.ctrl.txPending = [] :=
  a.elim (fun req => ⟨req.1.tail,req.1.pending⟩)
    (fun ans => ⟨ans.idle.tail,ans.idle.pending⟩)

theorem Request.finish (req : Request d) (i : Ena.Input) (free : d.ctrl.adminTail = none) :
    Answered (completedDevice (if i.adminError != 0 then d
      else {d with ctrl := {d.ctrl with aenqConfigured := true, groups := 0, disabled := true}}) i 11) := by
  obtain ⟨q,eq,on⟩ := req.tx
  simp only [completedDevice]
  by_cases bad : NicAdmin.rejected i i.adminError.toNat = true
  · rw [ite_eq_left bad]
    split
    all_goals exact ⟨⟨req.read,free,req.tail,req.pending⟩,⟨q,eq,on⟩,rfl,
      fun ok => False.elim ((by decide : true ≠ false) ok)⟩
  · have valid : NicAdmin.rejected i i.adminError.toNat = false := by simpa using bad
    simp [NicAdmin.rejected] at valid
    have err : i.adminError = 0 := UInt8.toNat_inj.mp valid.1.1.1.1
    rw [ite_eq_right bad,ite_eq_right (show ¬ (i.adminError != 0) = true by simp [err])]
    exact ⟨⟨req.read,free,req.tail,req.pending⟩,⟨q,eq,on⟩,rfl,fun _ => ⟨rfl,rfl⟩⟩

theorem Request.service (s : Kernel.Proofs.Checked.Ena.Step cfg m) (i : Ena.Input)
    (dma : cfg.dma = c6iMetalLayout.nicDma) (req : Request s.nic)
    (tail : s.nic.ctrl.adminTail = some 11) (posted : s.nic.rx.map (·.posted) = some 32)
    (regs : AdminRegs cfg s.ram) (bytes : AqBytes s.ram 10 (wire 10 disableBytes)) :
    let a := adminPhase (readPhase s i) i
    Action a.nic ∧ FlowCert.Notice s.nic.adminHead s a := by
  have rd : readPhase s i = s := by simp only [readPhase,req.read]
  dsimp only
  rw [rd]
  simp only [adminPhase,tail]
  split
  · let t := withCtrl s {s.nic.ctrl with adminTail := none}
    have init : Request t.nic := ⟨req.read,req.tail,req.pending,req.tx,req.head,
      req.reset,req.clean,req.was,req.openAQ⟩
    have effect := FlowCert.disableNotify t i dma regs req.head req.reset req.clean posted req.openAQ bytes
    have ack : Answered (adminNotify i t 11).nic := by
      rw [effect]
      exact init.finish i rfl
    have pre : FlowCert.Notice s.nic.adminHead s t :=
      ⟨.refl _,rfl,rfl,rfl,rfl,rfl,rfl⟩
    exact ⟨.inr ack,pre.trans (FlowCert.notice t i dma regs req.head (by decide : 10 < 11))⟩
  · exact ⟨.inl ⟨req,tail⟩,.refl _ _⟩

theorem Request.serviceRx (s : Kernel.Proofs.Checked.Ena.Step cfg m) (i : Ena.Input)
    (dma : cfg.dma = c6iMetalLayout.nicDma) (req : Request s.nic)
    (tail : s.nic.ctrl.adminTail = some 11) (posted : s.nic.rx.map (·.posted) = some 32)
    (regs : AdminRegs cfg s.ram) (bytes : AqBytes s.ram 10 (wire 10 disableBytes))
    (prog : RxPost.Programmed s.nic) :
    RxPost.Programmed (adminPhase (readPhase s i) i).nic := by
  have rd : readPhase s i = s := by simp only [readPhase,req.read]
  rw [rd]
  simp only [adminPhase,tail]
  split
  · rw [FlowCert.disableNotify (withCtrl s {s.nic.ctrl with adminTail := none}) i dma regs
      req.head req.reset req.clean posted req.openAQ bytes]
    simp only [completedDevice]
    repeat' split
    all_goals exact prog.keep rfl rfl
  · exact prog

end Kernel.Proofs.Direct.NicBar.LinkDisable
