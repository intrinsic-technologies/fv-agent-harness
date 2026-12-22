import Kernel.Proofs.FlowCertQueuePublish
import Kernel.Proofs.FlowCertFeatureNotify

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

structure GroupsReply (m : Ram) : Prop where
  supported : Bytes m (slot 2 + 8) 4 (Service.Shadow.octets 0xff)
  enabled : Bytes m (slot 2 + 12) 4 (Service.Shadow.octets 0xff)

variable {cfg : Ena.Config} {m r : Ram} {s : Kernel.Proofs.Checked.Ena.Step cfg m}

theorem GroupsReply.frame (h : GroupsReply m) (fr : Frame (Window (slot 2 + 8) 8) m r) :
    GroupsReply r := by
  exact ⟨h.supported.frame fr (by decide) (by intro p hp; unfold Window at hp ⊢; omega),
    h.enabled.frame fr (by decide) (by intro p hp; unfold Window at hp ⊢; omega)⟩

theorem groupWord (m : Ram) {a : Nat} (fit : a+4 ≤ 2^64) :
    Bytes (put m a 4 (Service.Shadow.octets 0xff)) a 4 (Service.Shadow.octets 0xff) := by
  intro i hi
  rw [peek_put _ _ _ _ _ fit,addr_nat (by omega),ite_eq_left (by omega),Nat.add_sub_cancel_left]

theorem groupWords (s : Kernel.Proofs.Checked.Ena.Step cfg m) (dma : cfg.dma = c6iMetalLayout.nicDma) :
    GroupsReply (putField (putField s (slot 2 + 8) 4 0xff) (slot 2 + 12) 4 0xff).ram := by
  rw [(acq_field dma _ _ (a := slot 2+12) (n := 4) (by decide) (by decide)).2,
    (acq_field dma _ _ (a := slot 2+8) (n := 4) (by decide) (by decide)).2]
  refine ⟨?_,groupWord _ (by decide)⟩
  refine (groupWord s.ram (by decide : slot 2 + 8 + 4 ≤ 2^64)).frame
    (P := Window (slot 2+8) 4) ?_ (by decide) (fun _ hp => hp)
  intro p hp
  unfold Window at hp
  rw [peek_put _ _ _ _ _ (by decide),ite_eq_right (by omega)]

theorem GroupsReply.publish (h : GroupsReply s.ram) (dma : cfg.dma = c6iMetalLayout.nicDma)
    (i : Ena.Input) : GroupsReply (NicAdmin.publish i 2 2 0 s).ram := by
  exact h.frame ((queuePublish s dma i 2 2 0).mono (by
    intro p hp
    unfold Window at hp ⊢
    omega))

theorem getGroupsNotify (s : Kernel.Proofs.Checked.Ena.Step cfg m) (i : Ena.Input) (dma : cfg.dma = c6iMetalLayout.nicDma)
    (regs : NicBar.AdminRegs cfg s.ram) (head : s.nic.adminHead = 2)
    (ready : s.nic.resetFinished = true) (ok : s.nic.ctrl.failed = false)
    (groups : s.nic.ctrl.groups = 0xff) (openAQ : s.nic.ctrl.wedged = false)
    (bytes : AqBytes s.ram 2 (wire 2 getGroupsBytes)) :
    let t := adminNotify i s 3
    t.nic = completedDevice s.nic i 3 ∧ (t.nic.ctrl.failed = false → GroupsReply t.ram) := by
  obtain ⟨dev,run⟩ := getGroupsDevice s i dma regs head ready ok groups openAQ bytes
  refine ⟨dev,?_⟩
  intro clean
  have good : ¬rejected i i.adminError.toNat = true := by
    intro bad
    rw [dev,completedDevice,ite_eq_left bad] at clean
    contradiction
  simp only [rejected,Bool.or_eq_true,not_or] at good
  have zero : i.adminError = 0 := UInt8.toNat_inj.mp (by simpa using good.1.1.1.1)
  let u := putField s (slot 2 + 4) 60 0
  have same : u.nic = s.nic := clearedSlot s dma 2
  have effect := getGroupsCommand u (by rw [same,head]) (by rw [same,ready])
    (by rw [same,ok]) (by rw [same,groups]) (slot 2)
  have eval := wireStep s i head (by decide) openAQ bytes
  dsimp only at eval
  rw [zero,show ((0:UInt8) != 0) = false by decide,ite_eq_right (by decide)] at eval
  have out := Option.some.inj (run.symm.trans eval)
  rw [out]
  change GroupsReply (NicAdmin.publish i 2 2 (adminCommand u _ _).2 (adminCommand u _ _).1).ram
  rw [effect]
  exact (groupWords u dma).publish dma i

end Kernel.Proofs.Direct.FlowCert
