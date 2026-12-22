import Kernel.Proofs.RunGuardClockFrames
import Kernel.Proofs.LoaderBoundaryColdMapping

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NetRun.Calibration
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Registry RoleLoader ProcRecovery
open LoaderBoundary (RoleWrites MappedImage)
open ColdGuard (SessionByte)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 320000
set_option pp.structureInstances false

variable {w : InitialWorld} {r : Role} {x y z : View}

theorem validateEntry (hw : valid w) (c : Validating w r x y)
    (d : RoleData w (r.slot.val+1) y.ram) :
    PC.High.Guard w (fun _ => False) RoleWrites (validateLoadCost w r) y
      (fun t => RetainedElf w r x t ∧ Load.Entry t.ram 0x123ff50 ∧
        Frame SessionByte x.ram t.ram) := by
  have check := ProcRecovery.Cold.High.Validate.bootCovered
    (D := fun _ => False) (J := RoleWrites) hw c.caller c.module d.present
  unfold validateLoadCost
  refine (PC.High.Guard.present check d.present).bind ?_
  rintro z ⟨⟨ok,entry⟩,pres⟩
  have post := after_validation d ok pres
  have call := LoaderBoundary.Direction.enter_load ok.pc ok.result ok.sp (ok.bp.trans c.bp)
    (ok.bx.trans c.bx) (ok.r14.trans c.namePtr) post.code ok.valid ok.image post.layout
    post.counters.current post.memory post.rows pres
  exact PC.High.Guard.ofGuard (call.weaken fun _ h =>
    ⟨retained_elf c ok post h,entry.ready h,validation c ok h⟩)

theorem afterLoad (hw : valid w) (h : RetainedElf w r x y)
    (out : Load.BootPost r.slot 0x123fef0 0x123ff50 y z)
    (pres : Present z.ram) :
    PC.High.Guard w (fun _ => False) RoleWrites stackCost z
      (fun t => Load.AfterStack w r x z t ∧ Frame SessionByte y.ram t.ram) := by
  have d := h.data.image_frame (out.frame.mono fun _ => ImageKeep.load)
    out.space.tree out.space.backed pres
  obtain ⟨regs,info⟩ := h.toLoadingElf.restore out.sp out.bp out.bx out.r14
  have input := h.toLoadingElf.stack_input out.frame d.layout out.space.tree out.space.backed
  have log : StackLog r.slot RoleWrites := StackLog.of_slot fun _ hp => ⟨r,hp⟩
  have run := ProcRecovery.Cold.High.Load.mapStackKept (D := fun _ => False)
    hw (by decide) boot_stack out.pc out.result regs info input log
  exact run.weaken fun _ pair =>
    ⟨⟨h.mapped out.frame d pair.1,pair.2,pair.1.state.tree⟩,mapping (r := r) out pair.1⟩

theorem stackMap (hw : valid w) (h : RetainedElf w r x y)
    (entry : Load.Entry y.ram 0x123ff50) (pre : Frame SessionByte x.ram y.ram) :
    PC.High.Guard w (fun _ => False) RoleWrites (Load.cost r.slot y.ram 0x123ff50 + stackCost)
      y (fun t => MappedImage w r x t ∧ Frame SessionByte x.ram t.ram) := by
  obtain ⟨_,ready⟩ := h.ready
  have run : PC.High.Guard w (fun _ => False) RoleWrites (Load.cost r.slot y.ram 0x123ff50) y
      (Load.BootPost r.slot 0x123fef0 0x123ff50 y) :=
    (ProcRecovery.Cold.Load.boot (D := fun _ => False) hw ready.caller ready.image).logMono
      (fun _ _ write => ⟨r,Load.journal_slot write⟩)
  refine (PC.High.Guard.present run ready.caller.present).bind ?_
  rintro z ⟨out,pres⟩
  exact (afterLoad hw h out pres).weaken fun _ a => ⟨⟨y,h,entry,z,out,a.1⟩,pre.trans a.2⟩

end Kernel.Proofs.Direct.NetRun.Calibration
