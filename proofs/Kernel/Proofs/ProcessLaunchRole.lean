import Kernel.Proofs.ProcessLaunchKeep
import Kernel.Proofs.ProcessLaunchImage
import Kernel.Proofs.ProcessLaunchGuardRows
import Kernel.Proofs.NetRunRoleMap

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NetRun.Loader
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Registry RoleLoader ProcRecovery ProcessLaunch
open LoaderBoundary (RoleWrites MappedImage)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 320000
set_option pp.structureInstances false

variable {w : InitialWorld} {r : Role} {x y z : View}

theorem validateHeaders (hw : valid w) (c : Validating w r x y)
    (d : RoleData w (r.slot.val+1) y.ram) :
    PC.High.Guard w (fun _ => False) RoleWrites (validateLoadCost w r) y
      (fun t => RetainedElf w r x t ∧ Load.Entry t.ram 0x123ff50 ∧
        Headers t.ram 0x123ff50 (r.bytes w) ∧ Frame BudgetBytes x.ram t.ram) := by
  have check := ProcRecovery.Cold.High.Validate.bootHeaders
    (D := fun _ => False) (J := RoleWrites) hw c.caller c.module d.present
  unfold validateLoadCost
  refine (PC.High.Guard.present check d.present).bind ?_
  rintro z ⟨⟨ok,entry,headers⟩,pres⟩
  have post := after_validation d ok pres
  have call := LoaderBoundary.Direction.enter_load ok.pc ok.result ok.sp (ok.bp.trans c.bp)
    (ok.bx.trans c.bx) (ok.r14.trans c.namePtr) post.code ok.valid ok.image post.layout
    post.counters.current post.memory post.rows pres
  exact PC.High.Guard.ofGuard (call.weaken fun _ h =>
    ⟨retained_elf c ok post h,entry.ready h,headers.ready h,validation c ok h⟩)

theorem stackImage (hw : valid w) (h : RetainedElf w r x y)
    (entry : Load.Entry y.ram 0x123ff50) (headers : Headers y.ram 0x123ff50 (r.bytes w))
    (pre : Frame BudgetBytes x.ram y.ram)
    (copy : ∀ j m, ProcRecovery.Cold.High.Load.CopyBody w (fun _ => False) r r.slot
      0x123fef0 0x123ff68 j m) :
    PC.High.Guard w (fun _ => False) RoleWrites (Load.cost r.slot y.ram 0x123ff50 + stackCost)
      y (fun t => MappedImage w r x t ∧ Frame BudgetBytes x.ram t.ram ∧
        KeptImage t.ram r.slot (r.bytes w)) := by
  obtain ⟨_,ready⟩ := h.ready
  have run : PC.High.Guard w (fun _ => False) RoleWrites (Load.cost r.slot y.ram 0x123ff50) y
      (fun t => Load.BootPost r.slot 0x123fef0 0x123ff50 y t ∧
        LastBytes t.ram r.slot (r.bytes w)) :=
    (ProcRecovery.Cold.High.Load.bootBytes (D := fun _ => False) hw ready.caller
      ready.image headers copy).logMono (fun _ _ write => ⟨r,Load.journal_slot write⟩)
  refine (PC.High.Guard.present run ready.caller.present).bind ?_
  rintro z ⟨⟨out,bytes⟩,pres⟩
  exact (afterLoad hw h out pres).weaken fun _ a =>
    ⟨⟨y,h,entry,z,out,a.1⟩,pre.trans a.2,keptImage h headers out a.1 bytes⟩

end Kernel.Proofs.Direct.NetRun.Loader
