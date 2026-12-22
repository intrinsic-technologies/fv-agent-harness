import Kernel.Proofs.RunNmiReturn

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunNmi
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions DescriptorRead InterruptFrame Schedule
open scoped X86.Machine.Hardware X86.Runtime.Syntax Kernel.Proofs.Direct.Schedule.SlotMem
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 750000

variable {s t : BusCpu} {b : X86.State Ram}

omit [Kernel.Proofs.NetworkConfig] in
theorem Restore.pop (h : Restore b s) : Restore b (Nmi.popState s) := by
  have unblocked : Restore b (Nmi.unblocked s) :=
    ⟨Nmi.table_unblock h.tables,h.saved,h.flags,h.vm,h.vmx,h.cs,h.can,h.sp⟩
  have read (t : BusCpu) (r : Restore b t) : Restore b (dataAccess t "load") :=
    ⟨r.tables.after_load,r.saved,r.flags,r.vm,r.vmx,r.cs,r.can,r.sp⟩
  exact read _ (read _ (read _ unblocked))

omit [Kernel.Proofs.NetworkConfig] in
theorem topSS (s : BusCpu) : (top s).SS = s.SS := by
  have d (t : BusCpu) : (dataAccess t "load").SS = t.SS := rfl
  unfold top Nmi.popState
  simp only [afterReads,d]
  rfl

omit [Kernel.Proofs.NetworkConfig] in
theorem Segments.top (d : Segments s) : Segments (RunNmi.top s) := by
  have read (t : BusCpu) (r : Segments t) : Segments (dataAccess t "load") :=
    ⟨r.ds,r.es,r.fs,r.gs,r.fsBase,r.gsBase⟩
  have pre : Segments (Nmi.unblocked (Nmi.prepareReturn s)) :=
    ⟨d.ds,d.es,d.fs,d.gs,d.fsBase,d.gsBase⟩
  exact read _ (read _ (read _ pre))

variable [inst : Bindings]

theorem HandlerInput.core (h : HandlerInput inst b s) : SlotCore inst (top s) :=
  popCore ((show SlotCore inst s from h.armed.model).transfer_eq rfl rfl)

omit [Kernel.Proofs.NetworkConfig] in
theorem tailRead (hc : SlotCore inst s) (r : Restore b s)
    (o : InterruptBuffer.Ordered inst) (cs : Segment) :
    (Emulate_Buffered_Stack_Return_Target_Pair .IRET_Stack 64 s.SS 0x1208ff0 cs b.RIP).run
      (afterLinear s) =
      (.ok (regRsp b,b.SS.selector,(0x1209000 : Addr)),afterReads (afterLinear s) 2) := by
  have h : SlotCore inst (afterLinear s) := hc.transfer_eq rfl rfl
  exact Buffer.tail_target (s := afterLinear s) r.saved h o cs b.RIP

theorem Returning.step (h : Returning inst b s) :
    X86.Machine.step s = some (.next (leave b s)) := by
  have m := h.core
  have r : Restore b (top s) := h.restore.prepare.pop
  have tail := tailRead m r h.ordered kcs
  rw [h.ss] at tail
  refine h.retire rfl h.armed.ready.repeatClear kcs_flat h.armed.cpu.efer.lma ?_
  rw [h.cs,← kernel_eq h.restore]
  exact iretKernel (accessCore m) m.priv r.tables (by rw [r.cs]; rfl)
    m.stack (by rw [topSS]; exact h.load) r.can tail

theorem ReturningUser.step (h : ReturningUser inst b s) :
    X86.Machine.step s = some (.next (leaveUser b s)) := by
  have m := h.core
  have r : Restore b (top s) := h.restore.prepare.pop
  have tail := tailRead m r h.ordered ucs
  rw [h.ss] at tail
  refine h.retire rfl h.armed.ready.repeatClear ucs_flat h.armed.cpu.efer.lma ?_
  rw [h.cs,← user_eq h.restore]
  exact iretUser (accessCore m) m.priv r.tables (by rw [r.cs]; rfl)
    m.stack (by rw [topSS]; exact h.load) h.segments.top r.can tail

theorem ReturningNull.step (h : ReturningNull inst b s) :
    X86.Machine.step s = some (.next (leaveNull b s)) := by
  have m := h.core
  have r : Restore b (top s) := h.restore.prepare.pop
  have tail := tailRead m r h.ordered kcs
  rw [h.ss] at tail
  refine h.retire rfl h.armed.ready.repeatClear kcs_flat h.armed.cpu.efer.lma ?_
  rw [h.cs,← null_eq h.restore]
  exact iretNull (accessCore m) m.priv r.tables (by rw [r.cs]; rfl) m.stack r.can tail

end Kernel.Proofs.Direct.RunNmi
