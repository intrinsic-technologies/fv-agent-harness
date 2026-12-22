import Kernel.Proofs.FlowCertTransportEarlyHighContextRule

namespace Kernel.Proofs.Direct.NetRun.Early
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 600000

open X86.Machine X86Proofs Kernel.Spec RoleLoader

early_guard_full Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.RoleLoader.Journal.tf_status
early_guard_full Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.RoleLoader.Journal.tf_call
early_guard_full Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.ColdGuard.Fill.run

theorem Local.Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.RoleLoader.Journal.clear_tf
    {i : Fin 16} {x : View} (pc : x.pc = 0x20195e) (ok : x.regs[0] = 0)
    (regs : StackRegs i 0x123fef0 x) (info : memLoad x.ram 0x123ff08 64 = 0x123ff50) :
    DirGuard clearTfCost x (TfCleared i x) := by
  have dest : BudgetSep (tf i) 176 := by
    unfold BudgetSep
    rw [tf_nat]
    have := Cold.procBound i
    omega
  unfold clearTfCost
  refine (Local.Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.RoleLoader.Journal.tf_status
    pc ok regs info).bind ?_
  rintro y ⟨ip,live,arg,ram⟩
  refine (Local.Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.RoleLoader.Journal.tf_call
    ip live arg).bind ?_
  intro t call
  have c : TfCall i x t := ⟨call.pc,call.sp,call.bp,call.bx,
    by rw [← ram]; exact call.entry,call.info,call.dst,call.byte,call.len,
    by rw [← ram]; exact call.mem⟩
  exact (Local.Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.ColdGuard.Fill.run c.caller
    ⟨by decide,by decide⟩ (by unfold BudgetSep; decide)
    (fun _ => (RoleLoader.Journal.proc_off i).sub 512 176 (by decide) (by decide))
    (fun _ => dest)).weaken fun _ out => c.cleared out

kept_context reset_stores

kept_context mode_index

kept_context break_stores

early_guard_full Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.RoleLoader.Journal.reset_copy
early_guard_full Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.RoleLoader.Journal.boot_mode
early_guard_full Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.RoleLoader.Journal.complete_role
early_guard_full Kernel.Proofs.Direct.RoleLoader.Journal.prepare_return
early_guard_full Kernel.Proofs.Direct.RoleLoader.Journal.finish_role_kept
end Kernel.Proofs.Direct.NetRun.Early
