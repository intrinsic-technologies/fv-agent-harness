import Kernel.Proofs.ScheduleRunIretReady
import Kernel.Proofs.SysTransitionLanding
import Kernel.Proofs.SlotModelSelected
import Kernel.Proofs.RegistryActive

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.Schedule
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Proofs.Direct.Schedule (stackTF)
open Kernel.Proofs.Direct.Schedule.UserReturn (UserStack)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k : Nat}
  {b : PlatformState} {x y z : View} {i : Fin 16} {ip sp : Addr}

omit [Kernel.Proofs.NetworkConfig] in
theorem resume_iret (pc : x.pc = 0x2070b2) (mode : x.regs[0] ≠ 0) :
    Cert 4 x (Direct.Schedule.Routed x 0x20715c) := by
  refine (SysTransition.to_exit pc).bind (m := 3) ?_
  rintro a rfl
  have jump := trap_exit (x := {x with pc := 0x2070b7}) rfl
  rw [ite_eq_right mode] at jump
  exact jump.weaken fun _ h => ⟨h.pc,h.regs,h.ram⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem Restored.new_role (r : Restored i 0x2070b2 x y) (mode : y.regs[0] ≠ 0)
    (ok : ValidFrame y.ram) : Cert 35 y (Popped (flagsRam y.ram)) := by
  refine (resume_iret r.pc mode).bind (m := 31) fun a h => ?_
  have tf : a.regs[7] = 0x123ff50 := by rw [h.regs]; simp [View.put,r.sp,stackTF]
  have back := prepare_iret h.pc tf (by rw [h.ram]; exact ok)
  rw [h.ram] at back
  exact back

def FreshFrame (i : Fin 16) (ip sp : Addr) (x z : View) : Prop :=
  ∃ y, Restored i 0x2070b2 x y ∧ Popped (flagsRam y.ram) z ∧
    UserStack z.ram ip sp (Direct.SysTransition.sanitize 2) ∧ z.regs[0] = 0

omit [Kernel.Proofs.NetworkConfig] in
theorem fresh_return (pc : x.pc = 0x201fc1) (r12 : x.regs[12] = stride i)
    (tf : x.regs[3] = stackTF) (rsp : x.regs[4] = 0x123ff20)
    (rd : memLoad x.ram 0x123ff48 64 = 0x2070b2) (ctx : RoleLoader.Context x.ram i ip sp)
    (ipLow : ip.toNat < 2^47) (spLow : sp.toNat < 2^47) :
    Cert 156 x (FreshFrame i ip sp x) := by
  refine (schedule_return pc r12 tf rsp rd (by decide)).bind (m := 35) fun y r => ?_
  obtain ⟨ok,entry,rsp',fl⟩ := r.initial ctx ipLow spLow
  refine (r.new_role (by rw [(r.loaded ctx).1]; decide) ok).weaken fun z p => ?_
  refine ⟨y,r,p,?_,?_⟩
  · have stack := r.stack ok
    rw [entry,rsp',fl,← p.ram] at stack
    exact stack
  · rw [r.pop_rax p]
    exact ctx.words 14 (by decide)

omit [Kernel.Proofs.NetworkConfig] in
theorem FreshFrame.tables (h : FreshFrame i ip sp x z) : Frame BootPT.area x.ram z.ram := by
  obtain ⟨_,r,p,_⟩ := h
  exact (Registry.scheduler_return r p).mono fun _ hp => .inl hp

theorem fresh_plan (env : EnvValid c6iMetalLayout e) (sel : Selected w e i b)
    (pc : b.cpu.RIP = 0x201fc1) (r12 : b.cpu.GPR[12] = stride i)
    (tf : b.cpu.GPR[3] = stackTF) (rsp : b.cpu.GPR[4] = 0x123ff20)
    (rd : memLoad b.cpu.external 0x123ff48 64 = 0x2070b2)
    (ctx : RoleLoader.Context b.cpu.external i ip sp)
    (ipLow : ip.toNat < 2^47) (spLow : sp.toNat < 2^47) :
    Resume.PlanCost e sig (KernelChecked w e sig) 156 k b (fun _ c =>
      Selected w e i c ∧ Kept b c ∧ DataKept b c ∧
      ∃ z, FreshFrame i ip sp (view b) z ∧ Matches z (view c)) :=
  sel.follow env (fresh_return (x := view b) pc r12 tf rsp rd ctx ipLow spLow)
    (.refl _) fun _ h => h.tables

end Kernel.Proofs.Direct.SlotModel.Schedule
