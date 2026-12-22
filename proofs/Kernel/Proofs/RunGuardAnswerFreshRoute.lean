import Kernel.Proofs.RunGuardAnswerArrival
import Kernel.Proofs.RunGuardAnswerJournal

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
theorem restart_iret (pc : x.pc = 0x2071d0) (mode : x.regs[0] ≠ 0) :
    Cert 4 x (Direct.Schedule.Routed x 0x20715c) := by
  refine (SysTransition.exit_jump (.inr pc)).bind (m := 3) ?_
  rintro a rfl
  have jump := trap_exit (x := {x with pc := 0x2070b7}) rfl
  rw [ite_eq_right mode] at jump
  exact jump.weaken fun _ h => ⟨h.pc,h.regs,h.ram⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem Restored.restart_role (r : Restored i 0x2071d0 x y) (mode : y.regs[0] ≠ 0)
    (ok : ValidFrame y.ram) : Cert 35 y (Popped (flagsRam y.ram)) := by
  refine (restart_iret r.pc mode).bind (m := 31) fun a h => ?_
  have tf : a.regs[7] = 0x123ff50 := by rw [h.regs]; simp [View.put,r.sp,stackTF]
  have back := prepare_iret h.pc tf (by rw [h.ram]; exact ok)
  rw [h.ram] at back
  exact back

def RestartFrame (i : Fin 16) (ip sp : Addr) (x z : View) : Prop :=
  ∃ y, Restored i 0x2071d0 x y ∧ Popped (flagsRam y.ram) z ∧
    UserStack z.ram ip sp (Direct.SysTransition.sanitize 2) ∧ z.regs[0] = 0

omit [Kernel.Proofs.NetworkConfig] in
theorem restart_return (pc : x.pc = 0x201fc1) (r12 : x.regs[12] = stride i)
    (tf : x.regs[3] = stackTF) (rsp : x.regs[4] = 0x123ff20)
    (rd : memLoad x.ram 0x123ff48 64 = 0x2071d0) (ctx : RoleLoader.Context x.ram i ip sp)
    (ipLow : ip.toNat < 2^47) (spLow : sp.toNat < 2^47) :
    Cert 156 x (RestartFrame i ip sp x) := by
  refine (schedule_return pc r12 tf rsp rd (by decide)).bind (m := 35) fun y r => ?_
  obtain ⟨ok,entry,rsp',fl⟩ := r.initial ctx ipLow spLow
  refine (r.restart_role (by rw [(r.loaded ctx).1]; decide) ok).weaken fun z p => ?_
  refine ⟨y,r,p,?_,?_⟩
  · have stack := r.stack ok
    rw [entry,rsp',fl,← p.ram] at stack
    exact stack
  · rw [r.pop_rax p]
    exact ctx.words 14 (by decide)

end Kernel.Proofs.Direct.SlotModel.Schedule

namespace Kernel.Proofs.Registry.PC.Journal
open Direct
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
registry_journal SlotModel.Schedule.restart_return
end Kernel.Proofs.Registry.PC.Journal

namespace Kernel.Proofs.Direct.SlotModel.Schedule
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Proofs.Direct.Schedule
open Kernel.Proofs.Direct.ProcessRun (fieldAddr field_nat)
open Kernel.Proofs.Direct.SlotModel.SysTransition (slotNum)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k n : Nat}
  {a b c : PlatformState} {i : Fin 16} {v ip sp pc : Addr} {x y : View} {gs : Bool} {pid : BitVec 32}

open Kernel.Proofs.Direct.Schedule.UserReturn

def RestartVisit (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (i : Fin 16)
    (ip sp : Addr) (k : Nat) (b : PlatformState) (l : Nat) (c : PlatformState) : Prop :=
  ∃ j a y z, Span e sig (KernelChecked w e sig) k b j a ∧ Selected w e i a ∧
    Restored i 0x2071d0 (view b) y ∧ Popped (flagsRam y.ram) z ∧ Matches z (view a) ∧
    Span e sig (IretCheck w e sig) j a l c ∧ UserEntry w i z ip sp a c ∧ c.cpu.GPR[0] = 0

end Kernel.Proofs.Direct.SlotModel.Schedule
