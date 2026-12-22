import Kernel.Proofs.ScheduleRunChange
import Kernel.Proofs.ScheduleRunNextIret

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.Schedule
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Proofs.Direct.Schedule
open Kernel.Proofs.Direct.Schedule.UserReturn
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 330000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k l : Nat}
  {a b c : PlatformState} {i : Fin 16} {ip sp v : Addr} {o : StepObs}

def FreshStep (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  fun k b c o => KernelChecked w e sig k b c o ∨ IretCheck w e sig k b c o

theorem FreshStep.checked (s : FreshStep w e sig k b c o) : CheckedReturn w e sig k b c o :=
  s.elim Or.inl IretCheck.checked

def FreshVisit (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (i : Fin 16)
    (ip sp : Addr) (k : Nat) (b : PlatformState) (l : Nat) (c : PlatformState) : Prop :=
  ∃ j a y z, Span e sig (KernelChecked w e sig) k b j a ∧ Selected w e i a ∧
    Restored i 0x2070b2 (view b) y ∧ Popped (flagsRam y.ram) z ∧ Matches z (view a) ∧
    Span e sig (IretCheck w e sig) j a l c ∧ UserEntry w i z ip sp a c ∧ c.cpu.GPR[0] = 0

theorem FreshVisit.ready (h : FreshVisit w e sig i ip sp k b l c) :
    UserRun.Ready i c ∧ c.cpu.RIP = ip ∧ c.cpu.GPR[4] = sp ∧ c.cpu.GPR[0] = 0 := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,out,zero⟩ := h
  exact ⟨out.ready,out.entered.pc,out.entered.rsp,zero⟩

theorem Changed.fresh (h : Changed w e i v b a) (env : EnvValid c6iMetalLayout e)
    (ctx : RoleLoader.Context b.cpu.external (successor i) ip sp)
    (ipLow : ip.toNat < 2^47) (spLow : sp.toNat < 2^47) :
    Resume.PlanCost e sig (FreshStep w e sig) 157 k a
      (FreshVisit w e sig (successor i) ip sp k a) := by
  have r := h.atRestore
  have start := fresh_plan (k := k) (sig := sig) env h.selected r.pc r.saved.off r.saved.tf
    r.sp h.outer (h.context ctx) ipLow spLow
  refine (start.history.map (Q := FreshStep w e sig) (fun _ _ _ _ _ s => .inl s)).bind (m := 1) ?_
  rintro j x ⟨path,_,sel,_,data,z,⟨y,rest,pop,stack,zero⟩,mt⟩
  have ordinary : UserAccess.OrdinaryData x.cpu :=
    h.ordinary.transfer data.ds data.es data.fs data.gs
  have final := enter_selected (k := j) (sig := sig) env sel ordinary pop mt stack ipLow
  apply (final.history.map (Q := FreshStep w e sig) (fun _ _ _ _ _ s => .inr s)).weaken
  rintro _ _ ⟨tail,_,out⟩
  exact ⟨j,x,y,z,path,sel,rest,pop,mt,tail,out,out.entered.rax.trans zero⟩

end Kernel.Proofs.Direct.SlotModel.Schedule
