import Kernel.Proofs.SysTransitionRefusal
import Kernel.Proofs.SysTransitionResume

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Proofs.Direct.ProcessRun
open Kernel.Proofs.Direct.Schedule (procTF procTF_nat OutsideTF)
open Kernel.Proofs.Direct.SlotModel.Schedule (modeAddr mode_nat mode_inside)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {s : TraceStates}
  {k j n : Nat} {b c d : PlatformState} {i : Fin 16} {ip r ret : Addr} {x : View}

theorem ScheduledAnswer.roles (p : ScheduledAnswer w e s j i r d) :
    Frame RoleBytes (s j).cpu.external d.cpu.external :=
  p.answer.guards.mono fun _ hp => .inr hp

theorem ScheduledAnswer.pid (p : ScheduledAnswer w e s j i r d) (u : Fin 16) :
    field d u lm.procPidOff = field (s j) u lm.procPidOff :=
  role_eq p.roles u (by decide) (by decide)

theorem ScheduledAnswer.state (p : ScheduledAnswer w e s j i r d) (u : Fin 16) :
    field d u lm.procStateOff = field (s j) u lm.procStateOff :=
  role_eq p.roles u (by decide) (by decide)

structure Queued (w : InitialWorld) (e : PlatformEnv) (s : TraceStates)
    (j : Nat) (i : Fin 16) (r : Addr) (d : PlatformState) : Prop
    extends ScheduledAnswer w e s j i r d where
  frame : Frame (fun p => Inputs p ∧ OutsideCall i p) (s j).cpu.external d.cpu.external
  runnable : field d i lm.procStateOff = 1
  current : ramReadU32 d.cpu.external lm.currentSlotAddr = i.val.toUInt32

theorem Queued.mode (p : Queued w e s j i r d) (u : Fin 16) :
    memLoad d.cpu.external (modeAddr u) 32 = memLoad (s j).cpu.external (modeAddr u) 32 := by
  apply p.frame.load
  have rd := mode_inside u
  refine ⟨rd.1,rd.2.1,?_⟩
  intro a lo hi
  refine ⟨(rd.2.2 a lo hi).input,?_⟩
  unfold OutsideCall OutsideTF Window
  rw [procTF_nat]
  rw [mode_nat] at lo hi
  by_cases same : u.val = i.val <;> omega

theorem FastResult.copied (p : FastResult w b i ret x c) (hw : valid w) :
    ∃ y, Schedule.Restored i ret x y ∧ Frame Inputs y.ram c.cpu.external := by
  obtain ⟨_,_,reload,mt,q⟩ := p.last
  obtain ⟨y,rest,done⟩ := reload.copied
  refine ⟨y,rest,?_⟩
  rw [← done.ram]
  exact mt.mem.trans (q.frame.mono fun _ hp => Inputs.stable hw hp)

theorem FastResult.reset (p : FastResult w b i ret x c) (hw : valid w) :
    memLoad c.cpu.external (modeAddr i) 32 = 0 := by
  obtain ⟨y,rest,fr⟩ := p.copied hw
  exact (fr.load (n := 32) ((mode_inside i).mono fun _ hp => hp.input)).trans rest.reset

end Kernel.Proofs.Direct.SlotModel.SysTransition
