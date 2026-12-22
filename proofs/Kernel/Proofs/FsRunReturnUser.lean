import Kernel.Proofs.FsRunRestore
import Kernel.Proofs.ScheduleRunCurrent
import Kernel.Proofs.FsRunAssembly
import Kernel.Proofs.FsRecoverySliceFrames

namespace Kernel.Proofs.Direct.FsRun
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {I : Invariant} {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b c d z : PlatformState} {j k : Nat} {i : Fin 16} {o r : StepObs}
  {ip sp : Addr} {owner : Owners}

open Kernel.Proofs.KernelObjects.FdPipe
open Kernel.Proofs.Direct.Schedule (OutsideTF stackTF)
open Kernel.Proofs.Direct.Schedule.UserReturn (Entered)
open Kernel.Proofs.Direct.SlotModel.Schedule (Restored Popped flagsRam current OutsideRestore mode_nat)
open Kernel.Proofs.Direct.SlotModel.SysTransition (FastResult GuardBytes current_load same_current slotNum)
variable {a : PlatformState} {x y v : View} {ret f : Addr}

theorem restore_guards (restore : Restored i ret x y) :
    Frame GuardBytes x.ram y.ram := by
  intro p hp
  rcases hp with low | role
  · apply restore.frame
    unfold OutsideRestore OutsideTF Window stackTF
    rw [mode_nat]
    simp only [BitVec.reduceToNat]
    unfold Window at low
    omega
  · exact restore.roles p role

theorem pop_guards (restore : Restored i ret x y) (pop : Popped (flagsRam y.ram) v) :
    Frame GuardBytes x.ram v.ram := by
  rw [pop.ram,flagsRam]
  refine Frame.afterWrite _ _ _ (restore_guards restore) (by decide) ?_
  intro p hp lo _
  change 0x123ffe8 ≤ p.toNat at lo
  rcases hp with h | ⟨j,h⟩ <;> unfold Window at h <;> omega

theorem restored_position (active : current a.cpu.external = (slotNum i).setWidth 32)
    (run : ProcessRun.field a i lm.procStateOff = 1)
    (guards : Frame GuardBytes a.cpu.external c.cpu.external) :
    ProcessRun.field c i lm.procStateOff = 1 ∧
    ramReadU32 c.cpu.external lm.currentSlotAddr = i.val.toUInt32 := by
  have state : ProcessRun.field c i lm.procStateOff = ProcessRun.field a i lm.procStateOff :=
    ProcessRun.role_eq (guards.mono fun _ h => .inr h) i (by decide) (by decide)
  refine ⟨state.trans run,(same_current guards).trans ?_⟩
  rw [current,current_load] at active
  exact UInt32.toBitVec_inj.mp (active.trans
    ((by decide +kernel : ∀ u : Fin 16, (slotNum u).setWidth 32 = u.val.toUInt32.toBitVec) i))

variable [Kernel.Proofs.NetworkConfig]

theorem iret_user (files : FdTables a.cpu.external) (bal : Balanced a.cpu.external)
    (ends : Ends a.cpu.external) (active : current a.cpu.external = (slotNum i).setWidth 32)
    (run : ProcessRun.field a i lm.procStateOff = 1)
    (restore : Restored i ret (view a) y) (pop : Popped (flagsRam y.ram) v)
    (out : Entered i v ip sp c) (cpu : UserRun.AtUser w sig j i c)
    (roles : ProcessRun.Roles (traceWith e sig b) j)
    (channels : Channels (traceWith e sig b) j owner)
    (descriptors : UserRun.TableFrame b c) (dev : Assembly.Device w e sig b j c)
    (fixed : ProcessDescriptors.Fixed Kernel.Proofs.selectedKernel (traceWith e sig b) j) :
    Assembly.User w e sig b j c i := by
  have guards := (pop_guards restore pop).trans (out.frame.mono fun _ => GuardBytes.input)
  have pos := restored_position active run guards
  have fr := (TableBytes.popped restore pop).trans (out.frame.mono fun _ hp => hp.records.input)
  obtain ⟨fd,refs,pipes,_⟩ := file_tables files bal ends fr cpu.conditions.present
  exact ⟨cpu,⟨roles,⟨owner,channels⟩,fd,refs,pipes,descriptors,cpu.ready.memory,dev,fixed⟩,pos.1,pos.2⟩

theorem sysret_guards (hw : valid w) (out : FastResult w a i ret x c) :
    Frame GuardBytes x.ram c.cpu.external := by
  obtain ⟨_,restore,fr⟩ := out.copied hw
  exact (restore_guards restore).trans (fr.mono fun _ => GuardBytes.input)

theorem sysret_user (files : FdTables a.cpu.external) (bal : Balanced a.cpu.external)
    (ends : Ends a.cpu.external) (active : current a.cpu.external = (slotNum i).setWidth 32)
    (run : ProcessRun.field a i lm.procStateOff = 1)
    (hw : valid w) (out : FastResult w a i ret (view a) c) (cpu : UserRun.AtUser w sig j i c)
    (roles : ProcessRun.Roles (traceWith e sig b) j)
    (channels : Channels (traceWith e sig b) j owner)
    (descriptors : UserRun.TableFrame b c) (dev : Assembly.Device w e sig b j c)
    (fixed : ProcessDescriptors.Fixed Kernel.Proofs.selectedKernel (traceWith e sig b) j) :
    Assembly.User w e sig b j c i := by
  have pos := restored_position (a := a) (c := c) active run (sysret_guards hw out)
  have fd := resume_files (x := view a) files bal ends hw out
  exact ⟨cpu,⟨roles,⟨owner,channels⟩,fd.1,fd.2.1,fd.2.2.1,descriptors,cpu.ready.memory,dev,fixed⟩,
    pos.1,pos.2⟩

end Kernel.Proofs.Direct.FsRun
