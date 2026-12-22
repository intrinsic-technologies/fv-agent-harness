import Kernel.Proofs.AssemblySliceLayoutVisits
import Kernel.Proofs.RunGuardRecurringSelf

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.BootLayout
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Assembly (Here)
open Assembly.Slice (CheckedTick LaterUser SavedVisit Reentered Completed)
open SlotModel.Schedule (OutsideScan ScanFrame SameSlot skipWord)
open SlotModel.SysTransition (Queued FastResult)
open RunGuardCold (PidPick)
open Schedule (Logged)
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxHeartbeats 320000
set_option maxRecDepth 8192
set_option pp.structureInstances false

structure FromFirst (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b x : PlatformState) : Prop where
  boot : Booted pin w e b
  tables : FsRun.RuntimeTables w x.cpu.external
  origin : ∃ j, Kernel.Proofs.Checked.FirstUser (traceWith e sig b) j ∧
    Frame ExitBytes (traceWith e sig b j).cpu.external x.cpu.external

namespace FromFirst
variable {w : InitialWorld} {e source : PlatformEnv} {sig : SignalSchedule}
  {b start x y z : PlatformState} {k l j t n cost : Nat} {i u v : Fin 16}
  {ip entry sp ret addr r : Addr}

theorem extend (h : FromFirst w e sig b x)
    (rt : FsRun.RuntimeTables w y.cpu.external)
    (fr : Frame ExitBytes x.cpu.external y.cpu.external) : FromFirst w e sig b y := by
  obtain ⟨a,first,kept⟩ := h.origin
  exact ⟨h.boot,rt,a,first,kept.trans fr⟩

theorem scan (h : FromFirst w e sig b x) (out : ScanFrame w e sig l x y) :
    FromFirst w e sig b y := by
  have fr : Frame FsRun.Records x.cpu.external y.cpu.external := by
    apply out.frame.mono
    intro p hp
    have := hp.2
    exact ⟨hp.input,by unfold Window; omega⟩
  exact h.extend (h.tables.frame fr) (fr.mono fun _ hp => hp.records)

theorem directory (h : FromFirst w e sig b x) (i : Fin 16) :
    ∃ k, Kernel.Proofs.Checked.FirstUser (traceWith e sig b) k ∧
      memLoad x.cpu.external (ProcessRun.fieldAddr i 724) 32 =
      memLoad (traceWith e sig b k).cpu.external (ProcessRun.fieldAddr i 724) 32 := by
  obtain ⟨a,first,fr⟩ := h.origin
  exact ⟨a,first,cwd fr i⟩

end FromFirst
end Kernel.Proofs.Direct.BootLayout
