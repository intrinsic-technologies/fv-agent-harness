import Kernel.Proofs.HighCopyIngressNetRxEntry
import Kernel.Proofs.HighCopyIngressNetRxPoll

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.NetRow
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.SlotModel.SysTransition
open Kernel.Proofs.Direct.SlotModel.DwordCompare (NetCall RxReady rxStack)
open Kernel.Proofs.Direct.SlotModel.NetRun.Rx (ToPoll again)
open RunService (Active GuardedCpu Reading phaseHit)
open Assembly.Slice (StrongTick)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c d : PlatformState} {i j k l n h : Nat} {ip : Addr} {x y z u : View}

abbrev RxOrdinary (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) :=
  Registry.PC.Avoid.Step Registry.PC.Journal.kept w e sig

theorem rxOrdinarySelected (sel : SlotModel.Selected w e 0 a)
    (path : Span e sig (RxOrdinary w e sig) i a j c)
    (rd : Ready w e c) (kd : KernelState c) (kp : Kept a c) (dk : DataKept a c)
    (mt : Matches x (view a)) (mz : Matches z (view c)) (fr : Frame BootPT.area x.ram z.ram) :
    SlotModel.Selected w e 0 c := by
  have pt : Frame BootPT.area a.cpu.external c.cpu.external := by
    intro p hp
    have input := Direct.Inputs.tables hp
    exact (mz.mem p input).trans ((fr p hp).trans (mt.mem p input).symm)
  exact ⟨rd,kd,sel.system.transfer kp.regs,rd.image sel.image pt,kp.root.trans sel.root,
    KernelChecked.memory (path.map fun _ _ _ _ _ s => s.1.kernel) sel.ready rd kp sel.memory,
    by rw [dk.debugctl]; exact sel.off⟩

theorem rxOrdinaryGuarded (hw : valid w) (path : Span e sig (RxOrdinary w e sig) i a j c) :
    Span e sig (GuardedCpu w e sig) i a j c :=
  path.map fun _ _ _ _ _ s => .kernel hw s.1.kernel s.1.safe

structure RxProbe (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (h : Nat) (x : View) (i : Nat) (a : PlatformState)
    (j : Nat) (d : PlatformState) : Prop where
  selected : SlotModel.Selected w e 0 d
  kept : Kept a d
  data : DataKept a d
  path : Span e sig (GuardedCpu w e sig) i a j d
  route : ∃ k c y z, Span e sig (RxOrdinary w e sig) i a k c ∧ RxReady x y ∧
    ToPoll h y z ∧ Matches z (view c) ∧ Active e sig b h [] k c ∧
    Span e sig (RxPassive w e sig b) k c j d ∧ RxPolled w e sig h k c j d

end Kernel.Proofs.Direct.SlotModel.NetRow
