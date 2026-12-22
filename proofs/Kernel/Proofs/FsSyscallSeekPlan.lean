import Kernel.Proofs.FsSyscallSeekRoute
import Kernel.Proofs.FsSyscallCloseAnswer

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.SysSeek
open X86 X86.Machine X86Proofs X86Proofs.Refine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Guarantees.Transport
open Kernel.Proofs.KernelObjects.FdPipe Kernel.Proofs.KernelObjects.Ramfs
open Kernel.Proofs.Direct.FsRun (RuntimeTables Records)
open Kernel.Proofs.Direct.SlotModel.SysTransition (AtDispatchEntry Fresh AtSchedule raxCell
  IssuedCall PidStep)
open Kernel.Proofs.Direct.SlotModel.FsRecovery.Close (ReleaseAll)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c d : PlatformState} {i : Fin 16} {ip : Addr} {j k l n t : Nat} {o : StepObs}
  {u x y : View}

def SeekTick (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  fun t a c o => PidStep w e sig t a c o ∨ SysTransition.History.Step w e sig t a c o ∨
    Kernel.Proofs.Registry.PC.Avoid.Step ReleaseAll w e sig t a c o

theorem seek_tables (fresh : Fresh i u y) (hd : SysTransition.Handler y 6 0x200cae x)
    (rt : RuntimeTables w u.ram) (rd : Ready w e c) (mt : Matches x (view c)) :
    RuntimeTables w x.ram := by
  have sp := fresh.spAt
  have ram : x.ram = memStore y.ram 0x123ff10 y.regs[5] := by
    rw [hd.mem,SysTransition.pushed,sp]; rfl
  have fr : Frame Records y.ram x.ram := by
    rw [ram]
    intro p hp
    apply (Linked.store_frame y.ram 0x123ff10 y.regs[5] (by decide)).outside
    simp only [outside_cons,outside_nil,BitVec.reduceToNat]
    unfold Records at hp
    omega
  have ry : RuntimeTables w y.ram := by
    apply rt.fields (fresh.frame.mono fun _ hp => FsRecovery.SysClose.tables_outside hp i)
    intro p lo hi _
    have hr : Records p := ⟨by omega,by omega⟩
    have inp : Inputs p := Records.input hr
    rw [← fr p hr,← mt.mem p inp]
    exact rd.present p inp
  exact ry.frame fr

structure SeekRun (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (j : Nat) (i : Fin 16) (ip : Addr) (k : Nat) (a : PlatformState)
    (l : Nat) (d : PlatformState) : Prop where
  entry : AtDispatchEntry w e sig b j i ip k a
  route : ∃ m c x, Span e sig (SysTransition.History.Step w e sig) k a m c ∧
    Span e sig (Kernel.Proofs.Registry.PC.Avoid.Step ReleaseAll w e sig) m c l d ∧
    Entry i (view a) x ∧ Matches x (view c) ∧ RuntimeTables w x.ram ∧
    SlotModel.Selected w e i c ∧ Kept a c ∧ DataKept a c ∧
    Ready w e d ∧ KernelState d ∧ Kept c d ∧ DataKept c d ∧
    Finished i (view a) (choose x.ram i x.regs[6] x.regs[2] x.regs[1]) (view d)

end Kernel.Proofs.Direct.SlotModel.SysSeek
