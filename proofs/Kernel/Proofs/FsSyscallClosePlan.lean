import Kernel.Proofs.FsSyscallCloseRoute
import Kernel.Proofs.FsRecoverySysClosePlan

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.FsRecovery.SysClose
open X86 X86.Machine X86Proofs X86Proofs.Refine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Guarantees.Transport
open Kernel.Proofs.Direct.FsRun (RuntimeTables poolWords Records)
open Kernel.Proofs.Direct.SlotModel.SysTransition (AtDispatchEntry Fresh AtSchedule raxCell)
open Kernel.Proofs.KernelObjects.FdPipe Kernel.Proofs.KernelObjects.Ramfs
open Kernel.Proofs.Direct.SlotModel.FsRecovery.Close
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c d : PlatformState} {i : Fin 16} {ip : Addr} {j k l : Nat} {u x y : View}

theorem handler_tables (fresh : Fresh i u y) (hd : SysTransition.Handler y 5 0x200cae x)
    (rt : RuntimeTables w u.ram) (rd : Ready w e c) (mt : Matches x (view c)) :
    RuntimeTables w y.ram := by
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
  apply rt.fields (fresh.frame.mono fun _ hp => tables_outside hp i)
  intro p lo hi _
  have hr : Records p := ⟨by omega,by omega⟩
  have inp : Inputs p := Records.input hr
  rw [← fr p hr,← mt.mem p inp]
  exact rd.present p inp

structure CloseRun (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (j : Nat) (i : Fin 16) (ip : Addr) (k : Nat) (a : PlatformState)
    (l : Nat) (d : PlatformState) : Prop where
  entry : AtDispatchEntry w e sig b j i ip k a
  route : ∃ m c x y, Span e sig (SysTransition.History.Step w e sig) k a m c ∧
    Span e sig (Kernel.Proofs.Registry.PC.Avoid.Step (ReleaseP (UsedAt (closedRam x i))) w e sig)
      m c l d ∧
    Fresh i (view a) y ∧ SysTransition.Handler y 5 0x200cae x ∧ Matches x (view c) ∧
    SlotModel.Selected w e i c ∧ Kept a c ∧ DataKept a c ∧
    Ready w e d ∧ KernelState d ∧ Kept c d ∧ DataKept c d ∧
    ∃ z v, AtSchedule z ∧ RuntimeTables w z.ram ∧ Exit x i 0x123ff18 0x200cae poolWords v ∧
      z.ram = memStore v.ram (raxCell i) (result x i) ∧ Matches z (view d)

end Kernel.Proofs.Direct.SlotModel.FsRecovery.SysClose
