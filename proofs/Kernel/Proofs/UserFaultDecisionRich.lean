import Kernel.Proofs.UserFaultDecisionAdapters
import Kernel.Proofs.RunGuardRecurringOrphan
import Kernel.Proofs.FsSyscallReleaseSpan
import Kernel.Proofs.PrepCleanupOrphan
import Kernel.Proofs.RunGuardRecurringScheduler
import Kernel.Proofs.UserFaultRolesTrapScan
import Kernel.Proofs.AssemblySliceFaultDecision

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Assembly (Here)
open Assembly.Slice (LaterUser CheckedTick Costed)
open SlotModel
open SlotModel.ProcessRun (releaseCost releasedRam)
open SlotModel.FaultDispatch (Resources AtOrphan CleanupStep cleanupCost)
open SlotModel.FsRecovery.Close (ReleaseP UsedAt Retains)
open UserFault (Hardware)
open UserMap (cr3Addr)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 340000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y d : PlatformState} {k l : Nat} {i : Fin 16} {v : Int} {hv : Hardware v}

abbrev ReleaseTick (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (d : PlatformState)
    (i : Fin 16) : Check :=
  SlotModel.FaultDispatch.AvoidTrap.Step (ReleaseP (UsedAt (releasedRam (view d) i 0x123ff00))) w e sig

open SlotModel.FaultDispatch (dispatchCheckedTick ProtectedFiles)
open SlotModel.Schedule (scanFirst)
open SlotModel.FaultDispatch.RolesCut (TrapScanStep)

open SlotModel.FaultDispatch (IdleControl)
open SlotModel.Schedule (stateWord)

open SlotModel.FaultDispatch.RolesCut (RoleTick framed_cut through ticks_append trapScan_tick)
open Kernel.Proofs.Direct.ProcessRun (Roles RoleBytes)

theorem ReleaseTick.roles {j : Nat} {a c : PlatformState} {o : StepObs}
    (h : ReleaseTick w e sig d i j a c o) :
    Frame RoleBytes a.cpu.external c.cpu.external ∧ Registry.PC.skip a :=
  ⟨h.1.2.1.mono fun _ hp => .inl hp,h.2⟩

theorem cleanTick_roles {j : Nat} {a c : PlatformState} {o : StepObs}
    (h : SlotModel.FaultDispatch.PrepCleanup.Tick w e sig j a c o) :
    Frame RoleBytes a.cpu.external c.cpu.external ∧ Registry.PC.skip a :=
  ⟨h.frame.mono fun _ hp => .inl hp,h.kept.skip⟩

theorem protectedFiles_roles {j : Nat} {a c : PlatformState} {o : StepObs}
    (h : ProtectedFiles w e sig j a c o) :
    Frame RoleBytes a.cpu.external c.cpu.external ∧ Registry.PC.skip a :=
  ⟨h.1.1.1.2.2.mono fun _ hp => .inl (.inr hp),h.1.2⟩

theorem richRolesTail {l j r n t l₅ m : Nat} {c a u z a₅ f : PlatformState}
    (state : traceWith e sig b l = d) (cov : CoveredPrefix e sig b l)
    (rel : Span e sig (ReleaseTick w e sig d i) l d j c)
    (cl : Span e sig (SlotModel.FaultDispatch.PrepCleanup.Tick w e sig) j c r a)
    (sc : Span e sig (TrapScanStep w e sig) r a n u)
    (tl : Span e sig (ProtectedFiles w e sig) n u t z)
    (rd : Span e sig (IdleControl w e sig) t z l₅ a₅)
    (ex : Span e sig (IdleControl w e sig) l₅ a₅ m f)
    (roles : Roles (traceWith e sig b) l) : Roles (traceWith e sig b) m := by
  obtain ⟨c1,s1,_⟩ := rel.traced state cov
  obtain ⟨c2,s2,_⟩ := cl.traced s1 c1
  obtain ⟨c3,s3,_⟩ := sc.traced s2 c2
  obtain ⟨c4,s4,_⟩ := tl.traced s3 c3
  obtain ⟨c5,s5,_⟩ := rd.traced s4 c4
  have q1 := framed_cut (b := b) rel state cov fun h => ReleaseTick.roles h
  have q2 := framed_cut (b := b) cl s1 c1 fun h => cleanTick_roles h
  have q3 : ∀ q, r ≤ q → q < n → RoleTick (traceWith e sig b) q := fun q lo hi =>
    fun rr => trapScan_tick (s := traceWith e sig b) ((sc.traced s2 c2).2.2 q lo hi) rr
  have q4 := framed_cut (b := b) tl s3 c3 fun h => protectedFiles_roles h
  have q5 := framed_cut (b := b) rd s4 c4 fun h => SlotModel.FaultDispatch.IdleControl.roles h
  have q6 := framed_cut (b := b) ex s5 c5 fun h => SlotModel.FaultDispatch.IdleControl.roles h
  have all := ticks_append (ticks_append (ticks_append (ticks_append (ticks_append
    (fun q lo hi => (q1 q lo hi).1) (fun q lo hi => (q2 q lo hi).1)) q3)
    (fun q lo hi => (q4 q lo hi).1)) (fun q lo hi => (q5 q lo hi).1)) (fun q lo hi => (q6 q lo hi).1)
  have le : l ≤ m := by
    have := SlotModel.FaultDispatch.RolesCut.span_le rel
    have := SlotModel.FaultDispatch.RolesCut.span_le cl
    have := SlotModel.FaultDispatch.RolesCut.span_le sc
    have := SlotModel.FaultDispatch.RolesCut.span_le tl
    have := SlotModel.FaultDispatch.RolesCut.span_le rd
    have := SlotModel.FaultDispatch.RolesCut.span_le ex
    omega
  exact through le all roles

end Kernel.Proofs.Direct.RunGuardCold
