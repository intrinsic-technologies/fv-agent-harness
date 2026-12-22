import Kernel.Proofs.FsSyscallAltered
import Kernel.Proofs.FsSyscallSysClose
import Kernel.Proofs.FsRecoverySysCloseDispatch
import Kernel.Proofs.SlotModelHistoryAssembly
import Kernel.Proofs.SlotModelHistoryPid
import Kernel.Proofs.SlotModelOrdinary
import Kernel.Proofs.SlotModelDispatch
import Kernel.Proofs.FsSyscallCloseLookup

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
set_option autoImplicit false
slot_history Safe.routeClose
slot_history Safe.tail20845e
end Kernel.Proofs.Direct.SlotModel.SysTransition

namespace Kernel.Proofs.Direct.SlotModel.FsRecovery.SysClose
open X86 X86.Machine X86Proofs X86Proofs.Refine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Transport
open Direct.LoaderBoundary (AvoidCert)
open Kernel.Proofs.Direct.FsRun (RuntimeTables poolWords)
open Kernel.Proofs.Direct.SlotModel.SysTransition (Origin Fresh number popped_keep
  AtSchedule raxCell stateCell)
open Kernel.Proofs.KernelObjects.FdPipe Kernel.Proofs.KernelObjects.Ramfs
open Kernel.Proofs.Direct.SlotModel.FsRecovery.Close
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000
set_option pp.structureInstances false

variable {P T : Addr → Prop} {S V : Addr → Form → Prop} {n : Nat} {x y u : View}
  {Q : View → Prop} {s : TraceStates} {j : Nat} {i : Fin 16} {ip : Addr} {U : Fin 4 → Prop}
  {w : InitialWorld}

theorem avoid_sites (h : AvoidCert P S n x Q) (f : ∀ pc op, S pc op → V pc op) :
    AvoidCert P V n x Q := by
  induction h with
  | done p => exact .done p
  | issue site ip g safe _ ih => exact .issue (f _ _ site) ip g safe ih

theorem history_release (h : SysTransition.History.Safe.Proof n x Q) :
    Kernel.Proofs.Registry.PC.Avoid.Cert (ReleaseP U) n x Q := by
  apply avoid_sites (h.mono fun p hp => ?_) fun _ _ site => ⟨⟨site.original,site.mxcsr⟩,site.skip⟩
  rcases FsRecovery.Close.ReleaseP.kept hp with role | files
  · exact .inl (.inl (.inr role))
  · exact .inr files

variable [Kernel.Proofs.NetworkConfig]

theorem routedClose (o : Origin s j i ip x) (nr : regRax (s j).cpu = 5) :
    SysTransition.History.Safe.Proof 183 x (fun u =>
      ∃ y, Fresh i x y ∧ SysTransition.Handler y (regRax (s j).cpu).toNat 0x200cae u) := by
  apply AvoidCert.bind (k := 21) (SysTransition.History.LoaderBoundary.protectedOrigin o)
  intro y f
  have num := (f.user _ o.regs).1.trans nr
  have route : SysTransition.History.Safe.Route 0x2082af 0x20845e (number y) 10 :=
    num.symm ▸ SysTransition.History.Safe.routeClose
  apply AvoidCert.bind (k := 2)
    (SysTransition.History.Safe.select f.toCaller (by rw [num]; decide) route)
  intro z h
  apply (SysTransition.History.Safe.tail20845e h.pc (h.toArgs.toHeld.stack f.toCaller)).weaken
  rintro u ⟨pc,regs,mem,_⟩
  have keep : KeepsRegs [0,1,2,6,8,9] y.regs u.regs := regs ▸ h.toArgs.restored
  have sp := keep 4 (by decide) (by decide)
  have stable (t : Nat) (ht : t < 32) (other : t ∉ [4,5]) : u.regs[t] = z.regs[t] := by
    rw [regs]
    exact popped_keep z t ht other
  refine ⟨y,f,?_,?_,keep,mem.trans h.mem,?_⟩
  · rw [nr]
    exact pc
  · intro low
    refine ⟨keep 7 (by decide) (by decide),(stable 6 (by decide) (by decide)).trans h.toArgs.first,
      (stable 2 (by decide) (by decide)).trans h.toArgs.second,
      (stable 1 (by decide) (by decide)).trans h.toArgs.third,?_,sp,rfl⟩
    intro mm
    change number y = 19 at mm
    exact False.elim ((show (5 : Addr) ≠ 19 by decide) (num.symm.trans mm))
  · rw [sp,mem,h.mem,f.toCaller.returnWord]

def closedRam (x : View) (i : Fin 16) : Ram := output x i 0x123ff18

end Kernel.Proofs.Direct.SlotModel.FsRecovery.SysClose
