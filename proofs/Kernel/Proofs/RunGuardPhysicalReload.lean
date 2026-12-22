import Kernel.Proofs.AssemblyLeafRule
import Kernel.Proofs.RunGuardPhysicalArrival
import Kernel.Proofs.UserFaultSurvivorSaved

namespace Kernel.Proofs.Registry.PC.PhysicalJournal
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees
open Direct Direct.NetRun.DenialVisit
open Direct.LoaderBoundary (Avoids)
open Direct.Schedule (stackTF cell)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

theorem mode (i : Fin 16) (v : BitVec 32) :
    Avoids (Widen Journal.kept) (Write.store (SlotModel.Schedule.modeAddr i) v).journal := by
  have lo := SlotModel.Schedule.mode_nat i
  apply widenStore (Journal.mode i v) (by omega)
  intro p hp hit
  unfold Window at hp
  rcases hit with (u | ⟨j,h⟩) | pid | (c | d) | budget | admin
  · unfold Window at u
    omega
  · unfold Window at h
    by_cases eq : i.val = j.val <;> omega
  · unfold Window at pid
    omega
  · unfold Window at c
    omega
  · unfold Window at d
    omega
  · unfold NetRun.BudgetBytes Window at budget
    omega
  · unfold Window at admin
    omega

theorem stackWord {k : Nat} (hk : k < 22) (v : Addr) :
    Avoids (Widen Journal.kept) (Write.store (cell stackTF k) v).journal := by
  have a : (cell stackTF k).toNat = 0x123ff50 + 8*k :=
    addr_sum stackTF (8*k) (by change 0x123ff50 + 8*k < 2^64; omega)
  exact above (by omega) (by omega)

leaf_journal SlotModel.SysTransition.FastSelection.reload
leaf_journal SlotModel.SysTransition.bad_sysret
leaf_journal SlotModel.Schedule.fresh_return
leaf_journal SlotModel.Schedule.restart_return
leaf_journal SlotModel.SysTransition.FaultSelection.reload
leaf_journal SlotModel.Schedule.fault_fresh_return
leaf_replay Kernel.Proofs.Registry.PC.Journal keeping Kernel.Proofs.Registry.PC.Journal.kept for badSelection

end Kernel.Proofs.Registry.PC.PhysicalJournal

namespace Kernel.Proofs.Direct.RunGuardCold
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions
open Assembly.Slice (UserResources)
open SlotModel.SysTransition (CanResume badExitCost procWord)
open Schedule (Logged)
open NetRun.DenialVisit (PassiveBytes)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k : Nat}
  {b x : PlatformState} {ret ip sp : Addr} {i : Fin 16}

theorem ReturnLog.ofOther {n : Nat} {a : View} {Q : View → Prop}
    (h : Registry.PC.PhysicalJournal.Cert n a Q) :
    LoaderBoundary.AvoidCert (ReturnLog.Bytes PassiveBytes) ScanLog.Mark n a Q := by
  induction h with
  | done ok => exact .done ok
  | issue site pc guard safe _ ih => exact .issue ⟨site.1,site.2⟩ pc guard safe ih

variable [Kernel.Proofs.NetworkConfig]

theorem AnswerRestore.invalidTrace (p : AnswerRestore w e sig b i ret k x)
    (resources : UserResources w x) (bad : ¬ CanResume i x.cpu.external) :
    Resume.PlanCost e sig (ScanLog.KernelTick (ReturnLog.Bytes PassiveBytes) w e sig)
      150 k x (fun l y => Span e sig (Logged e sig (SlotModel.KernelChecked w e sig)) k x l y ∧
        RejectedExit w e sig b i ret k x l y) := by
  have cert := Registry.PC.PhysicalJournal.badSelection p.start p.owner.current bad
  have count : badExitCost i (view x).ram = 150 := p.reply.rejectCost
  rw [count] at cert
  exact ReturnLog.invalidArrival p resources (fun _ hp => hp.input) (ReturnLog.ofOther cert)

end Kernel.Proofs.Direct.RunGuardCold
