import Kernel.Proofs.ProcessFileBytesNetPool
import Kernel.Proofs.ProcessOutsideFork
import Kernel.Proofs.FamilyForkLocalRow

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFileBytes.Fork
open Kernel.Proofs.KernelObjects.Ramfs (inodeAddr_toNat)
open SlotModel.ProcessRun.Family (ForkRunL SuccessTameTick)
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits)
open SlotModel.SysTransition (IssuedCall)
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 950000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b f a d : PlatformState} {i c : Fin 16} {j k n l : Nat} {ip : Addr} {o : StepObs}

theorem successPool (hw : valid w) (tick : SuccessTameTick w e sig b i c n k a d o) :
    Net.PoolFrame a d := by
  refine Net.securePool hw tick.secure ?_
  intro p hp _ write
  have bound := Nat.le_trans (c6iMetalLayout_slotBounds c).1 write.1
  have hi : p.toNat < 47 * 2^30 := hp.2
  omega

theorem runPool (hw : valid w) (tick : ForkRunL w e sig b i k a d o) :
    Net.PoolFrame a d := by
  rcases tick with (pre | leaf) | (leaf | save) | ⟨child,_,_,copy⟩
  · exact Net.prefixPool hw pre
  · exact Net.kernelPool hw leaf.1.1.kernel
  · exact Net.kernelPool hw leaf.1.1.kernel
  · refine save.1.1.2.2.1.mono ?_
    intro q hp
    refine ⟨(ProcessFiles.poolOutside hw hp).1,?_⟩
    intro hit
    have := SlotModel.SysTransition.region_nat i hit
    have lo : 0x100000000 ≤ q.toNat := hp.1
    omega
  exact successPool hw (copy.chosen hw 0)

def Tick : Check := fun _ a d _ =>
  a.cpu.CPL = 0 ∧ ∀ u, Frame (Region u) a.cpu.external d.cpu.external

omit [Kernel.Proofs.NetworkConfig] in
theorem combine (edge : Edge e sig k a d o) (test : ProcessOutside.Fork.test e sig k a)
    (pool : Net.PoolFrame a d) (priv : a.cpu.CPL = 0) : Tick k a d o := by
  refine ⟨priv,?_⟩
  intro u p hp
  rcases hp with head | page | data
  · apply test _ _ edge
    refine ⟨u.val,u.isLt,?_⟩
    rw [inodeAddr_toNat u.isLt]
    unfold Window at head
    omega
  · apply test _ _ edge
    refine ⟨u.val,u.isLt,?_⟩
    rw [inodeAddr_toNat u.isLt]
    unfold Window at page
    omega
  exact pool p data

end Kernel.Proofs.Direct.ProcessFileBytes.Fork
