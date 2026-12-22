import Kernel.Proofs.VisitTxSendPrefix
import Kernel.Proofs.AssemblyServiceRows
import Kernel.Proofs.RunServiceManaged

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Direct.NetRun.DenialVisit (PhysicalEntry ServiceVisits)
open Direct.SlotModel.SysTransition (IssuedCall)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b : PlatformState} {j n : Nat} {ip : Addr}

def Issuing (e : PlatformEnv) (sig : SignalSchedule) (b : PlatformState)
    (k : Nat) (x : PlatformState) : Prop :=
  ¬ Tx.nicOffline KernelLinkMap.pinned x → ∃ p h,
    Direct.EgressRun.Ranked e sig b p k x ∧ RunService.Managed e sig b h k x

theorem Issuing.issued (start : Issuing e sig b j (traceWith e sig b j))
    (ent : PhysicalEntry ServiceVisits w e sig b j 0)
    (call : IssuedCall w e sig b j 0 n ip) :
    CallCut e sig b (j+1) (traceWith e sig b (j+1)) := by
  intro up
  obtain ⟨p,h,rank,managed⟩ := start (rxCallOnline call up)
  obtain ⟨t,ret,eq⟩ := ent.tr.retirement
  have next := congrArg Prod.fst eq
  change traceWith e sig b (j+1) = (complete e (raiseSignal (sig j) (traceWith e sig b j)) t).1 at next
  have bar := ent.backedVisit.backing.bar
  rw [next] at bar ⊢
  have post := managed.retire ent.here.boot ret
  exact ⟨p,h,(rank.user ent.here.boot managed.toBetween ret).1,
    post.toResident,post.markers,bar,post.registered⟩

end Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx
