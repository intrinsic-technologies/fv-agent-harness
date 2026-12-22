import Kernel.Proofs.IngressRunSlot
import Kernel.Proofs.IngressRunControl
import Kernel.Proofs.SlotModelPlan
import Kernel.Proofs.UserAccessHoles

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.PacketFilter
open scoped X86.Machine.Hardware Schedule.SlotMem SlotModel.LeafMem
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 950000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k : Nat}
  {x y c b : PlatformState} {op : Form} {o : StepObs} {t u : BusCpu}

namespace RunIngress
variable {rx : Rx} {I : Invariant} {J : Strengthening}

theorem Pair.slotTwin (h : Pair J w e rx sig b k x y) (same : CpuEq x y)
    (r : SlotModel.Retirement w e sig k x c o op)
    (left : BusStep e (raiseSignal (sig k) x) t)
    (right : BusStep (withRx e rx) (raiseSignal (sig k) y) u) : Twin x y t u := by
  obtain ⟨z,issue,_⟩ := r.bus
  have eq := RunSecurity.bus_unique issue.uniform.1 left
  subst z
  have keep := issue.frame
  rw [(raised_fields (sig k) x).2.2.2.2.1] at keep
  apply h.twinOfReplay same
    (keep.mono fun p hp w => support_public p (SlotModel.Support.workspace w) hp) right
  intro m status agree
  let a := raiseSignal (sig k) x
  letI : Bindings := bindAt e a
  have pre := r.before.raise (sig k)
  have vEq : view a = view x := view_raise (sig k) x
  have ip : a.cpu.RIP = x.cpu.RIP := congrArg View.pc vEq
  have guard : op.guard (view a) := vEq.symm ▸ r.guard
  obtain ⟨v,z,hv,hz,rel⟩ :=
    SlotModel.Site.replay (s := input e a) (op := op) (ip.symm ▸ r.site) a.tsc rfl pre.vmx
      (pre.cpuInput r.clear) guard ⟨m,status,[],[]⟩ support_public agree rfl rfl
  have unique := RunSecurity.bus_unique (show BusStep e a v from hv) left
  subst v
  exact ⟨z,hz,rel⟩

theorem Context.slotEffects (h : Context I (Stage (Outside J)) w e rx sig b k x y)
    (same : CpuEq x y) (pre : PrivateBacked x.cpu.external)
    (r : SlotModel.Retirement w e sig k x c o op)
    (left : BusStep e (raiseSignal (sig k) x) t)
    (right : BusStep (withRx e rx) (raiseSignal (sig k) y) u) :
    Effects (Stage (Outside J)) w e rx sig b k x y t u := by
  have twin := h.pair.slotTwin same r left right
  obtain ⟨z,issue,_⟩ := r.bus
  have eq := RunSecurity.bus_unique issue.uniform.1 left
  subst z
  refine h.twinAfter same left right twin ?_ (.inl ?_)
  · rw [issue.ram,(raised_fields (sig k) x).2.2.2.2.1]
    exact pre.write _
  · have free := (r.before.raise (sig k)).free
    exact (congrArg (fun z => z.Event_Blocked.NMI_BLOCKED) issue.raw.fixed).trans free

end RunIngress
end Kernel.Proofs.Direct
