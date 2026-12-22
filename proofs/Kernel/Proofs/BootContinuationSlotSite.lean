import Kernel.Proofs.BootContinuationSlot
import Kernel.Proofs.SlotModelLive
import Kernel.Proofs.SlotModelPick

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.BootPair
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Machine.Hardware

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 950000

variable {w : InitialWorld} {e : PlatformEnv} {y : PlatformState}
  {sig : SignalSchedule} {k n : Nat} {op : Form} {pc : Addr} {x : View} {Q : View → Prop}

theorem slotReexec (ready : SlotModel.Ready w e y) (clear : ¬ Resume.Pending y)
    (site : SlotModel.Site pc op) (ip : y.cpu.RIP = pc) (guard : op.guard (view y)) :
    ∃ t, BusStep e y t ∧ Reexec w e y t := by
  letI : Bindings := bindAt e y
  let q := input e y
  have cpu := ready.cpuInput clear
  have enc : Encoded y.cpu.RIP op.bytes := ip.symm ▸ site.bytes
  obtain ⟨allowed,t,step,bk,h⟩ := site.checked y.tsc rfl q cpu ready.vmx enc guard
  refine ⟨t,step,?_⟩
  intro older m status fr
  let v := UserInstr.perturb q status m older
  have same := regularFrame (y := y) ready.world fr
  have alternate : Schedule.Input v := Schedule.Input.perturbed cpu status older same
  have matchView : Matches (view y) (project v) :=
    ⟨rfl,rfl,rfl,same.mono fun _ hp => .inr (.inr hp)⟩
  obtain ⟨g,eq⟩ := site.stable matchView guard
  obtain ⟨_,u,run,book,other⟩ := site.checked y.tsc rfl v alternate ready.vmx enc g
  rw [eq] at other
  refine ⟨u,run,Replayed.ofSlot ready.world allowed h other ?_ fr⟩
  change residue u = {residue t with traceEventsRev := (residue t).traceEventsRev ++ older}
  rw [book,bk]
  exact site.trace (eraseBus q) older

theorem ModelReplay.slot (ready : SlotModel.Ready w e y)
    (clear : ¬ Resume.Pending (raiseSignal (sig k) y)) (site : SlotModel.Site pc op)
    (ip : y.cpu.RIP = pc) (guard : op.guard (view y)) : ModelReplay w e sig k y := by
  have matchView := view_raise (sig k) y
  obtain ⟨_,_,xs⟩ := slotReexec (ready.raise _) clear site
    ((congrArg View.pc matchView).trans ip) (matchView.symm ▸ guard)
  intro s source start model J b ctx
  exact ModelReplay.reexec xs ctx

end Kernel.Proofs.Direct.BootPair
