import Kernel.Proofs.BootContinuationSlotSite
import Kernel.Proofs.NetRunLoad

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.BootPair
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Machine.Hardware

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1050000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k : Nat}
  {b : PlatformState} {op : Form} {pc : Addr}

theorem slotLoadReexec (ready : SlotModel.Ready w e b) (clear : ¬ Resume.Pending b)
    (back : FlowCert.DmaBacked b.cpu.external) (site : SlotModel.NicAdmin.LoadSite pc op)
    (ip : b.cpu.RIP = pc) (guard : op.guard (view b)) :
    ∃ t, BusStep e b t ∧ Reexec w e b t := by
  letI : Bindings := bindAt e b
  let q := input e b
  let sample := sampleAt q op.bytes.length b.tsc
  have cpu := ready.cpuInput clear
  have enc : Encoded b.cpu.RIP op.bytes := ip.symm ▸ site.bytes
  obtain ⟨none,t,step,bk,h⟩ := site.checked q cpu back enc guard sample
  refine ⟨t,step,?_⟩
  intro older m status fr
  let v := UserInstr.perturb q status m older
  have same := regularFrame (y := b) ready.world fr
  have alternate : Schedule.Input v := cpu.perturbed status older same
  have dma : Frame FlowCert.Dma b.cpu.external m := fun p hp => fr p (regularDma ready.world hp)
  have backed : FlowCert.DmaBacked m := by
    intro p hp
    rw [dma p hp]
    exact back p hp
  have matchView : Matches (view b) (project v) :=
    ⟨rfl,rfl,rfl,same.mono fun _ hp => .inr (.inr hp)⟩
  obtain ⟨g,eq⟩ := site.stable matchView guard
  obtain ⟨_,u,run,book,other⟩ := site.checked v alternate backed enc g sample
  rw [eq dma sample sample] at other
  refine ⟨u,run,Replayed.ofEffect h other ?_ ?_ ?_ fr⟩
  · change residue u = {residue t with traceEventsRev := (residue t).traceEventsRev ++ older}
    rw [book,bk]
    exact record_trace _ _ _ (eraseBus q) older
  · rw [none]
    intro bus
    rfl
  · rw [none]
    exact fun _ _ => rfl

theorem ModelReplay.slotLoad (ready : SlotModel.Ready w e b)
    (clear : ¬ Resume.Pending (raiseSignal (sig k) b))
    (back : FlowCert.DmaBacked b.cpu.external) (site : SlotModel.NicAdmin.LoadSite pc op)
    (ip : b.cpu.RIP = pc) (guard : op.guard (view b)) : ModelReplay w e sig k b := by
  obtain ⟨_,_,_,_,mem,rip,_⟩ := raised_fields (sig k) b
  obtain ⟨_,_,xs⟩ := slotLoadReexec (ready.raise _) clear (mem.symm ▸ back) site
    (rip.trans ip) (by rw [view_raise]; exact guard)
  intro s source start model J x ctx
  exact ModelReplay.reexec xs ctx

theorem ModelReplay.rxPoll (ready : SlotModel.Ready w e b)
    (clear : ¬ Resume.Pending (raiseSignal (sig k) b))
    (back : FlowCert.DmaBacked b.cpu.external) (ip : b.cpu.RIP = 0x20970f)
    (guard : (NicAdmin.load32 1 (.base 1 (.d32 0x1605000))).guard (view b)) :
    ModelReplay w e sig k b :=
  slotLoad ready clear back SlotModel.NetRun.ip20970f ip guard

end Kernel.Proofs.Direct.BootPair
