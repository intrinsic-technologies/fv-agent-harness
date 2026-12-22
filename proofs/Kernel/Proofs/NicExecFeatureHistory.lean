import Kernel.Proofs.NicExecFeatureCredit
import Kernel.Proofs.NicExecQueuePages
import Kernel.Proofs.NicAdminSubmitArmed

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicExec.Features
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Execution Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Registry EntryRestore.Handoff
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y : PlatformState} {i j h t : Nat} {r regs : Regs}

theorem SpanAt.advance (out : SpanAt w e sig r i x j y) (hb : Booted pin w e b)
    (start : Queue.AtCaller w e sig b t regs h i x)
    (clear : NicAdmin.Submit.ClearFrom h x.cpu.external) :
    Queue.AtCaller w e sig b t regs h j y ∧ NicAdmin.Submit.ClearFrom h y.cpu.external ∧
    NicBar.RxHistory w e sig b i x j y ∧ NicBar.ControlRun 0 false e sig i x j y ∧
    y.nic.dev.ctrl.credits = x.nic.dev.ctrl.credits := by
  have quiet : Span e sig (Quiet w e sig) i x j y := out.path.map fun _ _ _ _ _ q => q.1.1
  have fixed : Frame (nicFixed w) x.cpu.external y.cpu.external := by
    apply out.frame.mono
    intro p hp
    obtain ⟨stable,_,stack,words⟩ := hp
    refine ⟨stable,?_⟩
    unfold Window at stack words ⊢
    omega
  have words : Frame BootPair.ResetWords.area x.cpu.external y.cpu.external := by
    apply out.frame.mono
    intro p hp
    refine ⟨Inputs.stable hb.1 (.inl (BootPair.ResetWords.workspace hp)),?_⟩
    unfold BootPair.ResetWords.area Window at hp
    unfold Window
    omega
  have report := start.report.through (quiet.map fun _ _ _ _ _ q => q.beforeConsole)
    out.ready.toReady fixed
  have hist := out.path.fold (NicBar.RxHistory w e sig b i x)
    ⟨start.tx,start.mac,rfl,fun _ lo hi => by omega⟩
    (fun _ _ _ _ prev edge q => Queue.historyGuard prev hb edge q.1)
  obtain ⟨rx,cq⟩ := start.rx.guarded (w := w) (out.path.map fun _ _ _ _ _ q => q.1)
  obtain ⟨ctrl,cost⟩ := start.events.throughQuiet quiet
  exact ⟨Queue.moveCaller start hb.1 out.ready report fixed out.path out.strings hist rx
    (start.zero.frame cq) ctrl words,clear.frame (Queue.acqFrame ctrl),hist,ctrl,cost⟩

theorem Paid.advance (out : Paid w e sig r i x j y) (hb : Booted pin w e b)
    (start : Queue.AtCaller w e sig b t regs 4 i x)
    (clear : NicAdmin.Submit.ClearFrom 4 x.cpu.external) :
    Queue.AtCaller w e sig b t regs 4 j y ∧ NicAdmin.Submit.ClearFrom 4 y.cpu.external ∧
    NicBar.RxHistory w e sig b i x j y ∧ Frame RunService.CqPage x.cpu.external y.cpu.external := by
  have fixed : Frame (nicFixed w) x.cpu.external y.cpu.external :=
    out.frame.mono fun _ hp => ⟨hp.1,hp.2.1⟩
  have words : Frame BootPair.ResetWords.area x.cpu.external y.cpu.external := by
    apply out.frame.mono
    intro p hp
    have input : Inputs p := .inl (BootPair.ResetWords.workspace hp)
    exact ⟨Inputs.stable hb.1 input,NicBar.regionOutside hb.1 p (.inl (.inr (.inr input)))⟩
  have ready := out.credit.result.ready
  have report := start.report.through (out.path.map fun _ _ _ _ _ q => beforeBar q.1)
    ready.toReady fixed
  obtain ⟨l,a,o,rfl,pauses,ret,event⟩ := out.credit.observed
  have hist := pauses.fold (NicBar.RxHistory w e sig b i x)
    ⟨start.tx,start.mac,rfl,fun _ lo hi => by omega⟩
    (fun _ _ _ _ prev edge irq => prev.next hb edge (.inr (.inl irq)) irq.quiet.noTx)
  have idle : EgressRun.QuietTx l a y o := by
    unfold EgressRun.QuietTx Tx.txDoorbellWrites
    rw [event]
    rfl
  have next := hist.next hb ret.edge (.inr (.inr ⟨_,_,_,ret⟩)) idle
  obtain ⟨prior,memory⟩ := start.rx.preserved pauses fun dma irq => .quiet irq.quiet dma
  have protects : CommandKeep e sig l a y o := .door (.inr rfl) event ret.ram
  obtain ⟨u,bus,_⟩ := retired_iff.mp ret.edge
  obtain ⟨rx,after⟩ := prior.edge ret.edge protects.edge
  have cq : Frame RunService.CqPage x.cpu.external y.cpu.external :=
    memory.trans ((protects.bus bus).trans (after u bus))
  exact ⟨Queue.moveCaller start hb.1 ready report fixed out.path out.strings next rx
    (start.zero.frame cq) out.control words,clear.frame (Queue.acqFrame out.control),next,cq⟩

end Kernel.Proofs.Direct.NicExec.Features
