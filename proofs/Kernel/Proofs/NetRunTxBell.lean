import Kernel.Proofs.NetRunTxPrepare
import Kernel.Proofs.RunServiceAcq

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.NetRun.Send
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Layout Kernel.Spec.Guarantees.Definitions

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b u v d c : PlatformState} {o : StepObs} {k j h p t l : Nat}
  {live : List Ena.RxCompletion} {x y : View} {f : ByteArray}

def BeforeStep (p : Nat) (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  fun k u v o => StoreStep p w e sig k u v o ∨
    KernelInterruption w e sig k u v o ∧ Frame DmaRun.InputByte u.cpu.external v.cpu.external

namespace BeforeStep
variable (step : BeforeStep p w e sig k u v o)
include step

theorem silent : u.cpu.CPL = 0 ∧ RunService.NoDoorbell e sig k u v o := by
  rcases step with store | ⟨irq,_⟩
  · exact ⟨store.kernel.priv.1,.slotTrace store.kernel.trace (log_rx p) (log_ctrl p),store.live.quiet.2.2⟩
  · exact ⟨irq.priv.1,.interrupt irq.interruption irq.replays,irq.live.quiet.2.2⟩

theorem safe : RunService.AcqSafe e sig k u v o := by
  rcases step with store | ⟨irq,_⟩
  · exact .inputs store.kernel.trace (fun _ _ hit => DescriptorByte.input hit)
  · exact (RunService.CpuDma.replayed (w := w) (y := v) (o := o)
      ⟨irq.interruption,irq.replays⟩).acq irq.live.quiet.2.2

theorem holds (bound : f.size ≤ 1514)
    (targets : ∀ {t}, BusStep e (raiseSignal (sig k) u) t →
      let a := raiseSignal (sig k) u
      DmaRun.ServiceTargets a.nic.cfg a.nic.dev t.external.ram (e.nicInput a.stepNum)) :
    EgressRun.Holds f k u v o := by
  rcases step with store | ⟨irq,fr⟩
  · exact store_holds store bound targets
  · refine ⟨fun svc => ⟨irq.priv.2,by rw [irq.root]; exact svc.2⟩,?_,
      fun payload => payload.keep bound (fr.mono fun _ hp => hp.input)⟩
    unfold Tx.txDoorbellWrites
    rw [irq.live.quiet.2.2]
    rfl

end BeforeStep

theorem before_pauses (p : Nat) (active : RunService.Active e sig b h live k u)
    (path : Span e sig (KernelInterruption w e sig) k u j v) :
    Span e sig (BeforeStep p w e sig) k u j v := by
  refine (path.fold (fun i z => RunService.Active e sig b h live i z ∧
    Span e sig (BeforeStep p w e sig) k u i z) ⟨active,.zero _ _⟩ ?_).2
  rintro i a z o ⟨act,prior⟩ edge irq
  have chk : RunService.OrdinaryCheck w e sig i a z o := ⟨.inl irq.interruption,irq.replays⟩
  have frame := chk.inputs edge act.scheduled.dma (act.stepTargets edge chk.preserves)
  exact ⟨(act.edge edge chk.preserves).1,prior.snoc edge (.inr ⟨irq,frame⟩)⟩

structure BellAt (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (h p : Nat) (live : List Ena.RxCompletion) (x : View)
    (k : Nat) (u : PlatformState) (l : Nat) (d c : PlatformState) (o : StepObs) : Prop where
  prior : Span e sig (BeforeStep p w e sig) k u l d
  bound : k+16 ≤ l
  frame : Frame Untouched u.cpu.external d.cpu.external
  ready : Prepared p x (view d)
  active : RunService.Active e sig b h live l d
  edge : Edge e sig l d c o
  slot : NicBar.SlotRetirement w e sig 0x20959d Ena.Reg.txSqDb 0 l d c o
  start : RunService.Active e sig b h live k u

theorem PreBell.issueAt (a : PreBell w e sig b h p live x k u j v)
    (path : Span e sig (KernelInterruption w e sig) j v l d)
    (mt : Matches (view v) (view d)) (edge : Edge e sig l d c o)
    (slot : NicBar.SlotRetirement w e sig 0x20959d Ena.Reg.txSqDb 0 l d c o) :
    BellAt w e sig b h p live x k u l d c o := by
  have ordinary := path.map (Q := RunService.OrdinaryCheck w e sig)
    (fun _ _ _ _ _ irq => ⟨.inl irq.interruption,irq.replays⟩)
  have start := a.path.map (Q := BeforeStep p w e sig) (fun _ _ _ _ _ store => .inl store)
  have late := before_pauses p a.active path
  have bound := path.fold (fun i _ => k+16 ≤ i) a.length
    (fun _ _ _ _ ih _ _ => Nat.le_succ_of_le ih)
  exact ⟨start.trans late,bound,a.frame.trans (mt.mem.mono fun _ hp => hp.1),
    a.issue.frame mt (a.active.slotInputs ordinary),(a.active.ordinary ordinary).1,
    edge,slot,a.start⟩

namespace BellAt
variable (a : BellAt w e sig b h p live x k u l d c o)
include a

theorem event : o.mmioWrites = [⟨Ena.Reg.txSqDb,((nextWord p).setWidth 32).toNat.toUInt32⟩] := by
  have value : (NicBar.Source.reg 0).value (view d) = (nextWord p).setWidth 32 := a.ready.eax
  have ne : ((nextWord p).setWidth 32).toNat.toUInt32 ≠ Ena.sentinel := by
    unfold nextWord
    rw [Direct.EgressRun.descriptor_tail]
    exact Direct.EgressRun.tail_ne_sentinel p
  rw [a.slot.trigger (by decide),value,ite_eq_right ne]

theorem guarded :
    Span e sig (fun i z y r => BeforeStep p w e sig i z y r ∧
      ∀ {t}, BusStep e (raiseSignal (sig i) z) t →
        let src := raiseSignal (sig i) z
        DmaRun.ServiceTargets src.nic.cfg src.nic.dev t.external.ram (e.nicInput src.stepNum))
      k u l d := by
  refine (a.prior.fold (fun n y => RunService.Active e sig b h live n y ∧
    Span e sig (fun i z q r => BeforeStep p w e sig i z q r ∧
      ∀ {t}, BusStep e (raiseSignal (sig i) z) t →
        let src := raiseSignal (sig i) z
        DmaRun.ServiceTargets src.nic.cfg src.nic.dev t.external.ram (e.nicInput src.stepNum))
      k u n y) ⟨a.start,.zero _ _⟩ ?_).2
  rintro i z y r ⟨act,prior⟩ edge step
  have keep := step.silent.2.1
  exact ⟨(act.edge edge keep).1,prior.snoc edge ⟨step,act.stepTargets edge keep⟩⟩

theorem heldPayload (bound : f.size ≤ 1514) : Span e sig (EgressRun.Holds f) k u l d :=
  a.guarded.map fun _ _ _ _ _ step => step.1.holds bound step.2

theorem workspace : Frame Workspace d.cpu.external c.cpu.external :=
  a.slot.frame.mono fun _ hp hit => Workspace.device a.slot.before.live.world hit hp

theorem caller : Caller x (view c) := by
  obtain ⟨_,issue,eq,_⟩ := a.slot.bus
  have regs : (view c).regs = (view d).regs := by
    rw [eq]
    exact issue.raw.regs.trans (congrArg View.regs (view_raise _ _))
  refine a.ready.call.frame (by rw [regs]) (by rw [regs]) (by rw [regs]) (a.workspace.mono ?_)
  intro q hp
  exact .inr (.inl (by unfold Window at hp; omega))

end BellAt

end Kernel.Proofs.Direct.SlotModel.NetRun.Send
