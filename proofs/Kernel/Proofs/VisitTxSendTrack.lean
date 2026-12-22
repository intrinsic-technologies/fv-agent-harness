import Kernel.Proofs.ProcessRingsNetwork
import Kernel.Proofs.VisitTxSendProbe
import Kernel.Proofs.SysCallTxCompleteStrongCq
import Kernel.Proofs.HighCopyIngressNetRxAnswerTick

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.Probe
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Direct.SlotModel.NetRun.TxComplete (TxP)
open Direct.Assembly.Slice (StrongTick)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 650000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c : PlatformState} {k : Nat} {o : StepObs}

theorem kept (hw : valid w) (s : KernelChecked w e sig k a c o) :
    Kept a c ∧ DataKept a c := by
  rcases s with irq | ⟨_,ret⟩
  · have fr : Frame Protected a.cpu.external c.cpu.external :=
      irq.stable.mono fun _ hp => Direct.Inputs.stable hw (Direct.Inputs.tables hp.1)
    cases irq with
    | enter p =>
      refine ⟨(Kept.raise a (sig k)).trans ⟨?_,?_⟩,(dataEnter p.trip.enter p.prepared).2⟩
      · rw [stepCpu p.trip.enter (RunNmi.uniform_enter p.prepared).1]
        exact ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl,rfl,rfl⟩
      · rw [(raised_fields (sig k) a).2.2.2.2.1]
        exact fr
    | @leave i _ _ _ _ _ p =>
      have f := (dataEnter p.trip.enter p.prepared).2
      refine ⟨(Kept.raise a (sig (i+1))).trans ⟨?_,?_⟩,
        p.data.ds.trans f.ds.symm,p.data.es.trans f.es.symm,p.data.fs.trans f.fs.symm,
        p.data.gs.trans f.gs.symm,p.data.debugctl.trans f.debugctl.symm⟩
      · rw [p.returnCpu]
        exact ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl,rfl,rfl⟩
      · rw [(raised_fields (sig (i+1)) a).2.2.2.2.1]
        exact fr
  · exact ⟨ret.kept,ret.data⟩

structure Step (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (b : PlatformState)
    (k : Nat) (a c : PlatformState) (o : StepObs) : Prop where
  cpu : RunService.GuardedCpu w e sig k a c o
  words : RxWords a c
  frame : Frame TxP a.cpu.external c.cpu.external
  strong : restricted w a.cpu.external → c6iMetalLayout.activeSlotOfCR3 a.cpu.CR3 = some 0 →
    StrongTick w e sig b k a c o
  answer : RxAnswerTick sig k a c o
  same : Kept a c ∧ DataKept a c
  other : a.cpu.RIP ≠ FsRun.lm.rxCopyEntryPc
  rows : SysTransition.NoRowChange a c
  io : KernelChecked w e sig k a c o ∨ storesAt e (raiseSignal (sig k) a) = []

theorem Step.leaf (hw : valid w) (s : Direct.NetRun.DenialVisit.Leaf TxP w e sig k a c o) :
    Step w e sig b k a c o := by
  have chk := Direct.NetRun.DenialVisit.Leaf.checked (b := b) hw s
  have t := s.1.1
  have fr := t.frame.mono (Q := TxP) fun _ h => .inl h
  have rowKept : ∀ q, BootRows q → TxP q := by
    intro q row
    have := row.bounds
    refine .inr ⟨SysTransition.rowInput row,?_,?_⟩ <;> unfold Window <;> omega
  have rows := SysTransition.NoRowChange.kernel t.kernel (fr.mono rowKept)
    (t.rowStores.imp_right fun log q v mem row =>
      log.2 q v mem ⟨.inl (rowKept q row),row⟩)
  refine ⟨chk.2,⟨t.kernel.priv,t.kernel.root,t.frame.mono fun _ h => .inr h⟩,fr,
    fun _ _ => chk.1,?_,kept hw t.kernel,s.2,rows,.inl t.kernel⟩
  refine ⟨⟨.inl (fr.mono fun _ hp => TxP.roles hp),s.1.2,fr.mono ?_⟩,
    .kernel t.kernel,t.mxcsr,fun _ => .kernel t.kernel⟩
  intro q hp
  have := Registry.file_bounds hp
  refine .inr ⟨Registry.PC.Journal.kept_input (.inr hp),?_,?_⟩ <;> unfold Window <;> omega

theorem Step.ofTick (hw : valid w) (edge : Edge e sig k a c o)
    (tick : NetRun.TxComplete.Leaf.Cq.TxTick w e sig k a c o) : Step w e sig b k a c o := by
  rcases tick with leaf | ⟨p,skip,other,ctrl⟩ |
    ⟨pc,op,s,skip,other,mx,seg,q,code,n,bits,am,v,bound,form⟩
  · exact Step.leaf hw leaf
  · have track := RxTrack.pause hw edge p skip
    have fr := p.slot.stable.mono (Q := Direct.Inputs) fun _ hp => Direct.Inputs.stable hw hp
    exact ⟨track.guarded,⟨p.slot.priv,p.slot.root,fr.mono fun _ hp => hp.input⟩,
      fr.mono fun _ hp => TxP.input hp,fun _ _ => (rxPause (b := b) hw p ctrl other).strong,
      track.answer,kept hw (.inl p.slot),other,.pause hw p.slot,.inl (.inl p.slot)⟩
  · have track := RxTrack.sample s skip mx
    have fr := s.frame.mono (Q := Direct.Inputs) fun _ hp => Direct.Inputs.stable hw hp
    have kp := s.after.2.1
    exact ⟨track.guarded,⟨⟨s.ready.core.priv,s.after.1.core.priv⟩,kp.root,fr.mono fun _ hp => hp.input⟩,
      fr.mono fun _ hp => TxP.input hp,tx s seg bound form,track.answer,⟨kp,s.after.2.2.1⟩,
      fun hit => other (s.ip.symm.trans hit),.sample hw s,.inr s.stores⟩

end Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.Probe
