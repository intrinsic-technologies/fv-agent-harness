import Kernel.Proofs.HighCopyIngressNetRxRing

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.NetRow
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Proofs.Checked.Ena
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.PageTable
open Direct.SlotModel.SysTransition
open Direct.SlotModel.SysTransition.Driver.Framed (Prefix)
open Direct.NetRun.DenialVisit (PassiveBytes)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c d : PlatformState} {i j k h : Nat} {o : StepObs} {x : View}
  {pkt : RxCompletion} {live : List RxCompletion} {f : ByteArray}
  {va cap : Addr} {m : Ram}

theorem RxFilterTick.stable (tick : RxFilterTick w e sig b i d h pkt live f k a c o) :
    Frame (Resume.StableByte w) a.cpu.external c.cpu.external := by
  cases tick with
  | issue _ issued _ =>
    obtain ⟨_,_,wit,_,none⟩ := issued.site
    obtain ⟨_,bus,svc⟩ := wit.bus
    have eq := bus.ram
    rw [none,(raised_fields _ _).2.2.2.2.1] at eq
    rw [← show _ = a.cpu.external from eq]
    exact svc.frame.mono fun _ hp => hp.2
  | enter _ p _ => exact (KernelInterruption.enter p).stable
  | leave _ p _ => exact (KernelInterruption.leave p).stable

theorem RxCopyTick.words (tick : RxCopyTick w e sig b j h pkt live va cap m k a c o) :
    Frame PassiveBytes a.cpu.external c.cpu.external := by
  have step := tick.visit.1
  obtain ⟨hw,dma,bar⟩ := step.trace.config
  intro p hp
  have bound := hp.bounds
  apply step.trace.trace.replays.unchangedRead step.trace.trace.edge dma bar
  · intro hit
    exact SlotModel.Workspace.device hw hit (.inl (by omega))
  · apply MacLog.select.empty.mpr
    intro v hit
    have wr := step.trace.journal hit (by unfold StackOnly.Workspace; omega)
      (by rw [InterruptFrame.inside]; omega)
    obtain ⟨_,_,access,_⟩ := wr
    have := UserState.slot_high (userByteAddress_in_slot access)
    omega

structure RxWords (a c : PlatformState) : Prop where
  priv : a.cpu.CPL = 0 ∧ c.cpu.CPL = 0
  root : c.cpu.CR3 = a.cpu.CR3
  frame : Frame PassiveBytes a.cpu.external c.cpu.external

theorem rxLeafWords (leaf : RxLeaf w e sig k a c o) : RxWords a c :=
  ⟨leaf.1.1.kernel.priv,leaf.1.1.kernel.root,leaf.1.1.frame.mono fun _ hp => .inr hp⟩

theorem RxProbeTick.words (hw : valid w) (tick : RxProbeTick w e sig b k a c o) :
    RxWords a c := by
  rcases tick with leaf | load
  · exact rxLeafWords leaf
  exact ⟨⟨load.passive.guarded.priv,load.passive.post⟩,load.passive.service.root,
    (load.inputs hw).mono fun _ hp => hp.input⟩

theorem RxHitTick.words (hw : valid w) (tick : RxHitTick w e sig b j h pkt live x k a c o) :
    RxWords a c := by
  rcases tick with probe | ⟨_,_,_,filter|leaf⟩ | ⟨_,(leaf|copy)|((leaf|sq)|bell)⟩
  · exact RxProbeTick.words hw probe
  · exact ⟨filter.checked.kernel.priv,filter.checked.kernel.root,
      filter.stable.mono fun _ hp => Inputs.stable hw hp.input⟩
  · exact rxLeafWords leaf
  · exact rxLeafWords leaf
  · exact ⟨copy.visit.1.trace.priv,copy.visit.1.trace.root,copy.words⟩
  · exact rxLeafWords leaf
  · exact ⟨sq.secure.kernel.priv,sq.secure.kernel.root,sq.frame.mono fun _ hp => hp.input⟩
  · exact ⟨bell.kernel.priv,bell.kernel.root,(bell.frame hw).mono fun _ hp => hp.input⟩

theorem RxCallTick.words (hw : valid w) (tick : RxCallTick w e sig b j k a c o) :
    RxWords a c := by
  rcases tick with ⟨pre,_⟩|⟨leaf,_⟩|⟨_,⟨probe,_⟩|⟨_,leaf|⟨_,_,hit⟩⟩⟩
  · obtain ⟨cpu,_,_,_,guard,root,post⟩ := Prefix.passive (b := b) hw pre
    refine ⟨⟨cpu.priv,post⟩,root,?_⟩
    intro p hp
    exact (Driver.Framed.fromGuard hp).elim (guard p) (pre.frame p)
  · exact rxLeafWords leaf
  · exact RxProbeTick.words hw probe
  · exact rxLeafWords leaf
  · exact RxHitTick.words hw hit

theorem RxWords.request (facts : RxWords (traceWith e sig b k) (traceWith e sig b (k+1)))
    (req : Transport.request FsRun.lm pin (traceWith e sig b) j k 35) :
    Transport.request FsRun.lm pin (traceWith e sig b) j (k+1) 35 :=
  request_next req (facts.frame.mono fun _ hp => .inl hp) facts.root facts.priv.2

end Kernel.Proofs.Direct.SlotModel.NetRow
