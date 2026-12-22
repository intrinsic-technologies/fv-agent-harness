import Kernel.Proofs.HighCertSlotScheduled
import Kernel.Proofs.RunNmiReplay
import Kernel.Proofs.RunServiceCpuFrame
import Kernel.Proofs.DmaRunServiceWrites

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.EgressRun
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b₀ a b c d : PlatformState} {o r : StepObs} {k i j : Nat}
  {D : Addr → Prop} {J : Addr → UInt8 → Prop} {f : ByteArray}

def Payload (p : Addr) : Prop := 0x1620000 ≤ p.toNat ∧ p.toNat < 0x1630000

omit [Kernel.Proofs.NetworkConfig] in
theorem Payload.input {p : Addr} (hp : Payload p) : DmaRun.InputByte p :=
  .inr (.inr (.inr hp))

omit [Kernel.Proofs.NetworkConfig] in
theorem Payload.outside {p : Addr} (hp : Payload p) : ¬ Workspace p := by
  intro target
  have := target.bounds
  unfold Payload at hp
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem Payload.scratch {p : Addr} (hp : Payload p) : ¬ NmiFrameBytes awsInterruptProfile p := by
  rw [InterruptFrame.inside]
  unfold Payload at hp
  omega

theorem prepared (ready : Ready w e a) (seg : Segments a) (event : Resume.Pending a) :
    RunNmi.Prepared (bindAt e a) (input e a) := by
  have t := ready.tables
  have nn : Is_Null_Segment_Selector a.cpu.SS.selector = .ok false := by rw [seg.ss]; rfl
  have q := ready.run
  exact ⟨ready.access,
    ⟨⟨⟨t.gdtr,t.idtr,t.tr,t.ldtr,t.installed⟩,ready.backed,seg.loadedCS,ready.core.stack,
      ⟨false,nn,seg.valid⟩,ready.vmx,q.active,q.singleStep,q.taskSwitch,rfl⟩,
      rfl,event,q.movss,ready.free,ready.aet,q.breakpoint,q.busLock⟩⟩

theorem during_irq (h : Ready w e b) (seg : Segments b) (p : Pause w e sig k b d c o r) :
    d.cpu.CPL = 0 ∧ d.cpu.CR3 = b.cpu.CR3 := by
  let a := raiseSignal (sig k) b
  have cpu : BusStep e a (RunNmi.enter (input e a)) :=
    (RunNmi.uniform_enter (prepared (h.raise _) (seg.raise _) p.consumes.1)).1
  have eq := p.trip.enter
  unfold Edge at eq
  have dest := (PlatformStepResult.next.inj (eq.symm.trans cpu.retire)).1
  rw [dest]
  exact ⟨rfl,(RunNmi.enter_system e a).2.1.trans (raised_fields _ _).2.2.2.2.2.2.2.1⟩

theorem service_step (step : HighCert.Trace D J w e sig k b c o) :
    c.cpu.CPL = 0 ∧ c.cpu.CR3 = b.cpu.CR3 := by
  cases step with
  | issue h =>
    obtain ⟨_,issued,svc⟩ := h.bus
    have eq := issued.fixed svc
    exact ⟨(congrArg (·.CPL) eq).trans (h.ready.raise _).core.priv,
      (congrArg (·.CR3) eq).trans (raised_fields _ _).2.2.2.2.2.2.2.1⟩
  | enter h seg p => exact during_irq h.toReady seg p.toPause
  | leave h seg p =>
    have prev := during_irq h.toReady seg p.toPause
    have keep := (Kept.resume h.toReady p.ready p.trip p.mx).1
    exact ⟨p.ready.core.priv,keep.root.trans prev.2.symm⟩

theorem held_step (step : HighCert.Trace D J w e sig k b c o)
    (away : ∀ p v, J p v → ¬ Payload p)
    (targets : ∀ {t}, BusStep e (raiseSignal (sig k) b) t →
      let a := raiseSignal (sig k) b
      DmaRun.ServiceTargets a.nic.cfg a.nic.dev t.external.ram (e.nicInput a.stepNum)) :
    Frame Payload b.cpu.external c.cpu.external := by
  obtain ⟨m,ret,fr⟩ := RunService.cpu_frame (D := Payload) step.replays
    (fun p v mem hp => away p v (step.journal mem hp.outside hp.scratch) hp)
  obtain ⟨t,bus,rfl,rfl⟩ := retired_iff.mp step.edge
  apply fr.trans
  rw [← Option.some.inj (bus.ram.symm.trans ret)]
  let a := raiseSignal (sig k) b
  exact (DmaRun.service_inputs step.dma (targets bus) (e.rxFrames a.stepNum)).2.mono
    fun _ hp => hp.input

def Staged (b : PlatformState) (f : ByteArray) :=
  ∀ i : Fin f.size, peek b.cpu.external (Tx.bufferAddr 0 + bump i.val) = some f[i.val]

omit [Kernel.Proofs.NetworkConfig] in
theorem Staged.keep (h : Staged b f) (bound : f.size ≤ 1514)
    (fr : Frame Payload b.cpu.external c.cpu.external) : Staged c f := by
  intro i
  refine (fr _ ?_).trans (h i)
  unfold Payload bump
  have lt := i.isLt
  have base : (Tx.bufferAddr 0).toNat = 0x1620000 := rfl
  rw [addr_sum _ _ (by omega),base]
  omega

def Holds (f : ByteArray) : Check := fun _ b c o =>
  (Tx.inServiceKernel pin b → Tx.inServiceKernel pin c) ∧
  Tx.txDoorbellWrites o = [] ∧ (Staged b f → Staged c f)

theorem holds_step (step : HighCert.Trace D J w e sig k b c o)
    (away : ∀ p v, J p v → ¬ Payload p) (bound : f.size ≤ 1514)
    (targets : ∀ {t}, BusStep e (raiseSignal (sig k) b) t →
      let a := raiseSignal (sig k) b
      DmaRun.ServiceTargets a.nic.cfg a.nic.dev t.external.ram (e.nicInput a.stepNum)) :
    Holds f k b c o := by
  obtain ⟨priv,cr⟩ := service_step step
  refine ⟨fun hb => ⟨priv,by rw [cr]; exact hb.2⟩,?_,
    fun ha => ha.keep bound (held_step step away targets)⟩
  unfold Tx.txDoorbellWrites
  rw [step.quiet.1.2.2]
  rfl

end Kernel.Proofs.Direct.SlotModel.EgressRun
