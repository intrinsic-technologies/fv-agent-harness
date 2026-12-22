import Kernel.Proofs.RunServiceParkPause
import Kernel.Proofs.NetRunReadyStep
import Kernel.Proofs.HighCertBook

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y : PlatformState} {k h : Nat} {o : StepObs}

theorem ParkTick.phase (hw : valid w)
    (s : SlotModel.NetRun.Sampled w e sig 0x2096b2 (SlotModel.NetRun.Ready.phaseOp h) k x y o)
    (ctrl : RunControl x) (hm : restricted w x.cpu.external)
    (guard : KeyHandoff.GuardCheck e sig k x y o) :
    ParkTick w e sig b k x y o ∧ (FxState.ValidMXCSR x.cpu.MXCSR → FxState.ValidMXCSR y.cpu.MXCSR) := by
  have live := s.live (SlotModel.NetRun.Ready.publicRead h)
  have log := s.replays
  have none := s.stores
  have mmio : o.mmioWrites = [] := live.quiet.2.2
  have skip : Registry.PC.skip x := by
    unfold Registry.PC.skip
    rw [s.ip]
    decide
  have stable : ∀ q, Registry.PC.Journal.kept q → Resume.StableByte w q :=
    fun _ hq => Inputs.stable hw (Registry.PC.Journal.kept_input hq)
  have fr : Frame Registry.PC.Journal.kept x.cpu.external y.cpu.external :=
    s.frame.mono stable
  have flag : RunService.FlagSkip e sig k x y o := by
    intro f v mem
    rw [none] at mem
    contradiction
  have before : RunMac.BeforeStore e (raiseSignal (sig k) x) := by
    apply RunMac.BeforeStore.high log
    intro p v mem
    rw [none] at mem
    contradiction
  have register : EgressRun.RegisterStep e sig k x y o := by
    refine ⟨?_,RunService.cpu_frame log ?_⟩
    · rw [mmio]
      intro _ hit
      contradiction
    · rw [none]
      intro _ _ hit
      contradiction
  have quiet : RunService.QuietCpu e sig k x y o :=
    ⟨s.ready.core.priv,mmio,.noStores log none,register⟩
  have origin : SlotModel.HighCert.Origin (fun _ => True) (fun _ _ => False) (view x) 0x2096b2
      (SlotModel.NetRun.Ready.phaseOp h) :=
    .memory s.site (by
      intro q p v mem
      rw [s.none] at mem
      exact (List.not_mem_nil mem).elim)
  have tw : SlotModel.HighCert.TrapWitness (fun _ => True) (fun _ _ => False) w e sig k x y o
      (view x) 0x2096b2 (SlotModel.NetRun.Ready.phaseOp h) :=
    ⟨s.ready,s.clear,origin,s.ip,.refl _,s.guard,s.bus⟩
  have mx : y.cpu.MXCSR = x.cpu.MXCSR := tw.mxcsrOf fun t => by
    first
    | (unfold SlotModel.NetRun.Ready.phaseOp SlotModel.NetRun.test32 SlotModel.NetRun.probe
       exact SlotModel.record_mxcsr _ _ _ t)
    | simp [SlotModel.NetRun.Ready.phaseOp, SlotModel.NetRun.test32, SlotModel.NetRun.probe,
        SlotModel.record_mxcsr]
  refine ⟨⟨⟨⟨s.ready.core.priv,ctrl,RunEdge.live live,s.modelReplay hm,.inl live.uart⟩,guard⟩,
    NicAdmin.Mac.RestTick.quiet before mmio,
    ProcessRun.RoleStep.frame (fr.mono fun _ hq => .inl hq),skip,
    ⟨quiet,EgressRun.NicFrame.empty log none,log,flag⟩,
    FsRun.ChannelEdge.of_frame skip (fr.mono fun _ hq => .inr hq)⟩,fun v => mx ▸ v⟩

end Kernel.Proofs.Direct.RunGuardCold
