import Kernel.Proofs.HighCopyIngressNetRxProbe
import Kernel.Proofs.HighCertBook

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.NetRow
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.SlotModel.SysTransition
open Kernel.Proofs.Direct.SlotModel.DwordCompare.Write (Resources)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c d : PlatformState} {i j k h : Nat} {pc : Addr} {op : Form}
  {x : View} {o : StepObs}

structure RxTrack (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (i : Nat) (a c : PlatformState) (o : StepObs) : Prop where
  guarded : RunService.GuardedCpu w e sig i a c o
  files : RunGuardCold.AnswerChannels.Fixed i a c o
  tables : UserRun.TableFrame a c
  mx : c.cpu.MXCSR = a.cpu.MXCSR
  prior : UserRun.Prior sig (i+1) c
  io : Resources a.cpu.external → Resources c.cpu.external

theorem RxTrack.kernel (hw : valid w) (edge : Edge e sig i a c o)
    (step : KernelChecked w e sig i a c o)
    (guarded : RunService.GuardedCpu w e sig i a c o) (files : RunGuardCold.AnswerChannels.Fixed i a c o)
    (mx : c.cpu.MXCSR = a.cpu.MXCSR) :
    RxTrack w e sig i a c o :=
  ⟨guarded,files,.kernel step,mx,.kernel step,fun old => old.kernel hw edge step⟩

theorem RxTrack.history (hw : valid w) (edge : Edge e sig i a c o)
    (s : History.Step w e sig i a c o) : RxTrack w e sig i a c o :=
  .kernel hw edge s.request.kernel (.pid hw (.inr s))
    ⟨.inl (s.request.guards.mono fun _ hp => .inr hp),s.skip,s.files⟩ s.mxcsr

theorem RxTrack.ordinary (hw : valid w) (edge : Edge e sig i a c o)
    (s : RxOrdinary w e sig i a c o) : RxTrack w e sig i a c o :=
  .kernel hw edge s.1.kernel (.kernel hw s.1.kernel s.1.safe)
    ⟨.inl (s.1.frame.mono fun _ hp => .inl hp),s.2,
      s.1.frame.mono fun _ hp => .inr hp⟩ s.1.mxcsr

omit [Kernel.Proofs.NetworkConfig] in
theorem rxStableFiles (hw : valid w) (skip : Registry.PC.skip a)
    (frame : Frame (Resume.StableByte w) a.cpu.external c.cpu.external) :
    RunGuardCold.AnswerChannels.Fixed i a c o := by
  have fr : Frame Registry.PC.Journal.kept a.cpu.external c.cpu.external :=
    frame.mono fun _ hp => Direct.Inputs.stable hw (Registry.PC.Journal.kept_input hp)
  exact ⟨.inl (fr.mono fun _ hp => .inl hp),skip,fr.mono fun _ hp => .inr hp⟩

theorem RxTrack.pause (hw : valid w) (edge : Edge e sig i a c o)
    (p : HighCert.KernelPauseStep w e sig i a c o) (skip : Registry.PC.skip a) :
    RxTrack w e sig i a c o := by
  refine .kernel hw edge (.inl p.slot) (.kernel hw (.inl p.slot) ?_)
    (rxStableFiles hw skip p.slot.stable) p.slot.mxcsr
  cases p.slot with
  | enter hit => exact .enter hit.trip.delivery
  | leave hit => exact .leave hit.trip.restore

theorem RxTrack.sample (s : NetRun.Sampled w e sig pc op i a c o)
    (skip : pc ≠ KernelLinkMap.pinned.execCloexecPc)
    (mx : ∀ t, (op.book t).MXCSR = t.MXCSR) :
    RxTrack w e sig i a c o := by
  have witness : HighCert.TrapWitness (fun _ => True) (fun _ _ => False)
      w e sig i a c o (view a) pc op :=
    ⟨s.ready,s.clear,.memory s.site (by
      intro q p v mem
      rw [s.none] at mem
      exact (List.not_mem_nil mem).elim),s.ip,.refl _,s.guard,s.bus⟩
  obtain ⟨_,issue,svc⟩ := s.bus
  have hw := s.ready.world
  refine ⟨rxSampleCpu s svc.quiet.2.2,
    rxStableFiles hw (fun eq => skip (s.ip.symm.trans eq)) s.frame,
    .stable hw s.frame,witness.mxcsrOf mx,.fixed s.clear (issue.fixed svc),?_⟩
  intro old
  exact old.keep (s.frame.mono fun _ hp => Direct.Inputs.stable hw hp.records.input)
    (fun q _ => HighCert.replayPresent s.edge s.replays q)

end Kernel.Proofs.Direct.SlotModel.NetRow
