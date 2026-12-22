import Kernel.Proofs.HighCopyIngressNetRxPassive
import Kernel.Proofs.HighCopyIngressNetRxKernel

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.NetRow
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y : PlatformState} {i k : Nat} {o : StepObs} {pc : Addr} {op : Form}

omit [Kernel.Proofs.NetworkConfig] in
theorem rxServiceWords (hw : valid w)
    (stable : Frame (Resume.StableByte w) x.cpu.external y.cpu.external)
    (root : y.cpu.CR3 = x.cpu.CR3) : Direct.HighCopy.ServiceFrame x y := by
  refine ⟨root,stable.mono ?_⟩
  intro p hp
  apply Direct.Inputs.stable hw
  apply Workspace.input
  unfold Direct.HighCopy.serviceBytes Window at hp
  exact .inl (by omega)

theorem rxNoCopy (b : PlatformState) (other : x.cpu.RIP ≠ FsRun.lm.rxCopyEntryPc)
    (actual : traceWith e sig b k = x) :
    Transport.receiveCopy FsRun.lm pin (traceWith e sig b) k
      (fun t => storesAt e (steppedWith e sig b t)) (CoveredPrefix e sig b) := by
  intro _ atCopy
  rw [actual] at atCopy
  exact (other atCopy).elim

theorem rxPause (hw : valid w) (p : HighCert.KernelPauseStep w e sig k x y o)
    (ctrl : RunControl x) (other : x.cpu.RIP ≠ FsRun.lm.rxCopyEntryPc) :
    RxPassive w e sig b k x y o := by
  have parts : SecureParts w e sig b k x y o := .pause p
  have irq : KernelChecked w e sig k x y o := .inl p.slot
  have cpu : RunService.GuardedCpu w e sig k x y o := by
    obtain ⟨_,_,_,_,_,before,_⟩ := parts
    exact ⟨.kernel irq,.kernel hw irq,p.slot.replays,before.skip.flag⟩
  refine ⟨parts.strong ctrl,cpu,p.slot.priv.2,rxServiceWords hw p.slot.stable p.slot.root,
    ?_,fun atK _ => rxNoCopy b other atK⟩
  intro q v hit inRange
  have nmi := ProcessRun.Family.pauseStores p q v hit
  rw [InterruptFrame.inside] at nmi
  unfold RxProtected Direct.NetRun.BudgetBytes Window at inRange
  omega

theorem rxSampleCpu (s : NetRun.Sampled w e sig pc op k x y o)
    (quiet : o.mmioWrites = []) : RunService.GuardedCpu w e sig k x y o := by
  have no := s.stores
  have log := s.replays
  refine ⟨⟨s.ready.core.priv,quiet,.noStores log no,?_,RunService.cpu_frame log ?_⟩,
    .empty log no,log,?_⟩
  · rw [quiet]
    intro _ hit
    contradiction
  · rw [no]
    intro _ _ hit
    contradiction
  · rw [no]
    intro _ _ hit
    contradiction

theorem rxSample (s : NetRun.Sampled w e sig pc op k x y o)
    (parts : SecureParts w e sig b k x y o)
    (ctrl : RunControl x) (other : pc ≠ FsRun.lm.rxCopyEntryPc) :
    RxPassive w e sig b k x y o := by
  have strong := parts.strong ctrl
  obtain ⟨_,_,sec,_⟩ := parts
  refine ⟨strong,rxSampleCpu s sec.live.quiet.2.2,sec.kernel.priv.2,
    rxServiceWords s.ready.world s.frame sec.kernel.root,?_,
    fun atK _ => rxNoCopy b (fun eq => other (s.ip.symm.trans eq)) atK⟩
  rw [s.stores]
  intro _ _ hit
  contradiction

structure RxSampled (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (pc : Addr) (op : Form) (i : Nat) (x : PlatformState) (j : Nat) (y : PlatformState) : Prop where
  ready : HighCert.Ready w e y
  kernel : KernelState y
  kept : Kept x y
  data : DataKept x y
  frame : Frame (Resume.StableByte w) x.cpu.external y.cpu.external
  last : ∃ k a o, j = k+1 ∧ Span e sig (HighCert.KernelPauseStep w e sig) i x k a ∧
    Matches (view x) (view a) ∧ NetRun.Sampled w e sig pc op k a y o ∧
    RunService.GuardedCpu w e sig k a y o

theorem rxSamplePlan (b : PlatformState) (handler : KernelHandler w e sig)
    (ready : HighCert.Ready w e x) (state : KernelState x)
    (site : HighCert.Site (fun _ => True) pc op)
    (ip : x.cpu.RIP = pc) (other : pc ≠ FsRun.lm.rxCopyEntryPc)
    (guard : ∀ {a}, HighCert.Ready w e a → Matches (view x) (view a) → op.guard (view a))
    (none : ∀ a q, (op.eval a q).write = .none)
    (parts : ∀ {t a c obs}, NetRun.Sampled w e sig pc op t a c obs → Segments a →
      Matches (view x) (view a) → SecureParts w e sig b t a c obs) :
    Resume.PlanCost e sig (RxPassive w e sig b) 1 i x (RxSampled w e sig pc op i x) := by
  refine Live.single (G := Resume.Eligible sig)
    (I := fun k a => Span e sig (HighCert.KernelPauseStep w e sig) i x k a ∧
      HighCert.Ready w e a ∧ KernelState a ∧ Kept x a ∧ DataKept x a ∧
      Matches (view x) (view a) ∧ Frame (Resume.StableByte w) x.cpu.external a.cpu.external)
    ⟨.zero _ _,ready,state,.refl _,.refl _,.refl _,.refl _⟩ ?_ ?_
  · rintro k a _ _ ⟨path,pre,sa,ka,da,mt,fr⟩ blocked
    have raised := pre.raise (sig k)
    have clear : ¬ Resume.Pending (raiseSignal (sig k) a) :=
      fun p => blocked ⟨p,raised.free,raised.run.movss⟩
    have ipa : a.cpu.RIP = pc := mt.pc.trans ip
    obtain ⟨c,o,s⟩ := NetRun.sample site pre clear ipa (guard pre mt) (none _)
    have ctrl : RunControl a := ⟨fun _ => ipa.symm ▸ site.bytes.1,pre.masked⟩
    have chk := rxSample s (parts s sa.segments mt) ctrl other
    obtain ⟨post,kc,dc,_,_,carry⟩ := s.after
    obtain ⟨_,issue,svc⟩ := s.bus
    have kern := (sa.raise (sig k)).fixed (issue.fixed svc)
    exact ⟨c,o,s.edge,chk,⟨post,kern,ka.trans kc,da.trans dc,fr.trans s.frame,
      k,a,o,rfl,path,mt,s,chk.guarded⟩,carry⟩
  · rintro k a _ _ ⟨path,pre,sa,ka,da,mt,fr⟩ go
    have ipa : a.cpu.RIP = pc := mt.pc.trans ip
    have text : inText a.cpu.RIP := ipa.symm ▸ site.bytes.1
    obtain ⟨d,c,o,r,p⟩ := handler pre.toReady sa.segments text go
    obtain ⟨post,keep,res⟩ := (HighCert.phase p).resume pre sa.segments
    have enter : HighCert.KernelPauseStep w e sig k a d o :=
      ⟨.enter pre sa.segments (HighCert.phase p),.enter p⟩
    have leave : HighCert.KernelPauseStep w e sig (k+1) d c r :=
      ⟨.leave pre sa.segments (HighCert.phase p),.leave p⟩
    have no : d.cpu.RIP ≠ FsRun.lm.rxCopyEntryPc := by rw [p.trip.delivery.rip]; decide
    exact ⟨_,c,p.trip.detour
      (rxPause pre.world enter ⟨fun _ => text,pre.masked⟩ (fun eq => other (ipa.symm.trans eq)))
      (rxPause pre.world leave (NanoTime.Sys.pauseLeaveControl p) no),
      ⟨path.trans (HighCert.kernelDetour p pre sa.segments).span,post,p.kernel sa,
        ka.trans keep,da.trans p.data,mt.trans res.direct,fr.trans p.trip.restore.frame⟩,
      p.consumes⟩

end Kernel.Proofs.Direct.SlotModel.NetRow
