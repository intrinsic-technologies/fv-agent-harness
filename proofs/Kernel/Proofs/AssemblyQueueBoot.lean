import Kernel.Proofs.QueueBootTxSeat
import Kernel.Proofs.RunIngressCoverage
import Kernel.Proofs.DmaRunQuietIo
import Kernel.Proofs.AssemblyBootFilter
import Kernel.Proofs.AssemblySliceEnd
import Kernel.Proofs.EgressRunRank
import Kernel.Proofs.NicExecHostTicks

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.Assembly.Slice
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Registry
open Kernel.Proofs.Direct.EgressRun (BootCq CqCpu TxWords QuietTx Passive)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y : PlatformState} {i j : Nat} {up : Bool} {p : Addr}

omit [Kernel.Proofs.NetworkConfig] in
theorem txWordConsoleByte (hw : valid w) (hp : Direct.Window 0x62a9e4 4 p) : consoleKeep w p := by
  unfold Direct.Window at hp
  refine ⟨LoaderBoundary.nicRecordStable hw (by unfold Direct.Window; omega),?_,?_,?_⟩
  · change ¬ (0xbc3ef0000 ≤ p.toNat ∧ p.toNat < 0xbc3ef1000)
    omega
  all_goals unfold Direct.Window; omega

omit [Kernel.Proofs.NetworkConfig] in
theorem txWordStartupByte (hp : Direct.Window 0x62a9e4 4 p) : SlotModel.Schedule.StartupBytes p := by
  unfold Direct.Window at hp
  refine ⟨SlotModel.Workspace.input (.inl (by omega)),?_,?_,?_⟩
  all_goals simp only [SlotModel.Schedule.offStack,Direct.Window]; omega

omit [Kernel.Proofs.NetworkConfig] in
theorem txWordRestoreByte (hp : Direct.Window 0x62a9e4 4 p) : launchBytes p := by
  unfold Direct.Window at hp
  refine ⟨SlotModel.Workspace.input (.inl (by omega)),?_⟩
  change (¬ Direct.Window 0x123ff50 176 p) ∧ ¬ Direct.Window 0x20d4dc 4 p
  unfold Direct.Window
  omega

theorem Installed.txWordFrame (out : Installed w e sig b up i x j y) (hw : valid w) :
    Frame (Direct.Window 0x62a9e4 4) x.cpu.external y.cpu.external := by
  obtain ⟨_,_,_,_,hand,_,_,_,_,_,_,_,_,_,_,ret,keep,_⟩ := out
  obtain ⟨_,_,_,_,_,_,start,entry⟩ := ret.via
  have h := hand.console.consoleNic
  refine (h.mono ?_).trans ((keep.mono fun _ => txWordConsoleByte hw).trans
    ((start.frame.mono fun _ => txWordStartupByte).trans (entry.frame.mono fun _ => txWordRestoreByte)))
  intro a hp
  unfold Direct.Window at hp ⊢
  omega

def TxLaunch (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  fun k a c o => (o.mmioWrites = [] ∧ RunService.CpuDma e sig k a) ∧
    EgressRun.RegisterStep e sig k a c o

omit [Kernel.Proofs.NetworkConfig] in
theorem txLaunchOf {k : Nat} {a c : PlatformState} {o : StepObs}
    (cpu : RunService.CpuDma e sig k a) (empty : o.mmioWrites = [])
    (register : EgressRun.RegisterStep e sig k a c o) :
    TxLaunch e sig k a c o :=
  ⟨⟨empty,cpu⟩,register⟩

theorem roleTxSpan (hand : LoaderBoundary.AtHandoff w e sig b i x j y) :
    Span e sig (TxLaunch e sig) i x j y := by
  apply hand.steps.map
  intro k u v o _ h
  have q := h.1.1.1
  exact txLaunchOf q.2.1 q.1.2.quiet.2.2 q.2.2

theorem scrubTxSpan (hb : Booted pin w e b)
    (src : LoaderBoundary.ScrubInput w e sig b i x up j y) :
    Span e sig (TxLaunch e sig) i x j y := by
  obtain ⟨_,_,h⟩ := src.install
  have dma : x.nic.cfg.dma = c6iMetalLayout.nicDma := by
    rw [← h.start]
    have cfg : (raiseSignal (sig i) (traceWith e sig b i)).nic.cfg.dma =
        c6iMetalLayout.nicDma := (DmaRun.config hb sig i).1
    rw [(raised_fields _ _).1] at cfg
    exact cfg
  refine (h.run.path.fold (fun k z => z.nic.cfg.dma = c6iMetalLayout.nicDma ∧
    Span e sig (TxLaunch e sig) i x k z) ⟨dma,.zero _ _⟩ ?_).2
  intro l u v o prev edge step
  have safe := Console.Payload.AtScrub.controller step prev.1
  exact ⟨by rw [edge.timing.2.2.1]; exact prev.1,prev.2.snoc edge safe⟩

theorem firstLaunchTxSpan (path : Span e sig (FirstStep w e sig) i x j y) :
    Span e sig (TxLaunch e sig) i x j y := by
  apply path.map
  rintro k u v o _ (s | r)
  · have cpu := RunService.QuietCpu.start s.1.1.toStartCheck
    exact txLaunchOf cpu.cpu cpu.empty cpu.register
  · have cpu := return_dma r.1.1
    exact txLaunchOf cpu.2 cpu.1 (return_registers r.1.1)

theorem Installed.txSpan (out : Installed w e sig b up i x j y) (hb : Booted pin w e b) :
    Span e sig (TxLaunch e sig) i x j y := by
  obtain ⟨_,_,_,_,hand,_,input,_,_,_,_,ret,_,_,path,_,_⟩ := out
  refine (roleTxSpan hand).trans ((scrubTxSpan hb input).trans
    (Span.trans ?_ (firstLaunchTxSpan path)))
  exact ret.protectedSteps.map fun _ _ _ _ _ h =>
    txLaunchOf (Wipe.preserve h.1).1 h.1.tracked.quiet.2.2 (Wipe.preserve h.1).2

theorem Installed.transmit (out : Installed w e sig b up i x j y)
    (hb : Booted pin w e b) (cq : BootCq e sig b i x) (words : TxWords x.cpu.external 0) :
    BootCq e sig b j y ∧ TxWords y.cpu.external 0 :=
  ⟨cq.through hb (out.txSpan hb) (fun _ step => ⟨(Passive.empty step.1.1).noTx,.dma step.1.2⟩),
    words.frame (out.txWordFrame hb.1)⟩

theorem firstHardware (hb : Booted pin w e b) (first : Kernel.Proofs.Checked.FirstUser (traceWith e sig b) i)
    (live : ¬ Tx.nicOffline KernelLinkMap.pinned (traceWith e sig b i)) :
    DmaRun.Hardware (traceWith e sig b i).nic.dev := by
  obtain ⟨_,chosen,_,_⟩ := fromStartup hb (adminStartup hb (RunGuardCold.adminPath hb sig)).toPrefix first
  obtain ⟨flag,_,_,out,_⟩ := chosen.2.landing
  cases flag with
  | false => exact (live out.status.1).elim
  | true => exact ((DmaRun.online_iff _).mp (out.status.2.mp rfl).1).2

theorem hostBootCq (hb : Booted pin w e b) (host : PortCodec.AtHost w e sig b i x j y) :
    BootCq e sig b j y := by
  have tx := (host.before hb).1
  refine ⟨tx,fun _ => EgressRun.CqRing.init (fun a ha => host.call.zero a ?_) tx.idle.2.2.1⟩
  unfold EgressRun.CqBytes Direct.Window at ha
  unfold Direct.Window
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem quietFramePersistent {a d z : Ena.Device}
    (kind : d = a ∨ ∃ up, a.ctrl.pendingEvents ≠ [] ∧ d = DmaRun.drained a up)
    (frame : DmaRun.RxFrame d z) : NicBar.persistent z = NicBar.persistent a := by
  have same := congrArg NicBar.persistent frame.same
  have stable : NicBar.persistent d = NicBar.persistent a := by
    rcases kind with rfl | ⟨_,_,rfl⟩ <;> rfl
  exact same.trans stable

omit [Kernel.Proofs.NetworkConfig] in
open Kernel.Proofs.Checked.Ena RunSecurity in
theorem quietPersistent {o : StepObs} (old : RunService.QuietDevice x.nic.dev)
    (edge : Edge e sig i x y o)
    (empty : o.mmioWrites = []) : NicBar.persistent y.nic.dev = NicBar.persistent x.nic.dev := by
  obtain ⟨t,_,rfl,rfl⟩ := retired_iff.mp edge
  let u := raiseSignal (sig i) x
  let input := e.nicInput u.stepNum
  let io := applyBar0Writes u.nic.cfg u.nic.dev t.external.ram input
  have same : u.nic = x.nic := (raised_fields _ _).1
  have pre : RunService.QuietDevice u.nic.dev := by rw [same]; exact old
  obtain ⟨_,d,kind,kept⟩ :=
    DmaRun.quiet_io u.nic.cfg u.nic.dev t.external.ram input empty (.inl pre.groups) pre.toBootIdle
  have async := DmaRun.async_frame u.nic.cfg io.nic io.ram (e.rxFrames u.stepNum) input
  have post := quietFramePersistent kind (kept.trans async)
  exact post.trans (congrArg (fun n => NicBar.persistent n.dev) same)

omit [Kernel.Proofs.NetworkConfig] in
theorem quietPersistentSpan {K : Check} (old : RunService.QuietDevice x.nic.dev)
    (dma : x.nic.cfg.dma = c6iMetalLayout.nicDma) (path : Span e sig K i x j y)
    (empty : ∀ {l a c o}, K l a c o → o.mmioWrites = []) :
    NicBar.persistent y.nic.dev = NicBar.persistent x.nic.dev := by
  have all := path.fold (fun _ z => z.nic.cfg.dma = c6iMetalLayout.nicDma ∧
      RunService.QuietDevice z.nic.dev ∧ NicBar.persistent z.nic.dev = NicBar.persistent x.nic.dev)
    ⟨dma,old,rfl⟩ fun _ _ _ _ pre edge chk =>
      ⟨by rw [edge.timing.2.2.1,pre.1],pre.2.1.edge pre.1 edge (empty chk),
        (quietPersistent pre.2.1 edge (empty chk)).trans pre.2.2⟩
  exact all.2.2

end Kernel.Proofs.Direct.Assembly.Slice
