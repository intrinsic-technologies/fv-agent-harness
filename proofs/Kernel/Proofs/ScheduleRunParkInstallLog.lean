import Kernel.Proofs.ProcessRingsStep
import Kernel.Proofs.ScheduleRunParkInstallJournal
import Kernel.Proofs.ScheduleRunParkLanding
import Kernel.Proofs.NicBarNetProtected
import Kernel.Proofs.RunServiceVisit
import Kernel.Proofs.AssemblyLeafPlan

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions

open Schedule (Logged ChangeDetail StartDetail)
open SlotModel (KernelChecked KernelState KernelHandler KernelInterruption)
open SlotModel.Schedule (current)
open SlotModel.SysTransition (slotNum NoRowChange)
open NetRun.DenialVisit (Widen PassiveBytes PassiveSite rowFileBytes)
open Direct.LoaderBoundary (Avoids)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 440000
set_option pp.structureInstances false

def ParkAccounts (p : Addr) : Prop :=
  Window 0x20d1f4 4 p ∨ SlotModel.NanoTime.Sys.clockBytes p ∨
    NetRun.BudgetBytes p ∨ Window 0x62a9e0 2 p

def ParkPublished (e : PlatformEnv) (sig : SignalSchedule) (k : Nat)
    (x y : PlatformState) : Prop :=
  ∃ i : Fin 16, x.cpu.RIP = 0x201fba ∧ x.cpu.GPR[14] = slotNum i ∧
    storesAt e (raiseSignal (sig k) x) = (Write.store 0x20d1f0 ((slotNum i).setWidth 32)).journal ∧
    current y.cpu.external = (slotNum i).setWidth 32

structure ParkInstallEffect (e : PlatformEnv) (sig : SignalSchedule) (k : Nat)
    (x y : PlatformState) (o : StepObs) : Prop where
  rows : NoRowChange x y
  rx : x.cpu.RIP ≠ FsRun.lm.rxCopyEntryPc
  accounts : Frame ParkAccounts x.cpu.external y.cpu.external
  source : (Frame PassiveBytes x.cpu.external y.cpu.external ∧
    ((∃ w, KernelInterruption w e sig k x y o) ∨
      Avoids PassiveBytes (storesAt e (raiseSignal (sig k) x)))) ∨ ParkPublished e sig k x y

def ParkInstallTick (e : PlatformEnv) (sig : SignalSchedule) (P : Check) : Check :=
  fun k x y o => Logged e sig P k x y o ∧ ParkInstallEffect e sig k x y o

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i k j n : Nat}
  {b x y : PlatformState} {o : StepObs} {P Q : Check} {R : Resume.Post} {v : Fin 16}
  {a : View} {post : View → Prop}

omit [Kernel.Proofs.NetworkConfig] in
theorem parkRowInput {q : Addr} (hp : BootRows q) : Inputs q :=
  Registry.PC.Journal.kept_input (.inr (rowFileBytes hp))

theorem ParkInstallEffect.normal (rows : NoRowChange x y) (rx : x.cpu.RIP ≠ FsRun.lm.rxCopyEntryPc)
    (fr : Frame PassiveBytes x.cpu.external y.cpu.external)
    (src : (∃ w, KernelInterruption w e sig k x y o) ∨
      Avoids PassiveBytes (storesAt e (raiseSignal (sig k) x))) :
    ParkInstallEffect e sig k x y o :=
  ⟨rows,rx,fr.mono (fun _ hp => .inr hp),.inl ⟨fr,src⟩⟩

theorem ParkInstallEffect.pause (hw : valid w)
    (s : KernelInterruption w e sig k x y o) (rx : x.cpu.RIP ≠ FsRun.lm.rxCopyEntryPc) :
    ParkInstallEffect e sig k x y o :=
  .normal (.kernel (.inl s) (s.stable.mono fun _ hp => Inputs.stable hw (parkRowInput hp)) (.inl s))
    rx (s.stable.mono fun _ hp => Inputs.stable hw (PassiveBytes.input hp)) (.inl ⟨w,s⟩)

theorem ParkInstallEffect.clean (ha : SlotModel.Ready w e x)
    (clear : ¬ Resume.Pending (raiseSignal (sig k) x)) (rx : x.cpu.RIP ≠ FsRun.lm.rxCopyEntryPc)
    (fr : Frame (Resume.StableByte w) x.cpu.external y.cpu.external)
    (empty : storesAt e (raiseSignal (sig k) x) = []) :
    ParkInstallEffect e sig k x y o :=
  .normal (.issue ha clear (fr.mono fun _ hp => Inputs.stable ha.world (parkRowInput hp))
      (by intro p v mem; rw [empty] at mem; contradiction))
    rx (fr.mono fun _ hp => Inputs.stable ha.world (PassiveBytes.input hp))
    (.inr (by rw [empty]; exact .nil))

theorem ParkInstallTick.ofKernel
    (s : ScanLog.KernelTick (Widen Registry.PC.Journal.kept) w e sig k x y o) :
    ParkInstallTick e sig (KernelChecked w e sig) k x y o := by
  refine ⟨Logged.ordinary ⟨⟨s.kernel,s.safe,
    s.frame.mono (fun _ hp => .inl (.inl hp)),s.frame.mono (fun _ hp => .inl (.inr hp)),
    s.mxcsr,s.control⟩,s.skip⟩,
      .normal (.kernel s.kernel (s.frame.mono fun _ row => .inl (.inr (rowFileBytes row)))
        (s.stores.imp_right fun log p v mem row => log.2 p v mem (.inl (.inr (rowFileBytes row)))))
        s.rx (s.frame.mono fun _ hp => .inr hp) ?_⟩
  exact s.stores.imp (fun irq => ⟨w,irq⟩) (fun log => log.mono fun _ hp => .inr hp)

theorem ParkInstallTick.follow (handler : KernelHandler w e sig)
    (h : SlotModel.Ready w e b) (s : KernelState b)
    (proof : ParkInstallCert n a post) (mt : Matches a (view b)) :
    Resume.PlanCost e sig (ParkInstallTick e sig (KernelChecked w e sig)) n i b
      (fun _ c => SlotModel.Ready w e c ∧ KernelState c ∧ SlotModel.Kept b c ∧
        SlotModel.DataKept b c ∧ ∃ y, post y ∧ Matches y (view c)) := by
  have plan := ScanLog.followKernel (k := i) handler h s
    (Widen.input (fun _ hp => Registry.PC.Journal.kept_input hp)) proof mt
  apply (plan.map (Q := ParkInstallTick e sig (KernelChecked w e sig))
    fun _ _ _ _ _ t => ParkInstallTick.ofKernel t).weaken
  rintro _ _ ⟨ready,kernel,keep,data,_,out⟩
  exact ⟨ready,kernel,keep,data,out⟩

theorem ParkInstallTick.followScan (handler : KernelHandler w e sig)
    (h : SlotModel.Ready w e b) (s : KernelState b)
    (proof : ScanLog.Cert n a post) (mt : Matches a (view b)) :
    Resume.PlanCost e sig (ParkInstallTick e sig (KernelChecked w e sig)) n i b
      (fun _ c => SlotModel.Ready w e c ∧ KernelState c ∧ SlotModel.Kept b c ∧
        SlotModel.DataKept b c ∧ ∃ y, post y ∧ Matches y (view c)) :=
  ParkInstallTick.follow handler h s (parkNarrow proof) mt

theorem ParkInstallTick.lift (plan : Resume.PlanCost e sig (ParkInstallTick e sig P) n k b R)
    (f : ∀ {l a d r}, P l a d r → Q l a d r) :
    Resume.PlanCost e sig (ParkInstallTick e sig Q) n k b R :=
  plan.map fun _ _ _ _ _ h => ⟨⟨⟨f h.1.1.1,h.1.1.2⟩,h.1.2⟩,h.2⟩

theorem ParkInstallTick.start
    (plan : Resume.PlanCost e sig (ParkInstallTick e sig (KernelChecked w e sig)) n k b R) :
    Resume.PlanCost e sig (ParkInstallTick e sig (StartDetail w e sig)) n k b R :=
  ParkInstallTick.lift plan StartDetail.kernel

theorem ParkInstallTick.log (path : Span e sig (ParkInstallTick e sig P) k x j y) :
    Span e sig (Logged e sig P) k x j y :=
  path.map fun _ _ _ _ _ h => h.1

theorem ParkInstallTick.span (path : Span e sig (ParkInstallTick e sig P) k x j y) :
    Span e sig P k x j y :=
  Logged.span (ParkInstallTick.log path)

theorem ParkInstallTick.mxcsr (path : Span e sig (ParkInstallTick e sig P) k x j y)
    (ok : FxState.ValidMXCSR x.cpu.MXCSR) : FxState.ValidMXCSR y.cpu.MXCSR :=
  Logged.mxcsr (ParkInstallTick.log path) ok

theorem ParkInstallTick.checks
    (s : ParkInstallTick e sig (ChangeDetail w e sig v) k x y o)
    (hw : valid w) (env : EnvValid c6iMetalLayout e) (edge : Edge e sig k x y o) :
    Assembly.Slice.StrongTick w e sig b k x y o ∧ RunService.GuardedCpu w e sig k x y o :=
  ⟨parkChangeChecks env edge s.1,RunService.GuardedCpu.recordedChange hw env s.1⟩

theorem ParkInstallTick.site
    (s : ParkInstallTick e sig (ChangeDetail w e sig v) k
      (traceWith e sig b k) (traceWith e sig b (k+1)) (obsWith e sig b k))
    (hb : Booted pin w e b)
    (edge : Edge e sig k (traceWith e sig b k) (traceWith e sig b (k+1)) (obsWith e sig b k)) :
    PassiveSite e sig b k := by
  obtain ⟨access,stores⟩ := NetRun.visit_guard (i := v) hb rfl edge (.inl s.1.1.1)
  exact ⟨fun _ pc => (s.2.rx pc).elim,
    .inr (.inr ⟨NetRun.kernel_gap s.1.1.1.check.priv.1,fun _ => access⟩),stores,
    (s.2.accounts.mono fun _ hp => .inr (.inr hp)),s.2.rows.actual⟩

end Kernel.Proofs.Direct.RunGuardCold
