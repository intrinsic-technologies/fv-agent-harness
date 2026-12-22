import Kernel.Proofs.ScheduleRunRoundPop
import Kernel.Proofs.UserRunPrior
import Kernel.Proofs.ScheduleRunJournalFollow

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.Schedule
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Proofs.Direct.Schedule
open Kernel.Proofs.Direct.SlotModel.SysTransition (slotNum)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 320000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {k l first d : Nat} {b c : PlatformState} {ret : Addr} {v i : Fin 16}

theorem prior_of_scan (path : Span e sig (KernelChecked w e sig) k b l c)
    (later : k < l) : UserRun.Prior sig l c := by
  cases path with
  | zero => omega
  | snoc _ _ step => exact UserRun.Prior.kernel step

structure ScanFrame (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (l : Nat) (b c : PlatformState) : Prop where
  ready : Ready w e c
  kernel : KernelState c
  kept : Kept b c
  data : DataKept b c
  prior : UserRun.Prior sig l c
  frame : Frame OutsideScan b.cpu.external c.cpu.external
  preserved : ∀ u, Preserved u b.cpu.external c.cpu.external

theorem ScanFrame.held (s : ScanFrame w e sig l b c) (u : Fin 16) :
    Frame (HeldBytes u) b.cpu.external c.cpu.external :=
  s.frame.mono fun _ hp => OutsideScan.held hp

theorem ScanFrame.cur (s : ScanFrame w e sig l b c) : current c.cpu.external = current b.cpu.external :=
  s.frame.load (n := 32) scan_current

theorem ScanFrame.owner_eq (s : ScanFrame w e sig l b c) : owner c.cpu.external = owner b.cpu.external :=
  s.frame.load (n := 32) scan_owner

theorem ScanFrame.selected (s : ScanFrame w e sig l b c) (sel : Selected w e i b)
    (path : Span e sig (KernelChecked w e sig) k b l c) : Selected w e i c :=
  ⟨s.ready,s.kernel,sel.system.transfer s.kept.regs,
    s.ready.image sel.image ((s.held i).mono fun _ hp => .inl hp),
    s.kept.root.trans sel.root,KernelChecked.memory path sel.ready s.ready s.kept sel.memory,
    by rw [s.data.debugctl]; exact sel.off⟩

theorem ScanFrame.ofBlock (start : Ready w e b)
    (path : Span e sig (KernelChecked w e sig) k b l c) (later : k < l)
    (ready : Ready w e c) (kernel : KernelState c) (kept : Kept b c) (data : DataKept b c)
    (fr : Frame OutsideScan b.cpu.external c.cpu.external) : ScanFrame w e sig l b c :=
  ⟨ready,kernel,kept,data,prior_of_scan path later,fr,fun _ =>
    Preserved.kernel path start ready (fr.mono fun _ hp => OutsideScan.held hp)⟩

theorem try_logged (env : EnvValid c6iMetalLayout e) (h : Ready w e b) (s : KernelState b)
    (enter : RoundEntry ret (view b)) (seed : scanFirst b.cpu.external = first) :
    Resume.PlanCost e sig (Logged e sig (KernelChecked w e sig))
      (20 + roundCost first b.cpu.external 16 0) k b (fun l c =>
        ScanFrame w e sig l b c ∧ Tried false first 0 ret (view c)) := by
  have cert := Registry.PC.Journal.Checked.SlotModel.Schedule.try_round enter seed
  apply (Logged.follow (i := k) (kernelHandler env) h s cert (.refl _)).history.weaken
  rintro l c ⟨path,lo,hc,sc,kept,data,y,⟨out,fr⟩,mt⟩
  exact ⟨ScanFrame.ofBlock h (Logged.span path) (by omega) hc sc kept data
    (fr.trans (mt.mem.mono fun _ hp => hp.1)),out.matched mt⟩

structure PickedAt (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (i v : Fin 16) (ret : Addr) (l : Nat) (b c : PlatformState) : Prop
    extends ScanFrame w e sig l b c where
  source : Selected w e i c
  back : ScanReturn false ret (slotNum v) (view c)
  live : stateWord c.cpu.external v = 1

theorem scan_logged (env : EnvValid c6iMetalLayout e) (sel : Selected w e i b)
    (enter : RoundEntry ret (view b)) (seed : scanFirst b.cpu.external = first)
    (r : RunAt first 0 d v b.cpu.external) :
    Resume.PlanCost e sig (Logged e sig (KernelChecked w e sig)) (scanSteps d) k b
      (fun l c => PickedAt w e sig i v ret l b c) := by
  have cert := Registry.PC.Journal.Checked.SlotModel.Schedule.scan_to_slot enter seed r
  apply (Logged.follow (i := k) (kernelHandler env) sel.ready sel.kernel cert (.refl _)).history.weaken
  rintro l c ⟨path,lo,hc,sc,kept,data,y,⟨out,fr⟩,mt⟩
  have f : Frame OutsideScan b.cpu.external c.cpu.external := fr.trans (mt.mem.mono fun _ hp => hp.1)
  have later : k < l := by unfold scanSteps at lo; omega
  have p := ScanFrame.ofBlock sel.ready (Logged.span path) later hc sc kept data f
  exact ⟨p,p.selected sel (Logged.span path),out.matched mt,(r.frame f).run⟩

theorem scan_self (env : EnvValid c6iMetalLayout e) (sel : Selected w e i b)
    (enter : RoundEntry ret (view b)) (cur : current b.cpu.external = (slotNum i).setWidth 32)
    (skip : ∀ u : Fin 16, u ≠ i → skipWord b.cpu.external u)
    (run : stateWord b.cpu.external i = 1) :
    Resume.PlanCost e sig (Logged e sig (KernelChecked w e sig)) 218 k b
      (fun l c => PickedAt w e sig i i ret l b c) :=
  scan_logged (d := 15) env sel enter (scanFirst.slot cur) (.self skip run)

end Kernel.Proofs.Direct.SlotModel.Schedule
