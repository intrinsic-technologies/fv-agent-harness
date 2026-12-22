import Kernel.Proofs.ScheduleRunRoundChoose
import Kernel.Proofs.ScheduleRunRoundDrive

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.Schedule
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Proofs.Direct.Schedule
open Kernel.Proofs.Direct.SlotModel.SysTransition (slotNum)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 310000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {k l : Nat} {a b c : PlatformState} {ret : Addr} {i v : Fin 16}

structure SameSlot (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (i : Fin 16) (ret : Addr) (l : Nat) (b c : PlatformState) : Prop
    extends ScanFrame w e sig l b c where
  selected : Selected w e i c
  atRestore : AtRestore i c.cpu.external (view c)
  outer : memLoad c.cpu.external 0x123ff48 64 = ret
  active : stateWord c.cpu.external i = 1
  mxcsr : FxState.ValidMXCSR b.cpu.MXCSR → FxState.ValidMXCSR c.cpu.MXCSR

theorem keep_owner (env : EnvValid c6iMetalLayout e) (sel : Selected w e i b)
    (h : ScanReturn false ret (slotNum i) (view b))
    (owned : owner b.cpu.external = (slotNum i).setWidth 32)
    (cur : current b.cpu.external = (slotNum i).setWidth 32)
    (run : stateWord b.cpu.external i = 1) :
    Resume.PlanCost e sig (Logged e sig (KernelChecked w e sig)) 10 k b
      (fun l c => SameSlot w e sig i ret l b c ∧ Frame Inputs b.cpu.external c.cpu.external) := by
  have cert := Registry.PC.Journal.Checked.SlotModel.Schedule.same_root h owned cur
  apply (sel.followLogged (k := k) (sig := sig) env cert (.refl _)
    (fun _ out => by rw [out.ram]; exact Frame.refl _)).history.weaken
  rintro l c ⟨path,lo,sc,kept,data,y,out,mt⟩
  have fr : Frame Inputs b.cpu.external c.cpu.external := by
    have same := mt.mem
    rw [out.ram] at same
    exact same
  have full := ScanFrame.ofBlock sel.ready (Logged.span path) (by omega)
    sc.ready sc.kernel kept data (fr.mono fun _ hp => hp.1)
  exact ⟨⟨full,sc,out.matched mt,(full.frame.load (n := 64) scan_outer).trans h.outer,
    (stateWord.frame fr i).trans run,Logged.mxcsr path⟩,fr⟩

theorem self_to_restore (env : EnvValid c6iMetalLayout e) (sel : Selected w e i b)
    (enter : RoundEntry ret (view b)) (cur : current b.cpu.external = (slotNum i).setWidth 32)
    (owned : owner b.cpu.external = (slotNum i).setWidth 32)
    (skip : ∀ u : Fin 16, u ≠ i → skipWord b.cpu.external u)
    (run : stateWord b.cpu.external i = 1) :
    Resume.PlanCost e sig (Logged e sig (KernelChecked w e sig)) 228 k b
      (fun l c => SameSlot w e sig i ret l b c) := by
  have start := scan_self (sig := sig) (k := k) env sel enter cur skip run
  refine start.history.bind (m := 10) ?_
  rintro j a ⟨pre,startLe,pick⟩
  apply (keep_owner (sig := sig) (k := j) env pick.source pick.back
    (pick.owner_eq.trans owned) (pick.cur.trans cur) pick.live).history.weaken
  rintro l c ⟨post,lo,back,_⟩
  have path := pre.trans post
  have frame := pick.frame.trans back.frame
  have full := ScanFrame.ofBlock sel.ready (Logged.span path) (by omega)
    back.ready back.kernel (pick.kept.trans back.kept) (pick.data.trans back.data) frame
  exact ⟨full,back.selected,back.atRestore,back.outer,back.active,Logged.mxcsr path⟩

theorem load_unowned (env : EnvValid c6iMetalLayout e) (h : Ready w e b) (s : KernelState b)
    (p : ScanReturn false ret (slotNum v) (view b))
    (empty : owner b.cpu.external = 0xffffffff) :
    Resume.PlanCost e sig (Logged e sig (KernelChecked w e sig)) 13 k b
      (fun l c => ScanFrame w e sig l b c ∧ LoadSite v c ∧
        memLoad c.cpu.external 0x123ff48 64 = ret) := by
  have cert := Registry.PC.Journal.Checked.SlotModel.Schedule.owner_empty p empty
  apply (Logged.follow (i := k) (kernelHandler env) h s cert (.refl _)).history.weaken
  rintro l c ⟨path,lo,hc,sc,kept,data,y,call,mt⟩
  have fr : Frame OutsideScan b.cpu.external c.cpu.external :=
    (call_scan_frame call).trans (mt.mem.mono fun _ hp => hp.1)
  exact ⟨ScanFrame.ofBlock h (Logged.span path) (by omega) hc sc kept data fr,
    load_site call mt,(fr.load (n := 64) scan_outer).trans p.outer⟩

end Kernel.Proofs.Direct.SlotModel.Schedule
