import Kernel.Proofs.ScheduleRunPeerLoad
import Kernel.Proofs.ScheduleRunLogInstall
import Kernel.Proofs.ScheduleRunRoundDrive

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.Schedule
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Proofs.Direct.Schedule
open Kernel.Proofs.Direct.ProcessRun (fieldAddr)
open Kernel.Proofs.Direct.SlotModel.SysTransition (slotNum)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k l d first : Nat}
  {a b c : PlatformState} {i u v : Fin 16} {addr ret : Addr}

structure PeerChanged (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (u v : Fin 16) (ret addr : Addr) (l : Nat) (b c : PlatformState) : Prop where
  selected : Selected w e v c
  atRestore : AtRestore v c.cpu.external (view c)
  outer : memLoad c.cpu.external 0x123ff48 64 = ret
  frame : Frame (ChangeBytes u) b.cpu.external c.cpu.external
  preserved : ∀ t, Preserved t b.cpu.external c.cpu.external
  ordinary : UserAccess.OrdinaryData c.cpu
  fs : Get_Segment_Base c.cpu.FS = .ok addr
  gs : Get_Segment_Base c.cpu.GS = .ok 0
  saved : FxState.ValidSlot c.cpu.external u
  mxcsr : FxState.ValidMXCSR c.cpu.MXCSR
  prior : UserRun.Prior sig l c

theorem peer_finish (env : EnvValid c6iMetalLayout e) (sel : Selected w e i b)
    (word : memLoad b.cpu.external 0x123ff48 64 = ret)
    (path : Span e sig (ChangeDetail w e sig u) k b l c)
    (early : PeerLoad w e u v b a) (res : Loaded w e v addr a c)
    (mx : FxState.ValidMXCSR c.cpu.MXCSR) (prior : UserRun.Prior sig l c) :
    PeerChanged w e sig u v ret addr l b c := by
  have fr : Frame (ChangeBytes u) b.cpu.external c.cpu.external :=
    (early.frame.mono fun _ hp => BeforeLoad.change hp).trans (res.frame.mono fun _ hp => hp.install)
  have outside : Frame (NanoTime.outside w) b.cpu.external c.cpu.external :=
    path.fold (fun _ t => Frame (NanoTime.outside w) b.cpu.external t.cpu.external)
      (.refl _) fun _ _ _ _ prev _ step => prev.trans (step.outside env)
  have initial : Registry.BootMemory b.cpu.external :=
    ⟨⟨sel.image,sel.memory.holes,sel.memory.slots⟩,
      sel.memory.installed,fun p hp => sel.memory.trap p (.inr hp)⟩
  have tables : Frame BootPT.area b.cpu.external c.cpu.external :=
    fr.mono fun _ hp => ChangeBytes.held u (j := v) (.inl hp)
  have final := initial.frame (Registry.switch_boot_bytes res.ready.world tables outside)
  have post : Selected w e v c :=
    ⟨res.ready,res.kernel,res.system (sel.system.transfer early.kept.regs),final.image,res.root,
      final.slot res.ready.toBoundary,by rw [res.debugctl,early.data.debugctl]; exact sel.off⟩
  refine ⟨post,res.atRestore,(fr.load (n := 64) (ChangeBytes.outer u)).trans word,fr,
    fun t => ⟨fr.mono fun _ hp => ChangeBytes.held u hp,
      outside.mono (NanoTime.slot_outside sel.ready.world t)⟩,
    res.ordinary,res.fs,res.gs,?_,mx,prior⟩
  have eq : memLoad c.cpu.external (FxState.slot u + 24) 32 =
      memLoad a.cpu.external (FxState.slot u + 24) 32 :=
    res.frame.load (n := 32) (InstallBytes.field u (off := 24) (len := 4) (by decide))
  unfold FxState.ValidSlot
  rw [eq]
  exact early.saved

theorem peer_from_pick (env : EnvValid c6iMetalLayout e) (sel : Selected w e i b)
    (pick : ScanReturn false ret (slotNum v) (view b)) (prior : UserRun.Prior sig k b)
    (owned : owner b.cpu.external = (slotNum u).setWidth 32) (ne : u ≠ v)
    (diff : current b.cpu.external ≠ (slotNum v).setWidth 32)
    (mx : FxState.ValidMXCSR b.cpu.MXCSR) (fx : FxState.ValidSlot b.cpu.external v)
    (root : memLoad b.cpu.external (fieldAddr v 728) 64 = c6iMetalLayout.slotPml4 v)
    (fs : memLoad b.cpu.external (fieldAddr v 736) 64 = addr) (low : addr.toNat < 2^47) :
    Resume.PlanCost e sig (Logged e sig (ChangeDetail w e sig u)) 45 k b
      (fun l c => PeerChanged w e sig u v ret addr l b c) := by
  let post := fun (_ : Nat) (c : PlatformState) =>
    ∃ a, PeerLoad w e u v b a ∧ Loaded w e v addr a c ∧ FxState.ValidMXCSR c.cpu.MXCSR
  have plan : Resume.PlanCost e sig (Logged e sig (ChangeDetail w e sig u)) 45 k b post := by
    have early := prepare_peer (sig := sig) (k := k) env sel.ready sel.kernel pick owned ne mx
    refine (Logged.lift (Q := ChangeDetail w e sig u) early (fun step => .inl step)).bind
      (m := 27) ?_
    intro j a out
    have dest := out.target sel ne diff fx root fs low
    have last := install_slot_logged (sig := sig) (k := j) env out.ready out.kernel out.site dest
    apply (Logged.lift (Q := ChangeDetail w e sig u) last (fun step => .inr step)).weaken
    exact fun h => ⟨a,out,h⟩
  apply (carry_prior plan.history prior).weaken
  rintro l c ⟨⟨path,_,a,early,res,good⟩,now⟩
  exact peer_finish env sel pick.outer (Logged.span path) early res good now

theorem PeerChanged.extend (out : PeerChanged w e sig u v ret addr l a c)
    (pre : ScanFrame w e sig k b a) : PeerChanged w e sig u v ret addr l b c :=
  ⟨out.selected,out.atRestore,out.outer,
    (pre.frame.mono fun _ hp => (BeforeLoad.change hp).1).trans out.frame,
    fun t => ⟨(pre.held t).trans (out.preserved t).held,
      (pre.preserved t).slot.trans (out.preserved t).slot⟩,
    out.ordinary,out.fs,out.gs,out.saved,out.mxcsr,out.prior⟩

theorem peer_plan (env : EnvValid c6iMetalLayout e) (sel : Selected w e i b)
    (enter : RoundEntry ret (view b)) (seed : scanFirst b.cpu.external = first)
    (r : RunAt first 0 d v b.cpu.external)
    (owned : owner b.cpu.external = (slotNum u).setWidth 32) (ne : u ≠ v)
    (diff : current b.cpu.external ≠ (slotNum v).setWidth 32)
    (mx : FxState.ValidMXCSR b.cpu.MXCSR) (fx : FxState.ValidSlot b.cpu.external v)
    (root : memLoad b.cpu.external (fieldAddr v 728) 64 = c6iMetalLayout.slotPml4 v)
    (fs : memLoad b.cpu.external (fieldAddr v 736) 64 = addr) (low : addr.toNat < 2^47) :
    Resume.PlanCost e sig (Logged e sig (ChangeDetail w e sig u)) (scanSteps d + 45) k b
      (fun l c => PeerChanged w e sig u v ret addr l b c) := by
  have firstPlan := scan_logged (sig := sig) (k := k) env sel enter seed r
  refine (Logged.lift (Q := ChangeDetail w e sig u) firstPlan.history
    (fun step => .inl (.inl step))).bind (m := 45) ?_
  rintro j a ⟨path,_,pick⟩
  have fr : Frame (BeforeLoad u) b.cpu.external a.cpu.external :=
    pick.frame.mono fun _ hp => hp.1
  have image : Frame (FxState.Save.region v) b.cpu.external a.cpu.external :=
    fr.mono fun _ hp => BeforeLoad.peerBytes ne (.inr (.inl hp))
  have target := peer_from_pick (sig := sig) (k := j) env pick.source pick.back pick.prior
    (pick.owner_eq.trans owned) ne (by rw [pick.cur]; exact diff)
    (Logged.mxcsr path mx) (fx.frame image)
    ((fr.load (n := 64) (BeforeLoad.peerControl (off := 728) ne (by decide) (by decide))).trans root)
    ((fr.load (n := 64) (BeforeLoad.peerControl (off := 736) ne (by decide) (by decide))).trans fs) low
  exact target.weaken fun post => post.extend pick.toScanFrame

end Kernel.Proofs.Direct.SlotModel.Schedule
