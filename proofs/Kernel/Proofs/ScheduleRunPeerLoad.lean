import Kernel.Proofs.ScheduleRunPeerSave
import Kernel.Proofs.ScheduleRunJournalFollow
import Kernel.Proofs.ScheduleRunRoundChoose

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.Schedule
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Proofs.Direct.Schedule
open Kernel.Proofs.Direct.ProcessRun (fieldAddr)
open Kernel.Proofs.Direct.SlotModel.SysTransition (slotNum)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 340000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k l : Nat}
  {a b c : PlatformState} {u v i : Fin 16} {p addr ret : Addr}

structure PeerLoad (w : InitialWorld) (e : PlatformEnv) (u v : Fin 16)
    (b c : PlatformState) : Prop where
  ready : Ready w e c
  kernel : KernelState c
  kept : Kept b c
  data : DataKept b c
  site : LoadSite v c
  frame : Frame (BeforeLoad u) b.cpu.external c.cpu.external
  saved : FxState.ValidSlot c.cpu.external u

theorem PeerLoad.extend (post : PeerLoad w e u v a c)
    (keep : Kept b a) (data : DataKept b a)
    (fr : Frame OutsideScan b.cpu.external a.cpu.external) :
    PeerLoad w e u v b c :=
  ⟨post.ready,post.kernel,keep.trans post.kept,data.trans post.data,post.site,
    (fr.mono fun _ hp => hp.1).trans post.frame,post.saved⟩

theorem save_to_peer (env : EnvValid c6iMetalLayout e)
    (ready : Ready w e b) (kernel : KernelState b)
    (loc : Saving u v b) (mx : FxState.ValidMXCSR b.cpu.MXCSR) :
    Resume.PlanCost e sig (Logged e sig (SaveCheck w e sig u)) 4 k b
      (fun _ c => PeerLoad w e u v b c) := by
  refine (save_pair_logged (k := k) env ready kernel loc).bind (m := 2) ?_
  rintro l a ⟨ha,sa,ka,da,back⟩
  have stack : (view b).regs[4] = 0x123ff18 := loc.sp
  have sp : (view a).regs[4] = 0x123ff20 := by rw [back.sp,stack]; rfl
  have proof := Registry.PC.Journal.Checked.SlotModel.Schedule.restore_call back.pc sp
    ((back.keep 15 (by decide) (by decide)).trans loc.dst) (loc.saved.afterRet back.keep)
  have plan := Logged.follow (i := l) (sig := sig) (kernelHandler env) ha sa proof (.refl _)
  apply (Logged.lift (Q := SaveCheck w e sig u) plan (fun step => .inl step)).weaken
  rintro _ c ⟨hc,sc,kc,dc,_,call,mt⟩
  have done : Frame OutsideScan a.cpu.external c.cpu.external :=
    (call_scan_frame call).trans (mt.mem.mono fun _ hp => hp.1)
  refine ⟨hc,sc,ka.trans kc,da.trans dc,load_site call mt,?_,(back.valid mx).frame (done.mono ?_)⟩
  · exact (back.frame.mono fun _ hp => ⟨hp.1.1,hp.2⟩).trans (done.mono fun _ hp => hp.1)
  · intro p hp
    have := FxState.Save.region_bounds u hp
    exact ⟨.inl (FxState.Save.region_workspace u hp),by unfold Window; omega⟩

theorem prepare_peer (env : EnvValid c6iMetalLayout e)
    (ready : Ready w e b) (kernel : KernelState b)
    (p : ScanReturn false ret (slotNum v) (view b))
    (owned : owner b.cpu.external = (slotNum u).setWidth 32) (ne : u ≠ v)
    (mx : FxState.ValidMXCSR b.cpu.MXCSR) :
    Resume.PlanCost e sig (Logged e sig (SaveCheck w e sig u)) 18 k b
      (fun _ c => PeerLoad w e u v b c) := by
  have cert := Registry.PC.Journal.Checked.SlotModel.Schedule.save_before_load p owned ne
  have first := Logged.follow (i := k) (sig := sig) (kernelHandler env) ready kernel cert (.refl _)
  refine (Logged.lift (Q := SaveCheck w e sig u) first.history
    (fun step => .inl step)).bind (m := 4) ?_
  rintro l a ⟨path,_,ha,sa,ka,da,_,⟨call,dst⟩,mt⟩
  have fr : Frame OutsideScan b.cpu.external a.cpu.external :=
    (call_scan_frame call).trans (mt.mem.mono fun _ hp => hp.1)
  apply (save_to_peer (sig := sig) (k := l) env ha sa (saving_site call dst mt)
    (Logged.mxcsr path mx)).weaken
  exact fun post => post.extend ka da fr

omit [Kernel.Proofs.NetworkConfig] in
theorem BeforeLoad.peerBytes (ne : u ≠ v) (hp : RoleLoader.ContextRegion v p) :
    BeforeLoad u p :=
  .change (ChangeBytes.context (Ne.symm ne) hp)

omit [Kernel.Proofs.NetworkConfig] in
theorem BeforeLoad.peerControl {off : Nat} (ne : u ≠ v) (lo : 728 ≤ off) (hi : off + 8 ≤ 744) :
    Inside (BeforeLoad u) (fieldAddr v off) 8 := by
  have inner := InstallBytes.field v (off := off) (len := 8) (by omega)
  refine ⟨inner.1,inner.2.1,fun q h1 h2 => BeforeLoad.peerBytes ne (.inl (.inr ?_))⟩
  rw [Direct.ProcessRun.field_nat _ (off := off) (by omega)] at h1 h2
  unfold Window
  rw [RoleLoader.proc_nat]
  omega

theorem PeerLoad.target (out : PeerLoad w e u v b c) (sel : Selected w e i b)
    (ne : u ≠ v) (diff : current b.cpu.external ≠ (slotNum v).setWidth 32)
    (fx : FxState.ValidSlot b.cpu.external v)
    (root : memLoad b.cpu.external (fieldAddr v 728) 64 = c6iMetalLayout.slotPml4 v)
    (fs : memLoad b.cpu.external (fieldAddr v 736) 64 = addr) (low : addr.toNat < 2^47) :
    LoadTarget v addr c.cpu.external := by
  have image : Frame (FxState.Save.region v) b.cpu.external c.cpu.external :=
    out.frame.mono fun _ hp => BeforeLoad.peerBytes ne (.inr (.inl hp))
  have same : current c.cpu.external = current b.cpu.external :=
    out.frame.load (n := 32) (BeforeLoad.current u)
  exact ⟨fx.frame image,Protected.supervisor (sel.image.slots v).supervisor out.kept.tables,
    by rw [same]; exact diff,
    (out.frame.load (n := 64) (BeforeLoad.peerControl (off := 728) ne (by decide) (by decide))).trans root,
    (out.frame.load (n := 64) (BeforeLoad.peerControl (off := 736) ne (by decide) (by decide))).trans fs,low⟩

end Kernel.Proofs.Direct.SlotModel.Schedule
