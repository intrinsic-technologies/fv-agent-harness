import Kernel.Proofs.ProcessSwitchLoadFx
import Kernel.Proofs.ScheduleRunParkChoice

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessSwitch
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open RunGuardCold Schedule
open SlotModel (Ready KernelState KernelChecked Kept DataKept Selected kernelHandler)
open SlotModel.Schedule (AtCall PeerLoad PeerChanged Loaded load_site owner current OutsideScan
  saving_site call_scan_frame carry_prior StartupBytes peer_finish)
open SlotModel.SysTransition (slotNum)
open ProcessRun (fieldAddr)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 650000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {k : Nat} {b : PlatformState} {u v i : Fin 16} {ret addr : Addr}

private theorem savePair (env : EnvValid c6iMetalLayout e)
    (ready : Ready w e b) (kernel : KernelState b) (loc : SlotModel.Schedule.Saving u v b) :
    Resume.PlanCost e sig (ParkInstallTick e sig (SaveCheck w e sig u)) 2 k b (fun _ c =>
      Ready w e c ∧ KernelState c ∧ SlotModel.Kept b c ∧ SlotModel.DataKept b c ∧
      SavedReturn u (view b) 0x201f88 b.cpu.MXCSR (view c) ∧ SavedSimd u b c.cpu.external) := by
  refine (savePlan (k := k) (i := u) env ready kernel loc.pc loc.src).bind (m := 1) ?_
  rintro l a ⟨lanes,ha,sa,ka,da,ip,regs,fr⟩
  have pos : a.cpu.GPR[4] = 0x123ff18 := by rw [regs,loc.sp]
  have area := savedStack (a := 0x123ff18) u (by decide) (by decide)
  have stack : Inside Inputs a.cpu.GPR[4] 8 := by rw [pos]; exact area.mono fun _ hp => hp.1
  have rd : memLoad a.cpu.external a.cpu.GPR[4] 64 = 0x201f88 := by
    rw [pos,fr.load (n := 64) area,loc.word]
  refine (parkInstallRet (sig := sig) (k := l) (P := SaveCheck w e sig u) SaveLog.pause SaveLog.ret
    env ha sa ip2074b4 ip (by decide) (by decide) stack rd (by decide)).weaken ?_
  intro _ c back
  have mem : Frame Inputs a.cpu.external c.cpu.external :=
    back.stable.mono fun _ => Inputs.stable back.ready.world
  have live := lanes.frame (mem.mono fun _ hp => .inl (FxState.Save.region_workspace u hp))
  have eq : a.cpu.GPR = (view b).regs := regs
  exact ⟨back.ready,back.kernel,ka.trans back.kept,da.trans back.data,
    ⟨back.pc,back.sp.trans (by rw [eq]),eq ▸ back.keep,fr.trans (mem.mono fun _ hp => hp.1),
      live.mxcsr⟩,live⟩

private theorem saveToPeer (env : EnvValid c6iMetalLayout e)
    (ready : Ready w e b) (kernel : KernelState b)
    (loc : SlotModel.Schedule.Saving u v b) (mx : FxState.ValidMXCSR b.cpu.MXCSR) :
    Resume.PlanCost e sig (ParkInstallTick e sig (SaveCheck w e sig u)) 4 k b
      (fun _ c => PeerLoad w e u v b c ∧ SavedSimd u b c.cpu.external) := by
  refine (savePair (k := k) env ready kernel loc).bind (m := 2) ?_
  rintro l a ⟨ha,sa,ka,da,back,live⟩
  have stack : (view b).regs[4] = 0x123ff18 := loc.sp
  have sp : (view a).regs[4] = 0x123ff20 := by rw [back.sp,stack]; rfl
  have proof := ScanLog.Checked.SlotModel.Schedule.restore_call back.pc sp
    ((back.keep 15 (by decide) (by decide)).trans loc.dst) (loc.saved.afterRet back.keep)
  have plan := ParkInstallTick.followScan (i := l) (sig := sig) (kernelHandler env) ha sa proof (.refl _)
  apply (ParkInstallTick.lift (Q := SaveCheck w e sig u) plan (fun step => .inl step)).weaken
  rintro _ c ⟨hc,sc,kc,dc,_,call,mt⟩
  have done : Frame OutsideScan a.cpu.external c.cpu.external :=
    (call_scan_frame call).trans (mt.mem.mono fun _ hp => hp.1)
  have fx : Frame (FxState.Save.region u) a.cpu.external c.cpu.external := by
    apply done.mono
    intro p hp
    have := FxState.Save.region_bounds u hp
    exact ⟨.inl (FxState.Save.region_workspace u hp),by unfold Window; omega⟩
  exact ⟨⟨hc,sc,ka.trans kc,da.trans dc,load_site call mt,
    (back.frame.mono fun _ hp => ⟨hp.1.1,hp.2⟩).trans (done.mono fun _ hp => hp.1),
    (back.valid mx).frame fx⟩,live.frame fx⟩

def SavedFrom (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (u : Fin 16) (k : Nat) (b : PlatformState) (m : Ram) : Prop :=
  ∃ j a, Span e sig (KernelChecked w e sig) k b j a ∧ SavedSimd u a m

private theorem preparePeer (env : EnvValid c6iMetalLayout e)
    (ready : Ready w e b) (kernel : KernelState b) (pick : ParkChoice v ret (view b))
    (owned : owner b.cpu.external = (slotNum u).setWidth 32) (ne : u ≠ v)
    (mx : FxState.ValidMXCSR b.cpu.MXCSR) :
    ∃ n, Resume.PlanCost e sig (ParkInstallTick e sig (SaveCheck w e sig u)) n k b
      (fun _ c => PeerLoad w e u v b c ∧ SavedFrom w e sig u k b c.cpu.external) := by
  obtain ⟨n,cert⟩ : ∃ n, ScanLog.Cert n (view b)
      (fun y => AtCall v (view b).ram 0x2074b0 0x201f88 (procAddr u) y ∧
        y.regs[15] = procAddr v) := by
    rcases pick with scan | idle
    · exact ⟨14,ScanLog.Checked.SlotModel.Schedule.save_before_load scan owned ne⟩
    exact ⟨11,ScanLog.Checked.SlotModel.Schedule.IdleChosen.save_before_load idle owned ne⟩
  have first := ParkInstallTick.followScan (i := k) (sig := sig) (kernelHandler env)
    ready kernel cert (.refl _)
  refine ⟨n+4,(ParkInstallTick.lift (Q := SaveCheck w e sig u) first.history
    (fun step => .inl step)).bind (m := 4) ?_⟩
  rintro l a ⟨path,_,ha,sa,ka,da,_,⟨call,dst⟩,mt⟩
  have fr : Frame OutsideScan b.cpu.external a.cpu.external :=
    (call_scan_frame call).trans (mt.mem.mono fun _ hp => hp.1)
  apply (saveToPeer (sig := sig) (k := l) env ha sa (saving_site call dst mt)
    (ParkInstallTick.mxcsr path mx)).weaken
  exact fun post => ⟨post.1.extend ka da fr,l,a,ParkInstallTick.span path,post.2⟩

theorem peerFxPlan (env : EnvValid c6iMetalLayout e) (sel : Selected w e i b)
    (pick : ParkChoice v ret (view b)) (prior : UserRun.Prior sig k b)
    (owned : owner b.cpu.external = (slotNum u).setWidth 32) (ne : u ≠ v)
    (diff : current b.cpu.external ≠ (slotNum v).setWidth 32)
    (mx : FxState.ValidMXCSR b.cpu.MXCSR) (fx : FxState.ValidSlot b.cpu.external v)
    (root : memLoad b.cpu.external (fieldAddr v 728) 64 = c6iMetalLayout.slotPml4 v)
    (fs : memLoad b.cpu.external (fieldAddr v 736) 64 = addr) (low : addr.toNat < 2^47) :
    ∃ n, 0 < n ∧ Resume.PlanCost e sig (ParkInstallTick e sig (ChangeDetail w e sig u)) n k b
      (fun l c => PeerChanged w e sig u v ret addr l b c ∧
        SavedFrom w e sig u k b c.cpu.external ∧ LoadedSimd w e sig v b l c) := by
  obtain ⟨n,early⟩ := preparePeer (sig := sig) (k := k) env sel.ready sel.kernel pick owned ne mx
  let post := fun (l : Nat) (c : PlatformState) =>
    ∃ a, PeerLoad w e u v b a ∧ SavedFrom w e sig u k b a.cpu.external ∧
      Loaded w e v addr a c ∧ FxState.ValidMXCSR c.cpu.MXCSR ∧ LoadedSimd w e sig v a l c
  have plan : Resume.PlanCost e sig (ParkInstallTick e sig (ChangeDetail w e sig u)) (n+27) k b post := by
    refine (ParkInstallTick.lift (Q := ChangeDetail w e sig u) early
      (fun step => .inl step)).bind (m := 27) ?_
    rintro j a ⟨out,save⟩
    have dest := out.target sel ne diff fx root fs low
    have last := loadPlan (sig := sig) (k := j) env out.ready out.kernel out.site dest
    apply (ParkInstallTick.lift (Q := ChangeDetail w e sig u) last (fun step => .inr step)).weaken
    exact fun h => ⟨a,out,save,h⟩
  refine ⟨n+27,by omega,(carry_prior plan.history prior).weaken ?_⟩
  rintro l c ⟨⟨path,_,a,out,⟨j,z,before,save⟩,res,good,⟨t,y,load,after⟩⟩,now⟩
  have word : memLoad b.cpu.external 0x123ff48 64 = ret :=
    pick.elim (fun p => p.outer) (fun p => p.outer)
  have saved := save.frame (res.frame.mono fun _ hp =>
    (StartupBytes.context (i := u) (.inr (.inl hp))).install)
  have fr : Frame (FxState.Save.region v) b.cpu.external a.cpu.external :=
    out.frame.mono fun _ hp => SlotModel.Schedule.BeforeLoad.peerBytes ne (.inr (.inl hp))
  exact ⟨peer_finish env sel word (ParkInstallTick.span path) out res good now,
    ⟨j,z,before,saved⟩,t,y,fun x old => load x (old.frame fr),after⟩

end Kernel.Proofs.Direct.ProcessSwitch
