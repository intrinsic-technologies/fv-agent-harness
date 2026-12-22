import Kernel.Proofs.ScheduleRunQueueReloadMemory

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions

open Assembly.Slice (PeerFrame)
open Schedule (ChangeDetail)
open SlotModel (Selected KernelChecked KernelState)
open SlotModel.Schedule (current LoadSite ChangeBytes InstallBytes StartupBytes ScanFrame
  SameSlot PeerChanged stateWord carry_prior slot_different)
open SlotModel.SysTransition (slotNum slotWord)
open ProcessRun (fieldAddr)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 440000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x : PlatformState} {u : Option (Fin 16)} {k : Nat} {v i : Fin 16} {ret : Addr}

def InstalledQueue (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b x : PlatformState) (v : Fin 16) (ret : Addr) : Resume.Post :=
  fun l y => InstalledEndpoint w e sig b x v ret l y ∧ ReloadFrame x y

theorem ParkFacts.sameQueueTrace (p : ParkFacts w e sig b (some i) ret false k x)
    (guard : SlotModel.Schedule.owner x.cpu.external = slotWord (some i))
    (kernel : KernelState x) (allowed : ret = 0x2070b2 ∨ ret = 0x2071d0)
    (pick : ParkChoice i ret (view x)) (run : stateWord x.cpu.external i = 1) :
    ∃ m, 0 < m ∧ Resume.PlanCost e sig (ParkInstallTick e sig (ChangeDetail w e sig i))
      m k x (InstalledQueue w e sig b x i ret) := by
  obtain ⟨sel,owned,cur⟩ := p.selectedAt kernel guard
  obtain ⟨m,pos,plan⟩ : ∃ m, 0 < m ∧ Resume.PlanCost e sig (ParkInstallTick e sig (KernelChecked w e sig))
      m k x (fun l y => SameSlot w e sig i ret l x y ∧ Frame Inputs x.cpu.external y.cpu.external) := by
    rcases pick with scan | idle
    · exact ⟨10,by decide,ParkSteps.SlotModel.Schedule.keep_owner p.boot.2.1 sel scan owned cur run⟩
    exact ⟨7,by decide,ParkSteps.SlotModel.Schedule.IdleChosen.keep_owner p.boot.2.1 sel idle owned cur run⟩
  have log := ParkInstallTick.lift (Q := ChangeDetail w e sig i) plan (fun step => .inr (.kernel step))
  refine ⟨m,pos,log.history.weaken ?_⟩
  rintro l y ⟨path,len,out,fr⟩
  have keep := scanPeerFrame out.toScanFrame
  have change : Frame (ChangeBytes i) x.cpu.external y.cpu.external :=
    out.frame.mono fun _ hp => ⟨hp.1,hp.2.1⟩
  refine ⟨⟨?_,ParkEndpoint.install p.boot.1 p.boot.2.1 p.ready.dma path change⟩,queueChangeFrame change⟩
  refine ⟨p.landing allowed (ParkInstallTick.log path) (by omega) change out.selected out.atRestore out.outer
    (out.data.ordinary p.data) (out.mxcsr (p.mxcsr i rfl)) out.prior out.active ?_,
    ParkOutside.alive (fr.mono fun _ hp => hp.1),KeepsWaiting.inputs fr⟩
  intro t live
  obtain ⟨img,status⟩ := p.peers t ((keep t).live live)
  exact ⟨img.carry (keep t),status.frame (keep t)⟩

theorem ParkFacts.peerQueueTrace (p : ParkFacts w e sig b (some i) ret false k x)
    (guard : SlotModel.Schedule.owner x.cpu.external = slotWord (some i))
    (kernel : KernelState x) (allowed : ret = 0x2070b2 ∨ ret = 0x2071d0)
    (pick : ParkChoice v ret (view x)) (run : stateWord x.cpu.external v = 1) (ne : i ≠ v) :
    ∃ m, 0 < m ∧ Resume.PlanCost e sig (ParkInstallTick e sig (ChangeDetail w e sig i))
      m k x (InstalledQueue w e sig b x v ret) := by
  obtain ⟨sel,owned,cur⟩ := p.selectedAt kernel guard
  have img := ((p.scan guard).runnablePeer run).1
  have diff : current x.cpu.external ≠ (slotNum v).setWidth 32 := by
    rw [cur]
    exact slot_different ne
  obtain ⟨m,pos,plan⟩ : ∃ m, 0 < m ∧ Resume.PlanCost e sig (ParkInstallTick e sig (ChangeDetail w e sig i))
      m k x (fun l y => PeerChanged w e sig i v ret (memLoad x.cpu.external (fieldAddr v 736) 64)
        l x y) := by
    rcases pick with scan | idle
    · exact ⟨45,by decide,ParkSteps.SlotModel.Schedule.peer_from_pick p.boot.2.1 sel scan p.prior owned ne diff
        (p.mxcsr i rfl) img.fx img.root rfl img.fsLow⟩
    exact ⟨42,by decide,ParkSteps.SlotModel.Schedule.IdleChosen.peer_from_pick p.boot.2.1 sel idle p.prior owned ne diff
      (p.mxcsr i rfl) img.fx img.root rfl img.fsLow⟩
  refine ⟨m,pos,plan.history.weaken ?_⟩
  rintro l y ⟨path,len,ch⟩
  refine ⟨⟨?_,ParkEndpoint.install p.boot.1 p.boot.2.1 p.ready.dma path ch.frame⟩,queueChangeFrame ch.frame⟩
  refine ⟨p.landing allowed (ParkInstallTick.log path) (by omega) ch.frame ch.selected ch.atRestore ch.outer ch.ordinary
    ch.mxcsr ch.prior ((ch.state v).trans run) (p.changedPeers guard ch),aliveOfWords ?_,
    fun t old => old.all (parkChangePending ch.frame) ((ch.state t).trans old.1)⟩
  intro t live
  rw [ch.state] at live
  exact live

theorem ParkFacts.unownedQueueTrace (p : ParkFacts w e sig b none ret false k x)
    (kernel : KernelState x) (allowed : ret = 0x2070b2 ∨ ret = 0x2071d0)
    (pick : ParkChoice v ret (view x)) (run : stateWord x.cpu.external v = 1) :
    ∃ m, 0 < m ∧ Resume.PlanCost e sig (ParkInstallTick e sig (ChangeDetail w e sig v))
      m k x (InstalledQueue w e sig b x v ret) := by
  have src := p.clearSource kernel
  have img := ((p.scan p.clearOwner).runnablePeer run).1
  obtain ⟨m,plan⟩ : ∃ m, Resume.PlanCost e sig (ParkInstallTick e sig (KernelChecked w e sig)) m k x
      (fun j a => ScanFrame w e sig j x a ∧ LoadSite v a ∧
        memLoad a.cpu.external 0x123ff48 64 = ret) := by
    rcases pick with scan | idle
    · exact ⟨13,ParkSteps.SlotModel.Schedule.load_unowned p.boot.2.1 p.ready kernel scan p.clearOwner⟩
    exact ⟨10,ParkSteps.SlotModel.Schedule.IdleChosen.load_unowned p.boot.2.1 p.ready kernel idle p.clearOwner⟩
  have pre := ParkInstallTick.lift (Q := ChangeDetail w e sig v) plan.history
    (fun s => .inr (.kernel s))
  refine ⟨m+27,by omega,pre.bind (m := 27) ?_⟩
  rintro j a ⟨before,lo,scan,loc,word⟩
  have post := ParkSteps.SlotModel.Schedule.install_slot_logged (k := j) (sig := sig) p.boot.2.1 scan.ready scan.kernel
    loc (src.target scan img)
  apply (ParkInstallTick.lift (Q := ChangeDetail w e sig v) (carry_prior post.history scan.prior)
    (fun s => .inr s)).weaken
  rintro l y ⟨⟨after,hi,done,mx⟩,prior⟩
  have before := ParkInstallTick.log before
  have after := ParkInstallTick.log after
  have path : Span e sig (Schedule.Logged e sig (ChangeDetail w e sig v)) k x l y :=
    (before.map (Q := Schedule.Logged e sig (ChangeDetail w e sig v))
      fun _ _ _ _ _ s => ⟨⟨.inr (.kernel s.1.1),s.1.2⟩,s.2⟩).trans
      (after.map fun _ _ _ _ _ s => ⟨⟨.inr s.1.1,s.1.2⟩,s.2⟩)
  have fr : Frame (ChangeBytes v) x.cpu.external y.cpu.external :=
    (scan.frame.mono (Q := ChangeBytes v) fun _ hp => ⟨hp.1,hp.2.1⟩).trans
      (done.frame.mono fun _ hp => hp.install)
  have keep (t : Fin 16) : PeerFrame t x.cpu.external y.cpu.external := by
    refine (scanPeerFrame scan t).trans ⟨done.frame.mono fun _ hp => InstallBytes.held hp,
      done.frame.mono fun _ hp => (StartupBytes.context (i := t) (.inr (.inl hp))).install,?_⟩
    intro off h
    exact done.frame.load (n := 64) (InstallBytes.field t (off := off) (by omega))
  refine ⟨⟨?_,ParkEndpoint.installLogged p.boot.1 p.boot.2.1 p.ready.dma path fr⟩,queueChangeFrame fr⟩
  refine ⟨p.landing allowed path (by omega) fr (src.selected before scan after done) done.atRestore
    ((done.frame.load (n := 64) InstallBytes.outer).trans word) done.ordinary mx prior
    ((keep v).state.trans run) ?_,countAlive.mono (fun t live => (keep t).live live) _,
    KeepsWaiting.peers keep⟩
  intro t live
  obtain ⟨image,status⟩ := p.peers t ((keep t).live live)
  exact ⟨image.carry (keep t),status.frame (keep t)⟩

theorem ParkFacts.freshCurrentQueueTrace (p : ParkFacts w e sig b (some i) ret false k x)
    (empty : SlotModel.Schedule.owner x.cpu.external = 0xffffffff)
    (kernel : KernelState x) (allowed : ret = 0x2070b2 ∨ ret = 0x2071d0)
    (pick : ParkChoice v ret (view x)) (run : stateWord x.cpu.external v = 1) :
    ∃ m, 0 < m ∧ Resume.PlanCost e sig (ParkInstallTick e sig (ChangeDetail w e sig v))
      m k x (InstalledQueue w e sig b x v ret) := by
  have sel : Selected w e i x :=
    ⟨p.ready,kernel,p.system,p.image,p.cr3,p.common.memory,p.off⟩
  have cur := p.root.cur.trans ((by decide +kernel : ∀ j : Fin 16,
    slotWord (some j) = (slotNum j).setWidth 32) i)
  have live : ProcessRun.field x v ProcessRun.lm.procStateOff = 1 :=
    UInt32.toBitVec_inj.mp ((ProcessRun.field_load x v (off := 688) (by decide)).symm.trans run)
  have img := (p.peers v (.inl live)).1
  obtain ⟨m,pos,plan⟩ := parkExecInstall (sig := sig) (k := k)
    p.boot.2.1 sel empty cur p.data img pick
  refine ⟨m,pos,plan.history.weaken ?_⟩
  rintro l y ⟨path,len,next,start,word,data,mx,prior,fr,keep⟩
  refine ⟨⟨?_,ParkEndpoint.install p.boot.1 p.boot.2.1 p.ready.dma path fr⟩,queueChangeFrame fr⟩
  refine ⟨p.landing allowed (ParkInstallTick.log path) (by omega) fr next start word data mx prior
    ((keep v).state.trans run) ?_,countAlive.mono (fun t now => (keep t).live now) _,
    KeepsWaiting.peers keep⟩
  intro t now
  obtain ⟨image,status⟩ := p.peers t ((keep t).live now)
  exact ⟨image.carry (keep t),status.frame (keep t)⟩

theorem ParkFacts.installQueueTrace (h : ParkFacts w e sig b u ret false k x)
    (kernel : KernelState x) (allowed : ret = 0x2070b2 ∨ ret = 0x2071d0)
    (pick : ParkChoice v ret (view x)) (run : stateWord x.cpu.external v = 1) :
    ∃ owner m, 0 < m ∧
      Resume.PlanCost e sig (ParkInstallTick e sig (ChangeDetail w e sig owner))
        m k x (InstalledQueue w e sig b x v ret) := by
  cases u with
  | none => exact ⟨v,h.unownedQueueTrace kernel allowed pick run⟩
  | some i =>
    rcases h.owned with guard | ⟨empty,_⟩
    · by_cases same : i = v
      · subst i
        exact ⟨v,h.sameQueueTrace guard kernel allowed pick run⟩
      exact ⟨i,h.peerQueueTrace guard kernel allowed pick run same⟩
    exact ⟨v,h.freshCurrentQueueTrace empty kernel allowed pick run⟩

end Kernel.Proofs.Direct.RunGuardCold
