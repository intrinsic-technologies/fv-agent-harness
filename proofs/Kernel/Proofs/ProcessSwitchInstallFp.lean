import Kernel.Proofs.ProcessSwitchExecFp
import Kernel.Proofs.ProcessSwitchImageSimple

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessSwitch
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open RunGuardCold
open Assembly.Slice (PeerFrame)
open Schedule (ChangeDetail)
open SlotModel (Selected KernelChecked KernelState)
open SlotModel.Schedule (owner current LoadSite ChangeBytes InstallBytes StartupBytes ScanFrame
  SameSlot stateWord carry_prior slot_different)
open SlotModel.SysTransition (slotNum slotWord)
open ProcessRun (fieldAddr)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 670000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y z : PlatformState} {u : Option (Fin 16)} {k l : Nat} {v i a : Fin 16} {ret : Addr}

omit [Kernel.Proofs.NetworkConfig] in
theorem fpEmptyOwner {x : PlatformState} (h : owner x.cpu.external = 0xffffffff) :
    owner x.cpu.external ≠ slotWord (some i) := by
  rw [h]
  exact (by decide +kernel : ∀ t : Fin 16, 0xffffffff ≠ slotWord (some t)) i

omit [Kernel.Proofs.NetworkConfig] in
private theorem fpOtherOwner {v : Fin 16} {x : PlatformState}
    (h : owner x.cpu.external = slotWord (some i)) (ne : v ≠ i) :
    owner x.cpu.external ≠ slotWord (some v) := by
  intro eq
  have same := congrArg BitVec.toNat (eq.symm.trans h)
  simp only [slotWord,BitVec.toNat_ofNat] at same
  exact ne (Fin.ext (by omega))

theorem fpPeerOwner {x : PlatformState} {u : Option (Fin 16)} {ret : Addr} {flag : Bool}
    (p : ParkFacts w e sig b u ret flag k x) (ne : u ≠ some i) :
    owner x.cpu.external ≠ slotWord (some i) := by
  rcases p.owned with own | ⟨empty,_⟩
  · cases u with
    | none => exact fpEmptyOwner own
    | some v => exact fpOtherOwner own (fun e => ne (congrArg some e.symm))
  exact fpEmptyOwner empty

def FpSelected (a v : Fin 16) (z y : PlatformState) : Prop :=
  (a = v → Simd z y) ∧ (a ≠ v → SavedSimd a z y.cpu.external)

omit [Kernel.Proofs.NetworkConfig] in
theorem FpHeld.saved (h : FpHeld a z x) (off : owner x.cpu.external ≠ slotWord (some a)) :
    SavedSimd a z x.cpu.external := (h.resolve_left fun on => off on.1).2

omit [Kernel.Proofs.NetworkConfig] in
theorem FpHeld.current (h : FpHeld a z x) (on : owner x.cpu.external = slotWord (some a)) :
    Simd z x := (h.resolve_right fun off => off.1 on).2

omit [Kernel.Proofs.NetworkConfig] in
private theorem FpHeld.loaded (h : FpHeld a z x) (empty : owner x.cpu.external = 0xffffffff)
    (keep : ∀ t, PeerFrame t x.cpu.external y.cpu.external)
    (load : ∀ s, SavedSimd v s x.cpu.external → Simd s y) : FpSelected a v z y := by
  have old := h.saved (fpEmptyOwner empty)
  refine ⟨?_,fun _ => old.frame (keep a).image⟩
  rintro rfl
  exact load z old

private theorem keepOwnerFp (h : FpHeld a z x) (p : ParkFacts w e sig b (some i) ret false k x)
    (guard : owner x.cpu.external = slotWord (some i))
    (kernel : KernelState x) (allowed : ret = 0x2070b2 ∨ ret = 0x2071d0)
    (pick : ParkChoice i ret (view x)) (run : stateWord x.cpu.external i = 1) :
    ∃ m, 0 < m ∧ Resume.PlanCost e sig (ParkInstallTick e sig (ChangeDetail w e sig i))
      m k x (fun l y => ParkLanding w e sig b i ret l y ∧ FpSelected a i z y) := by
  obtain ⟨sel,owned,cur⟩ := p.selectedAt kernel guard
  obtain ⟨m,pos,plan⟩ : ∃ m, 0 < m ∧ Resume.PlanCost e sig (ParkInstallTick e sig (KernelChecked w e sig))
      m k x (fun l y => SameSlot w e sig i ret l x y ∧ Frame Inputs x.cpu.external y.cpu.external) := by
    rcases pick with scan | idle
    · exact ⟨10,by decide,ParkSteps.SlotModel.Schedule.keep_owner p.boot.2.1 sel scan owned cur run⟩
    exact ⟨7,by decide,ParkSteps.SlotModel.Schedule.IdleChosen.keep_owner p.boot.2.1 sel idle owned cur run⟩
  refine ⟨m,pos,(ParkInstallTick.lift (Q := ChangeDetail w e sig i)
    plan.history (fun s => .inr (.kernel s))).weaken ?_⟩
  rintro l y ⟨path,len,out,_⟩
  have keep := scanPeerFrame out.toScanFrame
  have change : Frame (ChangeBytes i) x.cpu.external y.cpu.external :=
    out.frame.mono fun _ hp => ⟨hp.1,hp.2.1⟩
  have log := ParkInstallTick.log path
  refine ⟨?_,?_,fun ne =>
    (h.saved (fpPeerOwner p fun eq => ne (Option.some.inj eq.symm))).frame (keep a).image⟩
  · apply p.landing allowed (log.map fun _ _ _ _ _ s =>
      ⟨⟨.inr (.kernel s.1.1),s.1.2⟩,s.2⟩) (by omega) change out.selected out.atRestore out.outer
      (out.data.ordinary p.data) (out.mxcsr (p.mxcsr i rfl)) out.prior out.active
    intro t live
    obtain ⟨img,status⟩ := p.peers t ((keep t).live live)
    exact ⟨img.carry (keep t),status.frame (keep t)⟩
  intro same
  subst a
  exact (h.current guard).trans (simdSpan (ParkInstallTick.span path) fun _ tick => tick.simd)

private theorem changeOwnerFp (h : FpHeld a z x) (p : ParkFacts w e sig b (some i) ret false k x)
    (guard : owner x.cpu.external = slotWord (some i))
    (kernel : KernelState x) (allowed : ret = 0x2070b2 ∨ ret = 0x2071d0)
    (pick : ParkChoice v ret (view x)) (run : stateWord x.cpu.external v = 1) (ne : i ≠ v) :
    ∃ m, 0 < m ∧ Resume.PlanCost e sig (ParkInstallTick e sig (ChangeDetail w e sig i))
      m k x (fun l y => ParkLanding w e sig b v ret l y ∧ FpSelected a v z y) := by
  obtain ⟨sel,owned,cur⟩ := p.selectedAt kernel guard
  have img := ((p.scan guard).runnablePeer run).1
  have diff : current x.cpu.external ≠ (slotNum v).setWidth 32 := by
    rw [cur]
    exact slot_different ne
  obtain ⟨m,pos,plan⟩ := peerFxPlan p.boot.2.1 sel pick p.prior owned ne diff
    (p.mxcsr i rfl) img.fx img.root rfl img.fsLow
  refine ⟨m,pos,plan.history.weaken ?_⟩
  rintro l y ⟨path,len,ch,save,load⟩
  refine ⟨p.landing allowed (ParkInstallTick.log path) (by omega) ch.frame ch.selected ch.atRestore
    ch.outer ch.ordinary ch.mxcsr ch.prior ((ch.state v).trans run) (p.changedPeers guard ch),?_,?_⟩
  · intro same
    subst a
    exact load.restored (h.saved (fpPeerOwner p fun eq => ne (Option.some.inj eq)))
  intro _
  by_cases outgoing : a = i
  · subst a
    exact save.saved (h.current guard)
  exact (h.saved (fpPeerOwner p fun eq => outgoing (Option.some.inj eq.symm))).frame
    (PeerFrame.change ch outgoing).image

private theorem unownedFp (held : FpHeld a z x) (p : ParkFacts w e sig b none ret false k x)
    (kernel : KernelState x) (allowed : ret = 0x2070b2 ∨ ret = 0x2071d0)
    (pick : ParkChoice v ret (view x)) (run : stateWord x.cpu.external v = 1) :
    ∃ m, 0 < m ∧ Resume.PlanCost e sig (ParkInstallTick e sig (ChangeDetail w e sig v))
      m k x (fun l y => ParkLanding w e sig b v ret l y ∧ FpSelected a v z y) := by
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
  have post := loadPlan (k := j) (sig := sig) p.boot.2.1 scan.ready scan.kernel
    loc (src.target scan img)
  apply (ParkInstallTick.lift (Q := ChangeDetail w e sig v) (carry_prior post.history scan.prior)
    (fun s => .inr s)).weaken
  rintro l y ⟨⟨after,hi,done,mx,load⟩,prior⟩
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
  refine ⟨?_,held.loaded p.clearOwner keep (fun _ saved =>
    load.restored (saved.frame (scanPeerFrame scan v).image))⟩
  refine p.landing allowed path (by omega) fr (src.selected before scan after done) done.atRestore
    ((done.frame.load (n := 64) InstallBytes.outer).trans word) done.ordinary mx prior
    ((keep v).state.trans run) ?_
  intro t live
  obtain ⟨image,status⟩ := p.peers t ((keep t).live live)
  exact ⟨image.carry (keep t),status.frame (keep t)⟩

private theorem freshCurrentFp (held : FpHeld a z x) (p : ParkFacts w e sig b (some i) ret false k x)
    (empty : SlotModel.Schedule.owner x.cpu.external = 0xffffffff)
    (kernel : KernelState x) (allowed : ret = 0x2070b2 ∨ ret = 0x2071d0)
    (pick : ParkChoice v ret (view x)) (run : stateWord x.cpu.external v = 1) :
    ∃ m, 0 < m ∧ Resume.PlanCost e sig (ParkInstallTick e sig (ChangeDetail w e sig v))
      m k x (fun l y => ParkLanding w e sig b v ret l y ∧ FpSelected a v z y) := by
  have sel : Selected w e i x :=
    ⟨p.ready,kernel,p.system,p.image,p.cr3,p.common.memory,p.off⟩
  have cur := p.root.cur.trans ((by decide +kernel : ∀ j : Fin 16,
    slotWord (some j) = (slotNum j).setWidth 32) i)
  have live : ProcessRun.field x v ProcessRun.lm.procStateOff = 1 :=
    UInt32.toBitVec_inj.mp ((ProcessRun.field_load x v (off := 688) (by decide)).symm.trans run)
  have img := (p.peers v (.inl live)).1
  obtain ⟨m,pos,plan⟩ := execInstallFp (sig := sig) (k := k)
    p.boot.2.1 sel empty cur p.data img pick
  refine ⟨m,pos,plan.history.weaken ?_⟩
  rintro l y ⟨path,len,next,start,word,data,mx,prior,fr,keep,load⟩
  refine ⟨?_,held.loaded empty keep load⟩
  refine p.landing allowed (ParkInstallTick.log path) (by omega) fr next start word data mx prior
    ((keep v).state.trans run) ?_
  intro t now
  obtain ⟨image,status⟩ := p.peers t ((keep t).live now)
  exact ⟨image.carry (keep t),status.frame (keep t)⟩

theorem FpHeld.install (held : FpHeld a z x) (p : ParkFacts w e sig b u ret false k x)
    (kernel : KernelState x) (allowed : ret = 0x2070b2 ∨ ret = 0x2071d0)
    (pick : ParkChoice v ret (view x)) (run : stateWord x.cpu.external v = 1)
    (le : k ≤ l) (user : (traceWith e sig b l).cpu.CPL = 3) :
    ∃ d c, k < d ∧ d < l ∧ ParkLanding w e sig b v ret d c ∧ FpSelected a v z c := by
  suffices ∃ o m, 0 < m ∧ Resume.PlanCost e sig (ParkInstallTick e sig (ChangeDetail w e sig o))
      m k x (fun j y => ParkLanding w e sig b v ret j y ∧ FpSelected a v z y) by
    obtain ⟨o,cost,pos,plan⟩ := this
    obtain ⟨d,c,lo,hi,_,_,out⟩ := beforeUser plan (fun tick => tick.1.1.1.check.priv.2)
      p.actual p.covered p.ready.core.priv le user
    exact ⟨d,c,by omega,hi,out⟩
  cases u with
  | none => exact ⟨v,unownedFp held p kernel allowed pick run⟩
  | some i =>
    rcases p.owned with guard | ⟨empty,_⟩
    · by_cases same : i = v
      · subst i
        exact ⟨v,keepOwnerFp held p guard kernel allowed pick run⟩
      exact ⟨i,changeOwnerFp held p guard kernel allowed pick run same⟩
    exact ⟨v,freshCurrentFp held p empty kernel allowed pick run⟩

end Kernel.Proofs.Direct.ProcessSwitch
