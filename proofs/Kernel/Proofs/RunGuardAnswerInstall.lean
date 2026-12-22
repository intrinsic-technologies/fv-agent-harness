import Kernel.Proofs.RunGuardAnswerUnowned

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions
open Assembly.Slice (CheckedTick PeerFrame PeerImage)
open Schedule (Logged StartDetail ChangeDetail)
open SlotModel (KernelChecked Selected)
open SlotModel.Schedule (OutsideScan StartupBytes InstallBytes ChangeBytes LoadTarget LoadSite
  load_unowned install_slot_logged Loaded ScanFrame ScanReturn AtRestore stateWord carry_prior)
open SlotModel.SysTransition (slotNum)
open ProcessRun (fieldAddr)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 360000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b c a d : PlatformState} {l j q : Nat} {v : Fin 16} {addr : Addr} {R : PlatformState → Prop}

structure SurvivorInstall (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (v : Fin 16) (l : Nat) (c : PlatformState) (q : Nat) (d : PlatformState) : Prop where
  history : ∃ j a, Span e sig (Logged e sig (KernelChecked w e sig)) l c j a ∧
    l+13 ≤ j ∧ ScanFrame w e sig j c a ∧ LoadSite v a ∧
    Span e sig (Logged e sig (StartDetail w e sig)) j a q d ∧ j+27 ≤ q ∧
    Loaded w e v (memLoad c.cpu.external (fieldAddr v 736) 64) a d
  selected : Selected w e v d
  start : AtRestore v d.cpu.external (view d)
  outer : memLoad d.cpu.external 0x123ff48 64 = 0x2071d0
  ordinary : UserAccess.OrdinaryData d.cpu
  mxcsr : FxState.ValidMXCSR d.cpu.MXCSR
  prior : UserRun.Prior sig q d

namespace RetrySource
variable (src : RetrySource w e sig b R l c)
include src

theorem target (fr : ScanFrame w e sig j c a) (img : PeerImage c.cpu.external v) :
    LoadTarget v (memLoad c.cpu.external (fieldAddr v 736) 64) a.cpu.external := by
  have peer := scanPeerFrame fr v
  have live := img.carry peer
  refine ⟨live.fx,?_,?_,live.root,peer.control 736 (.inr rfl),img.fsLow⟩
  · exact Schedule.installed_of_image
      (fr.ready.image src.image ((fr.held v).mono fun _ hp => .inl hp)) _
  · rw [fr.cur,src.root.cur]
    exact (by decide +kernel : ∀ u : Fin 16,
      SlotModel.SysTransition.slotWord none ≠ (slotNum u).setWidth 32) v

theorem selected (pre : Span e sig (Logged e sig (KernelChecked w e sig)) l c j a)
    (fr : ScanFrame w e sig j c a)
    (path : Span e sig (Logged e sig (StartDetail w e sig)) j a q d)
    (done : Loaded w e v addr a d) : Selected w e v d := by
  have outside : Frame (SlotModel.NanoTime.outside w) a.cpu.external d.cpu.external :=
    path.fold (fun _ z => Frame (SlotModel.NanoTime.outside w) a.cpu.external z.cpu.external)
      (.refl _) fun _ _ _ _ prev _ step => prev.trans step.1.1.toStartCheck.outside
  have initial : Registry.BootMemory c.cpu.external :=
    ⟨⟨src.image,src.common.memory.holes,src.common.memory.slots⟩,
      src.common.memory.installed,fun p hp => src.common.memory.trap p (.inr hp)⟩
  have tables : Frame BootPT.area c.cpu.external d.cpu.external :=
    ((fr.held v).mono (Q := BootPT.area) fun _ hp => .inl hp).trans
      (done.frame.mono fun _ hp => InstallBytes.held (i := v) (.inl hp))
  have full : Frame (SlotModel.NanoTime.outside w) c.cpu.external d.cpu.external := by
    have prior := pre.fold (fun _ z => Frame (SlotModel.NanoTime.outside w) c.cpu.external z.cpu.external)
      (.refl _) fun _ _ _ _ prev _ step => prev.trans (Schedule.StartCheck.kernel step.1.1).outside
    exact prior.trans outside
  have final := initial.frame (Registry.switch_boot_bytes done.ready.world tables full)
  exact ⟨done.ready,done.kernel,done.system (src.system.transfer fr.kept.regs),final.image,
    done.root,final.slot done.ready.toBoundary,by rw [done.debugctl,fr.data.debugctl,src.off]⟩

theorem install (pick : ScanReturn false 0x2071d0 (slotNum v) (view c))
    (img : PeerImage c.cpu.external v) :
    Resume.PlanCost e sig (CheckedTick w e sig b) 40 l c (SurvivorInstall w e sig v l c) := by
  have pre := load_unowned (k := l) (sig := sig) src.boot.2.1 src.ready src.kernel pick src.unowned
  have first := pre.history.map (Q := CheckedTick w e sig b) fun _ _ _ _ edge hit =>
    let s : Logged e sig (StartDetail w e sig) _ _ _ _ :=
      ⟨⟨.kernel hit.1.1,hit.1.2⟩,hit.2⟩
    ⟨s.startTick b,KeyHandoff.GuardCheck.startup ⟨s.1.1,s.2⟩ edge⟩
  refine first.bind (m := 27) ?_
  rintro j a ⟨left,lo,scan,site,word⟩
  have post := install_slot_logged (k := j) (sig := sig) src.boot.2.1 scan.ready scan.kernel
    site (src.target scan img)
  apply ((carry_prior post.history scan.prior).map (Q := CheckedTick w e sig b)
    fun _ _ _ _ edge s => ⟨s.startTick b,KeyHandoff.GuardCheck.startup ⟨s.1.1,s.2⟩ edge⟩).weaken
  rintro q d ⟨⟨right,hi,done,mx⟩,prior⟩
  exact ⟨⟨j,a,left,lo,scan,site,right,hi,done⟩,src.selected left scan right done,done.atRestore,
    (done.frame.load (n := 64) InstallBytes.outer).trans word,done.ordinary,mx,prior⟩

end RetrySource
end Kernel.Proofs.Direct.RunGuardCold
