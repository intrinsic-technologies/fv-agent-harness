import Kernel.Proofs.NicBarLinkLoop
import Kernel.Proofs.NicExecRssLink
import Kernel.Proofs.NicExecStack

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicBar.LinkPoll
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Proofs.Checked.Ena
open Kernel.Spec.World Kernel.Spec.Platform Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees
open Kernel.Spec.Statement Kernel.Proofs.Registry
open NicExec.Queue (PostedRss)
open EntryRestore.Handoff (StringStep)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x z y : PlatformState} {start i j k : Nat} {r : Regs}

theorem Initial.ofRss (post : PostedRss w e sig b r i x k z)
    (bp : r[5] = 0x123ffd0) (nz : NanoTime.mhz x.cpu.external ≠ 0)
    (groups : x.nic.dev.ctrl.groups ≠ 0) (paid : x.nic.dev.ctrl.credits = 16)
    (tx : EgressRun.BeforeTx e sig b i x)
    (history : EventHistory (traceWith e sig b) (obsWith e sig b) start i) :
    Initial w e sig b start k z := by
  obtain ⟨_,_,_,_,link⟩ := post.cut
  obtain ⟨_,run⟩ := link.rx.active
  exact ⟨link.ready,link.pc,post.sp,post.bp.trans bp,link.ring,link.base,
    by rw [post.frequency]; exact nz,run.enabled.1,groupsAfter post.control.same (.inl groups),
    post.control.state,post.credits.trans paid,post.history.tx.state,post.history.tx.cover,
    history.extend post.control.trace tx.state tx.cover⟩

theorem Pass.caller (out : Pass w e sig b i x j y) (saved : NicExec.Saved r x.cpu.external) :
    NicExec.Saved r y.cpu.external := by
  apply saved.frame
  apply out.frame.mono
  intro p hp
  have hw := out.ready.cpu.world
  have input : Inputs p := by unfold Window at hp; unfold Inputs Workspace; omega
  refine ⟨⟨Inputs.stable hw input,?_⟩,regionOutside hw p (.inl (.inr (.inr input)))⟩
  unfold Window at *
  omega

theorem Pass.words (out : Pass w e sig b i x j y) :
    Frame (Window 0x62a9e0 16) x.cpu.external y.cpu.external := by
  apply out.frame.mono
  intro p hp
  have hw := out.ready.cpu.world
  have input : Inputs p := by unfold Window at hp; unfold Inputs Workspace; omega
  refine ⟨⟨Inputs.stable hw input,?_⟩,regionOutside hw p (.inl (.inr (.inr input)))⟩
  unfold Window at *
  omega

theorem Pass.tail (out : Pass w e sig b i x j y) :
    memLoad y.cpu.external 0x62a9e0 16 = memLoad x.cpu.external 0x62a9e0 16 := by
  apply out.words.load
  refine ⟨by decide,by decide,?_⟩
  intro p lo hi
  unfold Window
  simp only [BitVec.reduceToNat] at lo hi
  omega

structure AfterRss (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (start : Nat) (x : PlatformState) (k : Nat) (z : PlatformState)
    (j : Nat) (y : PlatformState) : Prop extends Exit w e sig b start k z j y where
  fields : StringStep x y
  sp : y.cpu.GPR[4] = 0x123fe90
  bp : y.cpu.GPR[5] = 0x123ffd0
  base : y.cpu.GPR[15] = 0x1607000
  bar : y.cpu.GPR[14] = 0xa8000040
  posted : RunService.BootRx e sig b j y
  prior : EgressRun.BeforeTx e sig b j y

theorem afterRss (he : EnvValid c6iMetalLayout e) (hb : Booted pin w e b)
    (post : PostedRss w e sig b r i x k z)
    (bp : r[5] = 0x123ffd0) (nz : NanoTime.mhz x.cpu.external ≠ 0)
    (groups : x.nic.dev.ctrl.groups ≠ 0) (paid : x.nic.dev.ctrl.credits = 16)
    (tx : EgressRun.BeforeTx e sig b i x)
    (history : EventHistory (traceWith e sig b) (obsWith e sig b) start i) :
    Resume.Plan e sig (PC.protect (NicAdmin.ReadCheck w e sig)) k z
      (AfterRss w e sig b start x k z) := by
  have pre := Initial.ofRss post bp nz groups paid tx history
  apply (plan he pre).weaken
  intro j y out
  obtain ⟨_,_,_,_,link⟩ := post.cut
  exact ⟨out,post.fields.trans out.string,(out.keep 4 (by decide) (by decide)).trans pre.sp,
    (out.keep 5 (by decide) (by decide)).trans pre.bp,(out.keep 15 (by decide) (by decide)).trans link.ring,
    (out.keep 14 (by decide) (by decide)).trans pre.bar,out.rx link.rx,out.tx hb post.history.tx⟩

end Kernel.Proofs.Direct.NicBar.LinkPoll
