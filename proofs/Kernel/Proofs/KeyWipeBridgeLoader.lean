import Kernel.Proofs.KeyWipeBridgeReset
import Kernel.Proofs.LoaderBoundaryColdRun
import Kernel.Proofs.NicAdminMacReset
import Kernel.Proofs.EgressRunReport

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.KeyHandoff
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open RunGuardCold (OfflineReturn)
open LoaderBoundary (AtHandoff)
open NicAdmin.Mac (Continuing)
open EntryRestore.Rep (Wipe)
open scoped X86.Machine.Hardware

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a x y c : PlatformState} {i j k l : Nat} {up : Bool} {r : Regs}

theorem stageFrame (_hb : Booted pin w e b) (path : Span e sig (StagePrefix e sig) 0 b i a) :
    Frame Console.Staging b.cpu.external a.cpu.external := by
  refine path.fold (fun _ x => Frame Console.Staging b.cpu.external x.cpu.external) (.refl _) ?_
  intro k x y o prev edge check
  exact prev.trans (Console.StagingStep.frame check.1.1 edge)

theorem reportMac (hb : Booted pin w e b) (h : OfflineReturn w e sig b i x j y) :
    Continuing w e sig b j ∧ MacLog.At w e sig b j ∧
      ∀ t, i ≤ t → t < j → MacLog.Checks w e sig b t := by
  have cur := h.reset.post.2.2.2.2.1
  exact (Continuing.offline cur h.device).through hb.1 cur.fresh.hist h.reset.covered
    h.reset.state h.path (fun step => ⟨EgressRun.before_report step.1,EgressRun.report_empty step.1⟩)

theorem loaderStage (hb : Booted pin w e b) (pre : Span e sig (StagePrefix e sig) 0 b i a)
    (h : AtHandoff w e sig b i a j y) : Span e sig (StagePrefix e sig) 0 b j y := by
  obtain ⟨cov,atI,_⟩ := pre.traced (b₀ := b) rfl covered_zero
  have steps := (h.steps.traced atI cov).2.2
  apply extendStage hb pre h.span h.before
  · intro t lo hi
    exact (steps t lo hi).1.1.1.priv
  · intro t u v o step _ _ _
    exact ⟨LoaderBoundary.Tracked.staging step.1.1.1.1,step.clean⟩

theorem WipeSource.fromHandoff (hb : Booted pin w e b)
    (pre : Span e sig (StagePrefix e sig) 0 b i a)
    (exit : BootPair.Reported w e sig b r up k l x i a)
    (mac : Continuing w e sig b i) (hist : MacLog.At w e sig b i)
    (seg : UserInstr.Segments a.cpu) (h : AtHandoff w e sig b i a j y) :
    WipeSource w e sig b up j y := by
  have pos := exit.done.pos
  have live := h.online exit.ready pos.atIndex pos.covered exit.done.status
  have logs := (h.mac pos.atIndex pos.covered mac hist).2.1
  have backed := (LoaderBoundary.coldInputs h.steps exit.kept.staging).2
  obtain ⟨linked,area,t,⟨root,_,ready⟩,mt,fr⟩ := h.console
  have boot : Frame Wipe.boot.area y.cpu.external t.ram :=
    fun p hp => (fr p (Wipe.stable hp hb.1)).symm
  exact WipeSource.ofRoles (root := root) (z := a) hb (loaderStage hb pre h)
    (h.segments seg) live logs
    ⟨⟨linked,area,t,⟨ready,Registry.Metadata.frame backed boot⟩,mt,fr⟩,h.arrival.2⟩

theorem offlineLoader (hb : Booted pin w e b) (h : OfflineReturn w e sig b i x j y)
    (seg : UserInstr.Segments y.cpu) :
    Resume.Plan e sig (Assembly.Tick w e sig b) j y (fun l c =>
      AtHandoff w e sig b j y l c ∧ WipeSource w e sig b false l c) := by
  obtain ⟨_,_,_,_,ret,_,_,exit⟩ := h.caller
  obtain ⟨mac,hist,_⟩ := reportMac hb h
  apply (exit.handoff hb (ret.start hb).bp (h.strings.ready h.reset.post.strings)
    h.before h.tables).weaken
  exact fun handoff => ⟨handoff,WipeSource.fromHandoff hb (offlineStage hb h) exit mac hist seg handoff⟩

end Kernel.Proofs.Direct.KeyHandoff
