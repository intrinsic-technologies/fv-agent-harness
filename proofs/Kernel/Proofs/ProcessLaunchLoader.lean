import Kernel.Proofs.ProcessLaunchPlan
import Kernel.Proofs.ProcessLaunchEntryFrame
import Kernel.Proofs.RunGuardClockFirst

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessLaunch.Program
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open LoaderBoundary (ColdEvidence Arrival AtHandoff)
open RunGuardCold KeyHandoff
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 450000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y z : PlatformState} {i j k : Nat} {r : Regs} {up : Bool}

theorem physical (arrived : Arrival w e y (Image w b (view y)) z) :
    Images w z.cpu.external := by
  obtain ⟨⟨linked,_,_,⟨_,kept⟩,_,fr⟩,_⟩ := arrived
  exact fun role => (kept role).frame (fr.mono (programStable linked.cpu.world))

theorem imagePlan (hb : Booted pin w e b) (exit : BootPair.Reported w e sig b r up k i x j y)
    (bp : r[5] = 0x123fff0) (strings : EntryRestore.Handoff.StringReady y) :
    Resume.Plan e sig (ColdEvidence.controlled w e sig) j y
      (fun _ c => Arrival w e y (Image w b (view y)) c) := by
  have first := LoaderBoundary.launchValidateCold (sig := sig) (i := j)
    hb exit.kept.roles.loader exit.ready exit.done.restored.pc exit.done.restored.sp
    exit.saved bp exit.kept.roles.memory exit.kept.fs strings
  refine ColdEvidence.append first.plan ?_
  rintro _ _ _ linked ready ⟨_,entered,validation,data⟩ mt fr
  exact throughRoles hb.2.1 linked ready entered exit.kept.dir ⟨validation,data⟩ mt fr

theorem handoff (hb : Booted pin w e b) (exit : BootPair.Reported w e sig b r up k i x j y)
    (bp : r[5] = 0x123fff0) (strings : EntryRestore.Handoff.StringReady y)
    (before : Registry.PC.Before (traceWith e sig b) j) (prior : UserRun.TableFrame b y) :
    Resume.Plan e sig (Assembly.Tick w e sig b) j y (fun t c =>
      AtHandoff w e sig b j y t c ∧ Images w c.cpu.external) := by
  apply (ColdEvidence.handoff hb.1 (imagePlan hb exit bp strings)
    exit.kept.roles.domain exit.kept.staging (fun _ h => h.1.console.handoff)
    exit.done.pos.atIndex exit.done.pos.covered before prior).weaken
  rintro t c ⟨arr,call,rest,span,covered,atT,pc,tables⟩
  exact ⟨⟨arr.weaken (fun _ h => h.1),call,rest,span,covered,atT,pc,tables⟩,physical arr⟩

def AtFirst (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (b : PlatformState) :
    Resume.Post := fun l c =>
  Kernel.Proofs.Checked.FirstUser (traceWith e sig b) l ∧ Images w c.cpu.external

theorem fromReport (hb : Booted pin w e b) (out : AdminReported w e sig b i x up j y) :
    Resume.Plan e sig (Assembly.Tick w e sig b) j y (AtFirst w e sig b) := by
  obtain ⟨_,_,_,_,ret,_,_,exit⟩ := out.caller
  have steps := (out.stage.traced (b₀ := b) rfl covered_zero).2.2
  have logs : Journals e sig b j := fun u lt => (steps u (Nat.zero_le _) lt).1.2.1
  obtain ⟨seg,sys,dbg⟩ := out.cpu.boot hb
  have pos := exit.done.pos
  apply (handoff hb exit (ret.start hb).bp out.strings out.before out.tables).bind
  rintro s c ⟨hand,images⟩
  apply (hand.install hb (stageFrame hb out.stage) exit.ready pos.atIndex pos.covered
    exit.done.status out.mac out.hist).plan.bind
  intro u a input
  apply (Registry.Wipe.fromHandoff hb pos.atIndex hand input seg pos.prior logs sys dbg
    out.device).plan.weaken
  rintro n z ⟨_,_,_,_,_,_,_,launch,keep,_⟩
  exact ⟨launch.entry.1,fun role => (images role).frame (firstFrame hb.1 keep launch)⟩

end Kernel.Proofs.Direct.ProcessLaunch.Program
