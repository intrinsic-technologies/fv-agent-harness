import Kernel.Proofs.ProcessFilesInitial
import Kernel.Proofs.RunGuardClockFirst

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFiles
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open RoleLoader (three_roles from_elf)
open LoaderBoundary (RoleValidation Linked ColdEvidence Arrival AtHandoff ServiceImage)
open EntryRestore.Handoff (StringReady)
open RunGuardCold KeyHandoff
open NetRun.Calibration (Installed install beginRole)
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 450000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b model : PlatformState} {i : Nat}

omit [Kernel.Proofs.NetworkConfig] in
theorem InitialBytes.input {p : Addr} (h : InitialBytes p) : Inputs p :=
  FsRun.Records.input ⟨by have := h.1; omega,by have := h.2.1; omega⟩

section
variable {x y t start : View}

def Image (w : InitialWorld) (model : PlatformState) (start t : View) : Prop :=
  ServiceImage w model start t ∧ Frame InitialBytes start.ram t.ram

theorem console (hw : valid w) (entered : LoaderBoundary.Launch w model start x)
    (dir : FsRun.WorkDir start.ram) (service : Installed w .service x y)
    (tools : Installed w .tools y t) {u : View} (core : Installed w .core t u) :
    LoaderBoundary.Direction.LowGuard 2814 u (Image w model start) := by
  have h := three_roles service.role tools.role core.role
  apply LoaderBoundary.Direction.LowGuard.ofDirect
  apply (RoleLoader.Journal.console_kept h (entered.workDir dir)).weaken
  rintro z ⟨ready,q,d,b⟩
  obtain ⟨a,⟨l,validated,entry,kept⟩,keep⟩ := service.image
  obtain ⟨after,stack,out,post,fetch⟩ := from_elf hw kept keep tools.role core.role d b
  have frame : Frame InitialBytes start.ram x.ram := entered.frame.mono fun _ hp => by
    have := hp.2.1
    unfold Window
    omega
  exact ⟨⟨x,entered,ready,l,after,stack,validated,entry,out,post,fetch⟩,
    frame.trans (initialLoader h d b)⟩

theorem throughRoles (he : EnvValid c6iMetalLayout e) (linked : Linked w e b)
    (strings : StringReady b) (entered : LoaderBoundary.Launch w model start x)
    (dir : FsRun.WorkDir start.ram) (called : RoleValidation w .service x y)
    (mt : LoaderBoundary.Matches y (view b)) (fr : Frame (Resume.StableByte w) y.ram b.cpu.external) :
    Resume.Plan e sig (ColdEvidence.controlled w e sig) i b
      (fun _ c => Arrival w e b (Image w model start) c) := by
  refine ColdEvidence.append (install he linked strings called mt fr) ?_
  intro k a s linkS strS svc mtS frS
  refine ColdEvidence.append (beginRole .tools he linkS strS svc.role.pc
    svc.role.sp svc.role.data mtS frS) ?_
  intro l c t linkT strT tools mtT frT
  refine ColdEvidence.append (beginRole .core he linkT strT tools.role.pc
    tools.role.sp tools.role.data mtT frT) ?_
  intro m d u linkC strC core mtC frC
  exact (ColdEvidence.low he linkC strC
    (console linkC.cpu.world entered dir svc tools core) mtC frC).plan

end

variable {x y z : PlatformState} {j k n : Nat} {r : Regs} {up : Bool}

theorem report (hw : valid w) (exit : BootPair.Reported w e sig b r up k i x j y) :
    Frame InitialBytes x.cpu.external y.cpu.external := by
  apply exit.done.frame.mono
  intro p hp
  refine ⟨⟨Inputs.stable hw hp.input,?_⟩,?_⟩
  · unfold InitialBytes at hp
    unfold Console.Report.Protected Window
    omega
  · change ¬ (0xea600000 ≤ p.toNat ∧ p.toNat < 0xea601000)
    unfold InitialBytes at hp
    omega

theorem physical (arrived : Arrival w e y (Image w b (view y)) z) :
    Frame InitialBytes y.cpu.external z.cpu.external := by
  obtain ⟨⟨linked,_,_,⟨_,kept⟩,_,fr⟩,_⟩ := arrived
  exact kept.trans (fr.mono fun _ hp => Inputs.stable linked.cpu.world (InitialBytes.input hp))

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
      AtHandoff w e sig b j y t c ∧ Frame InitialBytes x.cpu.external c.cpu.external) := by
  apply (ColdEvidence.handoff hb.1 (imagePlan hb exit bp strings)
    exit.kept.roles.domain exit.kept.staging (fun _ h => h.1.console.handoff)
    exit.done.pos.atIndex exit.done.pos.covered before prior).weaken
  rintro t c ⟨arr,call,rest,span,covered,atT,pc,tables⟩
  exact ⟨⟨arr.weaken (fun _ h => h.1),call,rest,span,covered,atT,pc,tables⟩,
    (report hb.1 exit).trans (physical arr)⟩

theorem firstFrame (hw : valid w) (keep : Frame (Registry.consoleKeep w) x.cpu.external y.cpu.external)
    (ret : Registry.FirstLaunch w e sig b up i y j z) :
    Frame InitialBytes x.cpu.external z.cpu.external := by
  obtain ⟨_,_,_,_,_,_,start,entry⟩ := ret.via
  refine Frame.trans (keep.mono ?_) (Frame.trans (start.frame.mono ?_) (entry.frame.mono ?_))
  · intro p hp
    refine ⟨Inputs.stable hw (InitialBytes.input hp),?_,?_,?_⟩
    · change ¬ (0xbc3ef0000 ≤ p.toNat ∧ p.toNat < 0xbc3ef1000)
      unfold InitialBytes at hp
      omega
    all_goals unfold InitialBytes at hp; unfold Window; omega
  · intro p hp
    refine ⟨InitialBytes.input hp,?_,?_,?_⟩
    all_goals unfold InitialBytes at hp
    · unfold SlotModel.Schedule.offStack Window; omega
    · unfold Window; omega
    · unfold Window; omega
  · intro p hp
    refine ⟨InitialBytes.input hp,?_⟩
    change (¬ Window 0x123ff50 176 p) ∧ ¬ Window 0x20d4dc 4 p
    unfold InitialBytes at hp
    unfold Window
    omega

theorem fromReport (hb : Booted pin w e b) (out : AdminReported w e sig b i x up j y) :
    Ramfs.Ready w x.cpu.external → Resume.Plan e sig (Assembly.Tick w e sig b) j y
      (fun l c => Kernel.Proofs.Checked.FirstUser (traceWith e sig b) l ∧
        ProcessFiles.Initial c.cpu.external) := by
  intro fs
  obtain ⟨_,_,_,_,ret,_,_,exit⟩ := out.caller
  have steps := (out.stage.traced (b₀ := b) rfl covered_zero).2.2
  have logs : Journals e sig b j := fun u lt => (steps u (Nat.zero_le _) lt).1.2.1
  obtain ⟨seg,sys,dbg⟩ := out.cpu.boot hb
  have pos := exit.done.pos
  apply (handoff hb exit (ret.start hb).bp out.strings out.before out.tables).bind
  rintro s c ⟨hand,fr⟩
  apply (hand.install hb (stageFrame hb out.stage) exit.ready pos.atIndex pos.covered
    exit.done.status out.mac out.hist).plan.bind
  intro u a input
  apply (Registry.Wipe.fromHandoff hb pos.atIndex hand input seg pos.prior logs sys dbg
    out.device).plan.weaken
  rintro n z ⟨_,_,_,_,_,_,_,launch,keep,_⟩
  exact ⟨launch.entry.1,(ProcessFiles.Initial.installed fs.installed).frame
    (fr.trans (firstFrame hb.1 keep launch))⟩

theorem readyAtFirst (hb : Booted pin w e b) (out : AdminReported w e sig b i x up j y)
    (fs : Ramfs.Ready w x.cpu.external)
    (first : Kernel.Proofs.Checked.FirstUser (traceWith e sig b) n) :
    ProcessFiles.Initial (traceWith e sig b n).cpu.external := by
  obtain ⟨_,_,_,_,_,_,_,exit⟩ := out.caller
  have pos := exit.done.pos
  have le : j ≤ n := Nat.le_of_not_gt fun lt => pos.prior n lt first.1
  obtain ⟨_,_,path,_,atUser,found⟩ := before_user (fromReport hb out fs).toPrefix
    pos.atIndex pos.covered (fun step => step.kernel) le first.1
  obtain rfl := atUser.unique first
  rw [(path.traced pos.atIndex pos.covered).2.1]
  exact found

end Kernel.Proofs.Direct.ProcessFiles
