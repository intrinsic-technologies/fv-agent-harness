import Kernel.Proofs.RegistryConsole
import Kernel.Proofs.FsRunTables
import Kernel.Proofs.BootContinuationConsoleExit
import Kernel.Proofs.BootContinuationToReport
import Kernel.Proofs.ConsoleRunFields
import Kernel.Proofs.BootContinuationSuffix
import Kernel.Proofs.ConsoleRunReportCheck

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.BootPair
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions EntryRestore.Rep
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {model b c : PlatformState} {i j k : Nat} {m n : Ram} {p : Addr} {r : Regs} {dest : Destination}

structure LoaderMemory (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (model : PlatformState) (k : Nat) (m : Ram) : Prop where
  roles : BeforeRoles w model m
  session : ColdGuard.Session e sig model k m
  fs : FsRun.BootState w m
  dir : FsRun.WorkDir m
  staging : Registry.Metadata.Backed m

theorem BeforeReport.loaderMemory (pre : BeforeReport w e sig model k i b)
    (fs : FsRun.BootState w b.cpu.external) (dir : FsRun.WorkDir b.cpu.external)
    (staging : Registry.Metadata.Backed b.cpu.external) :
    LoaderMemory w e sig model k b.cpu.external :=
  ⟨pre.roles,pre.session,fs,dir,staging⟩

omit [Kernel.Proofs.NetworkConfig] in
private theorem reportKeep (hp : Registry.nicFixed w p) (off : ¬ UartMemory p) :
    Console.Report.Preserved w p ∧ ¬ UartMemory p := by
  refine ⟨⟨hp.1,?_⟩,off⟩
  have stack := hp.2.2.1
  unfold Window at stack
  unfold Console.Report.Protected Window
  omega

omit [Kernel.Proofs.NetworkConfig] in
private theorem bootFixed (hw : valid w) (hp : Registry.bootBytes p) : Registry.nicFixed w p := by
  rcases hp with slot | ist
  · exact Registry.slot_fixed hw slot
  · exact Registry.exception_fixed hw (.inr ist)

omit [Kernel.Proofs.NetworkConfig] in
theorem BeforeRoles.afterReport (h : BeforeRoles w model m) (hw : valid w)
    (fr : Frame (fun p => Console.Report.Preserved w p ∧ ¬ UartMemory p) m n)
    (domain : restricted w n) : BeforeRoles w model n :=
  ⟨h.loader.frame (fr.mono fun _ hp =>
      reportKeep (Registry.loader_fixed hw hp) (loaderRetained hw hp).2),
    h.memory.frame (fr.mono fun _ hp =>
      reportKeep (bootFixed hw hp) (bootRetained hw hp).2),domain⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem LoaderMemory.afterReport (h : LoaderMemory w e sig model k m)
    (hw : valid w) (pres : Present n)
    (fr : Frame (fun p => Console.Report.Preserved w p ∧ ¬ UartMemory p) m n)
    (domain : restricted w n) : LoaderMemory w e sig model k n := by
  have roles := h.roles.afterReport hw fr domain
  have files : Frame FsRun.Metadata m n := by
    apply fr.mono
    intro p hp
    exact reportKeep (Registry.nic_fixed_below hw (by unfold FsRun.Metadata Window at hp; omega))
      (metadataRetained hw hp).2
  refine ⟨roles,h.session.frame (fr.mono ?_),h.fs.tables files
    (roles.loader.loading.files.fd_tables pres),h.dir.metadata files,
    Registry.Metadata.frame h.staging (fr.mono ?_)⟩
  · intro p hp
    apply reportKeep (hp.preserved hw)
    change ¬ (0xea600000 ≤ p.toNat ∧ p.toNat < 0xea601000)
    unfold ColdGuard.SessionByte Window at hp
    omega
  · intro p hp
    refine ⟨⟨Wipe.stable hp hw,?_⟩,?_⟩
    · rw [Wipe.boot_area] at hp
      unfold Console.Report.Protected Window
      omega
    · rw [Wipe.boot_area] at hp
      change ¬ (0xea600000 ≤ p.toNat ∧ p.toNat < 0xea601000)
      omega

omit [Kernel.Proofs.NetworkConfig] in
theorem LoaderMemory.caller (hw : valid w) (saved : NicExec.Saved r m)
    (fr : Frame (fun p => Console.Report.Preserved w p ∧ ¬ UartMemory p) m n) :
    NicExec.Saved r n := by
  apply saved.frame
  apply fr.mono
  intro p hp
  refine ⟨⟨(outerRetained hw hp).1.1,?_⟩,(outerRetained hw hp).2⟩
  unfold Window at hp
  unfold Console.Report.Protected Window
  omega

theorem reportThrough (mem : LaunchMemory w b)
    (path : Span e sig (Console.Report.Check dest w e sig model) i b j c) :
    LaunchMemory w c :=
  path.fold (fun _ x => LaunchMemory w x) mem
    (fun _ _ _ _ h edge st => h.advance edge st.runEdge (st.dma edge h.dma h.backed))

end Kernel.Proofs.Direct.BootPair
