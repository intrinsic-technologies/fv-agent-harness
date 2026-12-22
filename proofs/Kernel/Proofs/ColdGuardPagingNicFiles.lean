import Kernel.Proofs.RegistryConsole
import Kernel.Proofs.FsRunRecords
import Kernel.Proofs.BootContinuationRamfs

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Proofs.KernelObjects.FdPipe
set_option autoImplicit false
set_option maxHeartbeats 320000

variable {w : InitialWorld} {m n : Ram} {p : Addr} {sig : SignalSchedule}
  {e : PlatformEnv} {model a b c : PlatformState} {i j : Nat}

namespace FsRun

omit [Kernel.Proofs.NetworkConfig] in
theorem BootState.tableBytes (fs : BootState w m) (fr : Frame TableBytes m n) : BootState w n := by
  apply fs.after_files (fr.mono fun _ => Or.inl)
  intro t lt
  let u : Fin 128 := ⟨t,lt⟩
  have same := TableBytes.ofile fr u
  have kind := congrArg (·.kind) same
  have obj := congrArg (·.obj) same
  rw [Registry.file_kind,Registry.file_kind] at kind
  rw [Registry.file_obj,Registry.file_obj] at obj
  rintro ⟨hk,ho⟩
  exact fs.key.no_fd t lt ⟨(BitVec.eq_of_toNat_eq kind).symm.trans hk,
    (BitVec.eq_of_toNat_eq obj).symm.trans ho⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem TableBytes.nicFixed (hw : valid w) (hp : TableBytes p) : Registry.nicFixed w p :=
  Registry.nic_fixed_below hw (Nat.lt_trans hp.records.2 (by decide))

omit [Kernel.Proofs.NetworkConfig] in
theorem BootState.nicFrame (fs : BootState w m) (hw : valid w)
    (fr : Frame (Registry.nicFixed w) m n) : BootState w n :=
  fs.tableBytes (fr.mono fun _ => TableBytes.nicFixed hw)

end FsRun

namespace BootPair

structure BootFiles (w : InitialWorld) (m : Ram) : Prop where
  fs : FsRun.BootState w m
  dir : FsRun.WorkDir m
  back : Registry.Metadata.Backed m

omit [Kernel.Proofs.NetworkConfig] in
theorem BootFiles.nic (h : BootFiles w m) (hw : valid w)
    (fr : Frame (Registry.nicFixed w) m n) : BootFiles w n :=
  ⟨h.fs.nicFrame hw fr,h.dir.metadata (fr.mono fun _ hp => FsRun.TableBytes.nicFixed hw (.inl hp)),
    Registry.Metadata.nic_init h.back hw fr⟩

theorem Response.files (out : Response w e sig model i a j b) (hb : Booted pin w e model)
    (atA : ColdPhase.At w e sig model i a) (fs : FsRun.BootState w a.cpu.external)
    (dir : FsRun.WorkDir a.cpu.external) : BootFiles w b.cpu.external :=
  BootFiles.nic ⟨fs,dir,Registry.Metadata.cold hb atA⟩ hb.1 out.read.frame

end BootPair

end Kernel.Proofs.Direct
