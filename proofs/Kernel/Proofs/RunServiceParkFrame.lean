import Kernel.Proofs.RunServiceParkEffects

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions
open Assembly.Slice (UserResources)
open SlotModel.Schedule (owner)
open ProcessRun (lm fieldAddr)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a y : PlatformState} {u : Option (Fin 16)} {ret : Addr} {flag : Bool} {j : Nat}
  {P : Addr → Prop}

theorem ParkEffects.ofFrame (facts : ParkFacts w e sig b u ret flag j a)
    (ready : SlotModel.Ready w e y) (fr : Frame P a.cpu.external y.cpu.external)
    (boot : ∀ p, BootPT.area p → P p) (desc : ∀ p, Descriptors.Area p → P p)
    (driver : ∀ p, RunService.DriverWord p → P p) (files : ∀ p, Registry.fileBytes p → P p)
    (tables : ∀ p, FsRun.TableBytes p → P p) (root : ∀ p, Direct.Window 0x20d010 8 p → P p)
    (own : Inside P 0x20d1f8 4) (cwd : ∀ v : Fin 16, Inside P (fieldAddr v 724) 4)
    (brk : ∀ (v : Fin 16) p, UserAlloc.brkArea v p → P p)
    (prior : ∀ v : Fin 16, Transport.live lm y v → Transport.live lm a v)
    (memory : UserRun.UserMemory y.cpu.external)
    (io : SlotModel.DwordCompare.Write.Resources y.cpu.external)
    (dma : FlowCert.DmaBacked y.cpu.external) : ParkEffects w a y := by
  obtain ⟨fds,bal,ends,ch⟩ := FsRun.file_fields facts.common.files facts.common.balanced
    facts.common.ends (fr.mono files) ready.present
  have tab : FsRun.RuntimeTables w y.cpu.external :=
    facts.resources.tables.fields (fr.mono tables) fun p lo hi _ =>
      ready.present p (.inl (.inl ⟨lo,by omega⟩))
  have res : UserResources w y :=
    facts.resources.transfer tab io (fr.mono root) dma
      (fun v live => .inl ⟨prior v live,fr.load (cwd v)⟩)
      (fun v live => (facts.resources.brk v (prior v live)).frame (fr.mono (brk v)))
  exact ⟨fr.load (n := 32) own,ready.image facts.image (fr.mono boot),fr.mono driver,ch,fds,bal,
    ends,fr.mono desc,memory,res⟩

end Kernel.Proofs.Direct.RunGuardCold
