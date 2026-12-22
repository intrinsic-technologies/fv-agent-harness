import Kernel.Proofs.Image
import Kernel.Proofs.PrepPlanStep
import Kernel.Proofs.Checked.Preparation

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.PrepPlan
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Elf Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.GrubBoot

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

variable {w : InitialWorld} {e : PlatformEnv} {l : Loader} {h : Hardware}
variable {cpu : X86.State Ram} {original : Ram} {s : GrubBoot.State}

structure Inputs (w : InitialWorld) (e : PlatformEnv) (l : Loader) (h : Hardware)
    (cpu : X86.State Ram) : Prop where
  configuredWorld : w.ValidFor pin.layout pin.netCfg
  env : EnvValid c6iMetalLayout e
  long : LongEntry pin l e cpu
  loader : l.Valid w e cpu.external
  contract : h.Contract

theorem Inputs.world (ctx : Inputs w e l h cpu) : valid w := ctx.configuredWorld

def initial (cpu : X86.State Ram) : GrubBoot.State := { cpu }

structure Safe (w : InitialWorld) (l : Loader) (original : Ram) (s : GrubBoot.State) : Prop where
  ring : s.cpu.CPL = 0
  text : inText s.cpu.RIP
  ram : PrefixRamPreserved pin w l original s.cpu.external

def Success (w : InitialWorld) (e : PlatformEnv) (l : Loader) (h : Hardware)
    (original : Ram) (s : GrubBoot.State) : Prop :=
  h.Supported ∧ SourceScrubbed pin w l s ∧ Kernel.Proofs.Checked.GrubBoot.Joins pin (entryWorld w original s) e s

def Reset (s : GrubBoot.State) : Prop := s.pci.command = 0 ∧ s.pci.bars = resetBars

def Outcome (w : InitialWorld) (e : PlatformEnv) (l : Loader) (h : Hardware)
    (original : Ram) (s : GrubBoot.State) : Prop :=
  (s.cpu.RIP = Kernel.Spec.PinnedKernel.pinnedKernel.kernelEntryRip ∧ Success w e l h original s) ∨
  (s.cpu.RIP = KernelLinkMap.pinned.faultHaltPc ∧ Reset s)

def Checked (w : InitialWorld) (e : PlatformEnv) (l : Loader) (h : Hardware)
    (original : Ram) (s : GrubBoot.State) : Prop :=
  s.cpu.CPL = 0 ∧ ElfExecutableAddr pin.kernelBytes s.cpu.RIP ∧
    PrefixRamPreserved pin w l original s.cpu.external ∧
    (s.cpu.RIP = Kernel.Spec.PinnedKernel.pinnedKernel.kernelEntryRip → Success w e l h original s) ∧
    (s.cpu.RIP = KernelLinkMap.pinned.faultHaltPc → Reset s)

omit [Kernel.Proofs.NetworkConfig] in
theorem terminal_iff : terminal s = true ↔
    s.cpu.RIP = Kernel.Spec.PinnedKernel.pinnedKernel.kernelEntryRip ∨ s.cpu.RIP = KernelLinkMap.pinned.faultHaltPc := by
  change _ ↔ s.cpu.RIP = KernelLinkMap.pinned.kernelEntryPc ∨ _
  simp [terminal]

omit [Kernel.Proofs.NetworkConfig] in
theorem distinct : Kernel.Spec.PinnedKernel.pinnedKernel.kernelEntryRip ≠ KernelLinkMap.pinned.faultHaltPc := by
  change (0x208000#64) ≠ 0x2074a0#64
  decide

theorem Outcome.terminal (out : Outcome w e l h original s) : GrubBoot.terminal s = true :=
  terminal_iff.mpr (out.imp And.left And.left)

theorem Outcome.entry (out : Outcome w e l h original s) (ip : s.cpu.RIP = Kernel.Spec.PinnedKernel.pinnedKernel.kernelEntryRip) :
    Success w e l h original s := by
  rcases out with ⟨_,ok⟩ | ⟨halt,_⟩
  · exact ok
  · exact (distinct (ip.symm.trans halt)).elim

theorem Outcome.halt (out : Outcome w e l h original s)
    (ip : s.cpu.RIP = KernelLinkMap.pinned.faultHaltPc) : Reset s := by
  rcases out with ⟨entry,_⟩ | ⟨_,reset⟩
  · exact (distinct (entry.symm.trans ip)).elim
  · exact reset

theorem Safe.checked (safe : Safe w l original s)
    (finish : terminal s = true → Outcome w e l h original s) :
    Checked w e l h original s :=
  ⟨safe.ring,(executable_iff _).mpr safe.text,safe.ram,
    fun ip => (finish (terminal_iff.mpr (.inl ip))).entry ip,
    fun ip => (finish (terminal_iff.mpr (.inr ip))).halt ip⟩

theorem Inputs.pc (ctx : Inputs w e l h cpu) :
    cpu.RIP = KernelLinkMap.pinned.longEntryPc := by
  obtain ⟨_,_,_,_,_,_,eq⟩ := ctx.long
  exact congrArg (·.RIP) eq

theorem Inputs.active (ctx : Inputs w e l h cpu) : terminal (initial cpu) = false := by
  unfold terminal
  change (cpu.RIP == _ || cpu.RIP == _) = false
  rw [ctx.pc]
  decide

theorem Inputs.safe (ctx : Inputs w e l h cpu) : Safe w l cpu.external (initial cpu) := by
  obtain ⟨_,_,_,_,_,_,eq⟩ := ctx.long
  refine ⟨congrArg (·.CPL) eq,?_,fun _ _ _ => rfl,fun _ _ _ => .inl rfl⟩
  change inText cpu.RIP
  rw [ctx.pc]
  unfold inText
  decide

end Kernel.Proofs.Direct.PrepPlan
