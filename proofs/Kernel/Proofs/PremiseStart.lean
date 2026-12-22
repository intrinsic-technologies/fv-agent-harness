import Kernel.Proofs.ConfiguredBoot
import Kernel.Proofs.PremiseMemory
import Kernel.Proofs.LoaderSpanEntry
import Kernel.Proofs.Initial

noncomputable section

namespace Kernel.Proofs.Premise
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Elf Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.GrubBoot Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Kernel.Spec.World Kernel.Spec.PacketFilter Kernel.Proofs.Direct

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

private def handoff (d : Destination) (m : Ram) : Ram :=
  let r := ramWriteU32 (loadSegments (configuredBytes d) m) Kernel.Spec.PinnedKernel.pinnedKernel.bootMbMagicAddr 0x2badb002
  let r := ramWriteU32 r Kernel.Spec.PinnedKernel.pinnedKernel.bootMbInfoAddr loader.info.toNat.toUInt32
  let r := ramWriteBytes r c6iMetalLayout.bootTables.base
    (ramReadBytes r KernelLinkMap.pinned.gdtTemplateAddr 64)
  let r := installBootPageTables c6iMetalLayout
    (zeroPhysRange ⟨c6iMetalLayout.pageTables.base,0x9000⟩ r)
  earlyIdt Kernel.Spec.PinnedKernel.pinnedKernel r

private def recorded : X86.State Ram :=
  { (default : X86.State Ram) with
    MXCSR := c6iMetalRegs.mxcsr
    FP87_Control := c6iMetalRegs.x87Control
    FP87_Tag_Word := 0xFFFF
    FP87_FIP := c6iMetalRegs.x87LastInstr
    FP87_FDP := c6iMetalRegs.x87LastData
    IA32_FMASK := c6iMetalRegs.fmask }

variable (d : Destination)

def cpu : X86.State Ram := longCpu env recorded (handoff d (zeroLinearPadding raw))

theorem linear : LongEntryLinear (configured d) loader env (cpu d) :=
  ⟨raw, loadSegments (configuredBytes d) (zeroLinearPadding raw),
    raw_backed_low, raw_backed_high, raw_apertures,
    Configured.load d (zeroLinearPadding raw),
    (longCpu_idem env recorded (handoff d (zeroLinearPadding raw))).symm⟩

theorem cpu_present : Present (cpu d).external := by
  have keep : Frame region.contains (zeroLinearPadding raw) (cpu d).external :=
    LoaderSpan.safe_handoff_for (configuredBytes d) (s := region) (by unfold SafeSpan; decide)
      loader (zeroLinearPadding raw)
  intro p hp
  refine (keep p hp).trans ((zeroLinearPadding_outside (ram := raw) (pa := p) ?_).trans
    (raw_present p hp))
  intro r hr
  change 0x100000 ≤ p.toNat ∧ p.toNat < 0x200000 at hp
  simp only [linearPaddingRanges, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl <;>
    simp only [PhysRange.contains, BitVec.toNat_ofNat] <;> omega

def networkWorld (mac : MacAddr) : InitialWorld :=
  {world with netCfg := effectiveCfg (configured d) mac, deviceMac := mac}

theorem valid_networkWorld (mac : MacAddr) :
    (networkWorld d mac).ValidFor (configured d).layout (configured d).netCfg :=
  Configured.validForFilter valid_world d.filter mac

theorem model_boot (mac : MacAddr) : ∃ b, Booted (configured d) (networkWorld d mac) env b :=
  Configured.bootExists d (valid_networkWorld d mac) valid_env

end Kernel.Proofs.Premise
