# Kernel guarantees: what is trusted and what was measured

The Lean files in this directory define each guarantee, and the comment on each guarantee lists
what it does not claim. This file records only what those files cannot show.

## What every statement trusts

1. **Coverage.** A program can leave the covered part of a run at any user instruction that the
   model does not implement. Nothing is stated from that instruction on. Applying a result to
   hardware needs the hardware to behave as modelled for the whole covered prefix.
2. **The x86-64 model.** Package `x86` at the commit in `PINS.toml`, with the platform bindings
   and processor capabilities in [Platform.lean](../Platform.lean).
3. **The network card model.** [Ena.lean](../Ena.lean) is written by hand. The machine has no
   IOMMU, and the model follows any address the driver gives the card. That the card stays inside
   its 4 MiB DMA window and 8 KiB BAR0 is proved (`DeviceConfinement`). That the real card derives
   its addresses from the driver's values as the model says is trusted.
4. **Firmware memory types.** `IA32_PAT` and the MTRRs hold the measured values listed in
   [Statement.lean](../Statement.lean).
5. **GRUB and the 32-bit start code.** Everything before `long_entry` (`0x2001da`) is trusted.
   Three more conditions are not modelled: no other PCI device decodes the kernel's device
   addresses, no DMA is pending from firmware, and the invariant TSC runs at 2,900 MHz.
6. **One processor.** The model has one logical CPU. The other processors of the 128-CPU server
   are assumed to stay halted.
7. **Network profile and quotas.** The pinned image holds the test destination
   `203.0.113.42:443` and the quotas 1,048,576 frames and 1 GiB. The theorems hold for every
   permitted destination ([Configured.lean](Configured.lean)). The quotas stay fixed.
8. **Provider and observer.** The hardware provider does not tamper with the processor, and
   nothing touches memory except the modelled CPU, network card and serial port. This excludes
   management firmware, other devices with direct memory access and physical access. Observers
   see the per-step observations, never raw memory. Incoming frames, device timing and
   interrupts are unrestricted. Power-off and reset are outside every statement.

## Measured on `c6i.metal`

A read-only register probe recorded the boot state on
two servers. [PremiseChecks.lean](PremiseChecks.lean) holds the values, each with its log line.
The comment on `longCpu` in [GrubBoot.lean](../GrubBoot.lean) says which register values are
assumed.

Where the model differs from the measurement:

| Register | Measured | Model |
|---|---|---|
| `IA32_MTRRCAP` | `0x7d0a` | `0x508`. The model rejects bit 12 (`PRMRR`). The ordinary MTRR lookup gives the same answer for both values on the 46-bit physical domain. |
| `SMRR` | active over `[0x78000000, 0x80000000)` | Not representable. The range lies in a reserved entry of the same boot's memory map and overlaps no usable entry. |
| Linear address width | 57 bits | 48 bits |

Not measured: `AET_EVENT_CTRL`, whose register address is not public, and whether an interrupt
is in delivery, which is not a register.

The x87 pointers differed between the two boots. The boot premise leaves them free.

The probe only reads, so the BAR sizes come from the
kernel's boot log. The PCI comparison covers only the
words that the specification lists. Thirty unlisted words read by the probe differ from the
all-ones default of the specification's example.

Not tested on hardware: non-maskable interrupts, offline and failed boots, the leftover AENQ
event race at disable, and any production network profile. Ring wrap and ENA teardown and fault
paths were tested there only in part, by separate test programs and not by this kernel.

## Checks of the measured data

| Check | What it establishes |
|---|---|
| [Boot witnesses](../../Proofs/PremiseCheck.lean) | `fullGuaranteePremisesInhabited`: valid starts exist for every permitted image. |
| [Memory map](PremiseChecks.lean) | `c6iMetalE820_accepted`: the recorded entries satisfy `MemoryMapAccepted`. |
