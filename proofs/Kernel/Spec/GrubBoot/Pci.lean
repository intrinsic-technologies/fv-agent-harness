import Kernel.Spec.PageTable

namespace Kernel.Spec.GrubBoot
open X86 X86.Machine Kernel.Spec.Layout Kernel.Spec.Elf Kernel.Spec.PacketFilter
open Kernel.Spec.Platform

def bridge : Nat := 0x2e08   -- 2e:01.0 PCIe root port / bridge

def endpoint : Nat := 0x3000 -- 30:00.0 AWS ENA network controller

def serial : Nat := 0xc100   -- c1:00.0 PCI 16550A serial UART

namespace PciReg

def vendorDevice   : Nat := 0x00

def command        : Nat := 0x04

def classRev       : Nat := 0x08

def headerType     : Nat := 0x0c

def bar0           : Nat := 0x10

def busNumbers     : Nat := 0x18

def memWindow      : Nat := 0x20

def prefMemWindow  : Nat := 0x24

def prefBaseUpper  : Nat := 0x28

def prefLimitUpper : Nat := 0x2c

end PciReg

def resetBars : List UInt32 := [0, 0, 12, 0, 0, 0]

def masks : List UInt32 := [0xffffe000, 0xffffe000, 0xffc0000c, 0xffffffff, 0, 0]

def placed : List UInt32 := [0xa8000000, 0xa8004000, 0xfd00000c, 0x22ff, 0, 0]

def apertures : List PhysRange :=
  [⟨0xa8000000#64, 0x200000⟩, ⟨0x22fffd000000#64, 0x1000000⟩, Uart.page]

/-- Not modelled, assumed: no overlapping bus decoders, no prior pending DMA, and a 2900 MHz
invariant TSC. -/
structure Hardware where
  config   : Nat → Nat → UInt32
  barMasks : List UInt32

def Hardware.Contract (h : Hardware) : Prop :=
  h.barMasks.length = 6

def Hardware.endpointSupported (h : Hardware) : Prop :=
  let c := h.config
  c endpoint PciReg.vendorDevice = 0xec201d0f ∧
  c endpoint PciReg.classRev >>> 8 = 0x020000 ∧
  c endpoint PciReg.headerType &&& 0xff0000 = 0 ∧
  h.barMasks = masks

def Hardware.bridgeSupported (h : Hardware) : Prop :=
  let c := h.config
  c bridge PciReg.vendorDevice = 0xbec21d0f ∧
  c bridge PciReg.classRev >>> 16 = 0x0604 ∧
  c bridge PciReg.headerType &&& 0x7f0000 = 0x010000 ∧
  c bridge PciReg.command &&& 6 = 6 ∧
  c bridge PciReg.busNumbers &&& 0xffffff = 0x30302e ∧
  c bridge PciReg.memWindow = 0xa810a800 ∧
  c bridge PciReg.prefMemWindow = 0xfdf1fd01 ∧
  c bridge PciReg.prefBaseUpper = 0x22ff ∧
  c bridge PciReg.prefLimitUpper = 0x22ff

def Hardware.serialSupported (h : Hardware) : Prop :=
  let c := h.config
  c serial PciReg.vendorDevice = 0x82501d0f ∧
  c serial PciReg.classRev >>> 16 = 0x0700 ∧
  c serial PciReg.headerType &&& 0x7f0000 = 0 ∧
  c serial PciReg.command &&& 2 = 2 ∧
  c serial PciReg.bar0 = 0xea600000

def Hardware.siblingSlotsEmpty (h : Hardware) : Prop :=
  ∀ i : Nat, 1 ≤ i → i < 32 → h.config (endpoint + i * 8) PciReg.vendorDevice &&& 0xffff = 0xffff

/-- The bare-metal AWS `c6i.metal` PCIe topology. -/
def Hardware.Supported (h : Hardware) : Prop :=
  h.endpointSupported ∧ h.bridgeSupported ∧ h.serialSupported ∧ h.siblingSlotsEmpty

structure Pci where
  latch   : UInt32 := 0
  bars    : List UInt32 := resetBars
  command : UInt16 := 0

def Pci.bdf (p : Pci) : Nat := (p.latch.toNat / 256) % 65536

def Pci.reg (p : Pci) : Nat := p.latch.toNat % 256

def Pci.bar (p : Pci) : Bool := p.bdf == endpoint && PciReg.bar0 ≤ p.reg && p.reg ≤ 0x24

def Pci.selected (p : Pci) : Bool :=
  p.latch &&& 0xff000003 == 0x80000000 &&
  ((p.bdf == endpoint && (p.reg ≤ PciReg.headerType || p.bar)) ||
   (p.bdf == bridge &&
     [PciReg.vendorDevice, PciReg.command, PciReg.classRev, PciReg.headerType,
      PciReg.busNumbers, PciReg.memWindow, PciReg.prefMemWindow,
      PciReg.prefBaseUpper, PciReg.prefLimitUpper].contains p.reg) ||
   (p.bdf == serial && p.reg ≤ PciReg.bar0) ||
   (endpoint < p.bdf && p.bdf < endpoint + 256 && p.bdf % 8 == 0 && p.reg == PciReg.vendorDevice))

def Pci.read (p : Pci) (h : Hardware) : UInt32 :=
  if p.bar then p.bars.getD ((p.reg - PciReg.bar0) / 4) 0
  else if p.bdf == endpoint && p.reg == PciReg.command then
    (h.config endpoint PciReg.command &&& 0xffff0000) ||| p.command.toUInt32
  else h.config p.bdf p.reg

def transaction (h : Hardware) (p : Pci) :
    List PortReadEvent → List PortWriteEvent → Option Pci
  | [], [] => some p
  | [r], [] => do
    guard (p.selected && r.port == 0xcfc && r.width == 4 && r.value == p.read h)
    return p
  | [], [w] => do
    if w.port == 0xcf8 then
      let next := { p with latch := w.value }
      guard (w.width == 4 && next.selected)
      return next
    guard (p.selected && w.port == 0xcfc && p.bdf == endpoint)
    if p.reg == PciReg.command then
      guard (w.width == 2 && (w.value == 0 || (w.value == 6 && p.bars == placed)))
      return { p with command := w.value.toUInt16 }
    guard (w.width == 4 && p.bar && p.command == 0)
    let n := (p.reg - PciReg.bar0) / 4
    guard (w.value == 0xffffffff || w.value == resetBars.getD n 0 || w.value == placed.getD n 0)
    let mask := h.barMasks.getD n 0
    let v := if w.value == 0xffffffff then mask else
      ((w.value &&& mask) ||| resetBars.getD n 0)
    return { p with bars := p.bars.set n v }
  | _, _ => none

@[instance_reducible] def bindings (env : PlatformEnv) (h : Hardware) (p : Pci) (k : Nat) :
    X86.Machine.Bindings :=
  { mkStepBindings env.staticBindings (env.clock.sample k) with
    portRead := { call := fun port size => do
      let value := BitVec.ofNat size.toNat (p.read h).toNat
      X86.Runtime.traceEvent "platform.io_read"
        (encodePortPayload port.toNat.toUInt16 ((size.toNat + 7) / 8) value.toNat.toUInt32)
      pure value } }

end Kernel.Spec.GrubBoot
