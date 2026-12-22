import X86.Machine.Step
import X86.Machine.Ram
import Kernel.Spec.Layout

/-! Boot-only transmitter on the bare-metal PCI 16550 UART. There is no receive channel. -/
namespace Kernel.Spec.Uart

open X86.Machine

def page : Layout.PhysRange := ⟨0xea600000#64, 4096⟩

structure Write where
  offset : Nat
  value : UInt8
  /-- A store at offset zero with the divisor latch (`LCR[7]`) closed. -/
  transmits : Bool
  deriving DecidableEq, Repr

structure Bus where
  ram : Ram
  status : UInt8
  writesRev : List Write := []
  storesRev : List (BitVec 64 × UInt8) := []

instance : PhysicalMemory Bus where
  read b a :=
    if a == page.base + 5 then (b.ram[a]?).map fun _ => b.status else b.ram[a]?
  write b a v :=
    let ram := b.ram.insert a v
    let b : Bus := { b with storesRev := (a, v) :: b.storesRev }
    if page.base.toNat ≤ a.toNat && a.toNat < page.base.toNat + page.size then
      let dlab : UInt8 := (b.ram[page.base + 3]?.getD 0) &&& 0x80
      let w : Write := ⟨a.toNat - page.base.toNat, v, a == page.base && dlab == 0⟩
      { b with ram, writesRev := w :: b.writesRev }
    else { b with ram }

def instruction [X86.Machine.Bindings] (cpu : X86.State Ram) (status : UInt8) :
    Option (StepResult Bus) :=
  let s : X86.State Bus := { cpu with external := { ram := cpu.external, status } }
  X86.Machine.step s

def stores [X86.Machine.Bindings] (cpu : X86.State Ram) (status : UInt8) :
    List (BitVec 64 × UInt8) :=
  match instruction cpu status with
  | some (.next t) => t.external.storesRev.reverse
  | _ => []

def runCpu [X86.Machine.Bindings] (cpu : X86.State Ram) (status : UInt8) :
    Option (StepResult Ram) × List Write :=
  match instruction cpu status with
  | some (.next t) => (some (.next { t with external := t.external.ram }), t.external.writesRev.reverse)
  | some (.ended ok t) => (some (.ended ok { t with external := t.external.ram }), [])
  | some (.failed err t) => (some (.failed err { t with external := t.external.ram }), [])
  | none => (none, [])

end Kernel.Spec.Uart
