import Harness.Proofs.HighLinesProgress
import Harness.Proofs.ProcessScrubCleanWalk
import Harness.Proofs.ServiceHistoryMemory

set_option autoImplicit false
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.HighLines
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec.PacketFilter
open _root_.Harness.Spec.Headline _root_.Harness.Proofs.Headline.Transport
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open Http Http.Cpu
open ToolsArgs (CStringAt)

abbrev SafePC (pc : Word) : Prop :=
  pc ≠ pcAt 0x49b8 ∧ pc ≠ pcAt 0x1a82 ∧ pc ≠ pcAt 0x18cc

def ProtectedEqual : Prop :=
  ∀ {s : Slot.CPU} {ra : Word} {xs ys : Bytes},
    Saved s 0x2261 1 [ra] → ra.toNat < memoryLimit Slot.Mem → SafeReturn ra →
    CStringAt s (gpr s 7) xs → CStringAt s (gpr s 6) ys →
    (gpr s 7).toNat + xs.length + 9 ≤ (stackPtr s).toNat →
    (gpr s 6).toNat + ys.length + 9 ≤ (stackPtr s).toNat →
    Launch.Machine.srcEnd + 8 ≤ (stackPtr s).toNat → SafePC ra →
    ∃ u, CleanProtectedWalk s u ∧ ReadyToStep u ∧ u.RIP = ra ∧ stackPtr u = stackPtr s + 8 ∧
      Kept s u ∧ gpr u 0 = boolWord (equal xs ys) ∧
      Binary.Change s u ((stackPtr s).toNat - 8) (stackPtr s).toNat

def ProtectedSizeAbove : Prop :=
  ∀ {s : Slot.CPU} {ra : Word} {xs : Bytes},
    Saved s 0x229e 7 [ra] → ra.toNat < memoryLimit Slot.Mem → SafeReturn ra →
    CStringAt s (gpr s 7) xs →
    (gpr s 7).toNat + xs.length + 57 ≤ (stackPtr s).toNat →
    0 < (dword s 6).toNat → DataWritable s (gpr s 2) 4 →
    (stackPtr s).toNat + 8 ≤ (gpr s 2).toNat →
    Launch.Machine.srcEnd + 56 ≤ (stackPtr s).toNat → SafePC ra →
    ∃ u, CleanProtectedWalk s u ∧ SizeReturn s u ra (sizeOfField xs (dword s 6).toNat)

structure ProtectedOrdinary (A : Journal) : Prop where
  target : ∀ pc, A.dest pc → SafePC pc
  walk : ∀ {s u : Slot.CPU} {n : Nat} {z : Socket},
    A.visit n z s → CleanProtectedWalk s u → SameTransport s u → A.dest u.RIP →
    A.cut n ∨ ∃ m, n ≤ m ∧ (n = m → s = u) ∧ A.visit m z u ∧ A.span n m []

abbrev Room (strict : Bool) (s : Slot.CPU) (d : Nat) : Prop :=
  if strict then Secure.globalEnd + d ≤ (stackPtr s).toNat ∧
    (stackPtr s).toNat ≤ 0x103ff0000 else True

def ReadAtDepth (A : Journal) (strict : Bool) : Prop :=
  ∀ {n z s}, A.visit n z s → A.ready z s → Secure.Point s 0x178d 11 [pcAt 0x2368] →
    Room strict s 5216 →
    gpr s 7 = Secure.inBuf → gpr s 6 = 16384 → WritableRange s Secure.inBuf 16384 →
    A.cut n ∨ ∃ m y u bs, n < m ∧ A.visit m y u ∧ (bs ≠ [] → A.ready y u) ∧ y.prior = z.prior ∧
      A.span n m [bs] ∧ AppRead.Result s u bs

def TakeAtDepth (A : Journal) (strict : Bool) : Prop :=
  ∀ {n : Nat} {z : Socket} {s : Slot.CPU} {ra : Word} {xs : Bytes},
    A.visit n z s → A.ready z s →
    Secure.Point s 0x2345 13 [ra] → Room strict s 5232 →
    ra.toNat < memoryLimit Slot.Mem → SafeReturn ra → A.dest ra →
    BlockSpace s → ReadAhead s xs →
    A.cut n ∨ ∃ m y u byte rest bs, n < m ∧ A.visit m y u ∧ ([] ∉ bs → A.ready y u) ∧
      y.prior = z.prior ∧ ByteReturn s u ra xs byte rest ∧
      A.span n m bs ∧ (byte.isSome → [] ∉ bs) ∧
      ∀ more metadata, Http.take ⟨xs,bs ++ more,metadata⟩ =
        byte.map fun x => (x, (⟨rest,more,metadata⟩ : Http.Input))

def GetLineAtDepth (A : Journal) (strict : Bool) : Prop :=
  ∀ {n : Nat} {z : Socket} {s : Slot.CPU} {ra : Word} {xs : Bytes} {i : Nat},
    A.visit n z s → A.ready z s →
    Secure.Point s 0x21ee 19 [ra] → Room strict s 5280 →
    ra.toNat < memoryLimit Slot.Mem → SafeReturn ra → A.dest ra →
    LineSpace s → ReadAhead s xs → metaCount s = i → i ≤ 65536 →
    A.cut n ∨ ∃ m y u ans rest count bs, n < m ∧ A.visit m y u ∧ ([] ∉ bs → A.ready y u) ∧
      y.prior = z.prior ∧ LineReturn s u ra xs i ans rest count ∧
      A.span n m bs ∧ (ans.isSome → [] ∉ bs) ∧ Matches getLine xs i bs ans rest count

abbrev ProtectedReadTrace (A : Journal) := ReadAtDepth A true
abbrev ProtectedTakeTrace (A : Journal) := TakeAtDepth A true
abbrev ProtectedGetLineTrace (A : Journal) := GetLineAtDepth A true

def ProtectedReads : Prop :=
  ∀ {A : Journal}, ProtectedOrdinary A → ProtectedReadTrace A →
    ProtectedGetLineTrace A ∧ ProtectedTakeTrace A

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighLines
