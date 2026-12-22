import Kernel.Proofs.BootBookState
import Kernel.Proofs.BootPairDevice

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.BootPair
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

variable {w : InitialWorld} {source tail : PlatformEnv} {s : GrubBoot.State}
  {x y : PlatformState} {u v : BusCpu} {original : Ram} {d : Write} {eff : Effect}

omit [Kernel.Proofs.NetworkConfig] in
theorem uartDeclared {p : Addr} (hp : UartMemory p) : DeclaredMemory Kernel.Spec.PinnedKernel.pinnedKernel w p :=
  .inr (.inr (.inr (.inr (.inr (.inr hp)))))

omit [Kernel.Proofs.NetworkConfig] in
theorem mmioDeclared {p : Addr} (hp : MmioMemory w p) : DeclaredMemory Kernel.Spec.PinnedKernel.pinnedKernel w p :=
  hp.elim (fun h => declared_nic (.inr h)) uartDeclared

def DeclaredWrite (w : InitialWorld) : Write → Prop
  | .none => True
  | .store (n := n) a _ => ∀ i, i < n / 8 → DeclaredMemory Kernel.Spec.PinnedKernel.pinnedKernel w (a + BitVec.ofNat 64 i)

omit [Kernel.Proofs.NetworkConfig] in
theorem DeclaredWrite.keep (h : DeclaredWrite w d) (m : Ram) :
    AgreeOutside (DeclaredMemory Kernel.Spec.PinnedKernel.pinnedKernel w) (d.ram m) m := by
  cases d with
  | none => exact fun _ _ => rfl
  | @store n a v =>
    intro p hp
    exact memStore_getElem?_of_ne m a v p (fun i hi eq => hp (eq ▸ h i hi))

omit [Kernel.Proofs.NetworkConfig] in
private theorem uartByte (a : Addr) (b : UInt8) {l r : Uart.Bus}
    (control : peek l.ram (Uart.page.base + 3) = peek r.ram (Uart.page.base + 3))
    (log : l.writesRev = r.writesRev) :
    (PhysicalMemory.write l a b).writesRev = (PhysicalMemory.write r a b).writesRev := by
  change l.ram[Uart.page.base + 3]? = r.ram[Uart.page.base + 3]? at control
  simp only [PhysicalMemory.write]
  split <;> simp only [control,log]

omit [Kernel.Proofs.NetworkConfig] in
theorem uartJournal (d : Write) {l r : Uart.Bus}
    (control : peek l.ram (Uart.page.base + 3) = peek r.ram (Uart.page.base + 3))
    (log : l.writesRev = r.writesRev) :
    (d.bus l).writesRev = (d.bus r).writesRev := by
  cases d with
  | none => exact log
  | @store n a v =>
    change (memStore l a v).writesRev = (memStore r a v).writesRev
    unfold memStore
    generalize List.range (n / 8) = items
    induction items generalizing l r with
    | nil => exact log
    | cons i items ih =>
      rw [List.foldl_cons,List.foldl_cons]
      refine ih ?_ (uartByte _ _ control log)
      rw [(bus_put _ _ _).1,(bus_put _ _ _).1,peek_write,peek_write,control]

omit [Kernel.Proofs.NetworkConfig] in
theorem storeJournal (d : Write) {l r : Uart.Bus} (log : l.storesRev = r.storesRev) :
    (d.bus l).storesRev = (d.bus r).storesRev := by
  cases d with
  | none => exact log
  | store a v => simp only [Write.bus,BusMemory.stores,log]

omit [Kernel.Proofs.NetworkConfig] in
theorem BusPair.ofDeclared (rel : Rel w s original x y)
    (left : Realizes (input source x) u eff) (right : Realizes (input tail y) v eff)
    (allowed : DeclaredWrite w eff.write)
    (book : residue u = {residue v with traceEventsRev := v.traceEventsRev ++ s.cpu.traceEventsRev}) :
    BusPair w s original u v := by
  have trace : u.traceEventsRev = v.traceEventsRev ++ s.cpu.traceEventsRev :=
    congrArg (fun z : X86.State Unit => z.traceEventsRev) book
  refine ⟨trace,?_,?_,?_,?_,?_⟩
  · let fill := fun (z : X86.State Unit) (ip : Addr) (regs : Runtime.Array 32 Addr) (fl : Addr) =>
      ({z with external := u.external, RIP := ip, GPR := regs, RFLAGS := fl} : BusCpu)
    change fill (residue u) u.RIP u.GPR u.RFLAGS =
      fill {residue v with traceEventsRev := u.traceEventsRev} v.RIP v.GPR v.RFLAGS
    rw [book,trace,left.pc,left.regs,left.flags,right.pc,right.regs,right.flags]
  · rw [left.bus,right.bus]
    exact uartJournal _ (rel.mem (Uart.page.base + 3) (uartDeclared (by unfold UartMemory PhysRange.contains; decide))) rfl
  · rw [left.bus,right.bus]
    exact storeJournal _ rfl
  · rw [left.bus,right.bus,Write.projection,Write.projection]
    exact Write.pair (z := eff.write) (P := DeclaredMemory Kernel.Spec.PinnedKernel.pinnedKernel w)
      (m := y.cpu.external) (n := x.cpu.external) rel.mem
  · rw [left.bus,Write.projection]
    exact fun p hp => (allowed.keep x.cpu.external p hp).trans (rel.outside p hp)

omit [Kernel.Proofs.NetworkConfig] in
theorem BusPair.ofRecord {len : Nat} {use : Use} {taken : Addr → Bool}
    (rel : Rel w s original x y)
    (left : Realizes (input source x) u eff) (right : Realizes (input tail y) v eff)
    (allowed : DeclaredWrite w eff.write)
    (lbook : residue u = record len use taken (eraseBus (input source x)))
    (rbook : residue v = record len use taken (eraseBus (input tail y))) :
    BusPair w s original u v := by
  have book : residue u =
      {residue v with traceEventsRev := v.traceEventsRev ++ s.cpu.traceEventsRev} := by
    change residue u = {residue v with traceEventsRev := (residue v).traceEventsRev ++ s.cpu.traceEventsRev}
    rw [lbook,rbook,rel.erased source tail,record_trace]
  exact ofDeclared rel left right allowed book

end Kernel.Proofs.Direct.BootPair
