import Harness.Proofs.ProcessTransportCursorBoundary
import Harness.Proofs.ProcessTransportCursorPreserve
import Harness.Proofs.ProcessServiceLaunch

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open Kernel.Spec.PacketFilter
open _root_.Harness.Proofs.Headline.Transport (Socket)
open _root_.Harness.Proofs.ProcessSlotTransport (slotByte)
open _root_.Harness.Proofs.KernelSupport.LifterPaging (mapped_read)
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

variable {r : KernelRun} {j k n t : Nat} {s u : Slot.CPU}
  {cfg : FilterConfig} {z : Socket}

theorem Boundary.sameRead (a : Boundary r j s) (b : Boundary r j u) (x : Word) :
    PhysicalMemory.read u.external x = PhysicalMemory.read s.external x := by
  cases eq : (Window.view Slot.home Slot.pages).vaToPa x with
  | none => simp [PhysicalMemory.read,eq]
  | some p =>
    have live := (Window.translates.mp eq).1
    have same := (b.agree.bytes _ live).trans (a.agree.bytes _ live).symm
    rw [BitVec.ofNat_toNat,BitVec.setWidth_eq] at same
    exact same

theorem Boundary.change (a : Boundary r j s) (b : Boundary r j u) :
    Binary.Change s u 0 0 := by
  refine ⟨?_,fun x _ => a.sameRead b x⟩
  intro ty x size access
  refine ⟨access.1,?_⟩
  intro i lt
  rw [a.sameRead b]
  exact access.2 i lt

theorem Boundary.lifted (a : Boundary r j s) : Boundary r j (Slot.cpu r j) := by
  refine ⟨a.user,a.clear,a.root,a.mapped,⟨⟨rfl,fun _ => rfl,fun _ _ => rfl,
    fun _ => rfl,rfl⟩,?_⟩⟩
  intro v live
  have limit : v < 2^64 := by
    have hi := live.2.1
    change v < 4294967296 + 67108864 at hi
    omega
  let x := BitVec.ofNat 64 v
  have eq : x.toNat = v := Nat.mod_eq_of_lt limit
  have mapped : (Window.view Slot.home Slot.pages).vaToPa x = some (Slot.phys x) :=
    Window.translates.mpr ⟨by rw [eq]; exact live,rfl⟩
  rw [mapped_read _ mapped,Slot.ProcessLaunch.phys_eq,eq]
  rfl

theorem Boundary.liftIp (a : Boundary r j s) : (Slot.cpu r j).RIP = s.RIP :=
  a.agree.regs.rip.symm

theorem Boundary.liftGpr (a : Boundary r j s) (g : Reg) (small : g.toNat < 16 := by decide) :
    gpr (Slot.cpu r j) g = gpr s g :=
  (a.agree.regs.gpr ⟨g.toNat,small⟩).symm

theorem Boundary.bytes (a : Boundary r j s) (x : Word) :
    PhysicalMemory.read (Slot.cpu r j).external x = PhysicalMemory.read s.external x :=
  a.sameRead a.lifted x

theorem Boundary.rip (a : Boundary r j s) : (Slot.cpu r j).RIP = s.RIP :=
  a.liftIp

theorem Boundary.gpr (a : Boundary r j s) (i : Reg) (lt : i < 16) :
    JobChannel.Gate.gpr (Slot.cpu r j) i = JobChannel.Gate.gpr s i :=
  a.liftGpr i lt

theorem Boundary.liftChange (a : Boundary r j s) : Binary.Change s (Slot.cpu r j) 0 0 :=
  a.change a.lifted

theorem Boundary.liftSame (a : Boundary r j s) : SameTransport s (Slot.cpu r j) :=
  fun x _ => a.sameRead a.lifted x

theorem Linked.lifted (link : Linked r k n t cfg z s) :
    Linked r k n t cfg z (Slot.cpu r (k+n)) :=
  ⟨link.toBoundary.lifted,link.toAtCut,link.bound⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport
