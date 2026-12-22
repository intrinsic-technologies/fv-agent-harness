import Harness.Proofs.ServiceStepsSlot
import Harness.Proofs.Broker.SlotModel
import Harness.Proofs.CopyABI

noncomputable section

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.ServiceElf.Slot
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open Harness.Spec.Runtime Kernel.Spec.Layout Kernel.Spec.Platform Harness.Proofs.KernelSupport.LifterPaging

def pages (i : Nat) : Bool := decide (i < 0x13e9 ∨ 0x3ef0 ≤ i ∧ i < 0x3ff0)
abbrev home := Window.home (Window.large.1 0)
abbrev Mem := Virtual.Slot home pages
abbrev CPU := X86.State Mem

def cpu (r : KernelRun) (k : Nat) : CPU := lifted (Window.view home pages) (r.state k).cpu
def phys (x : Word) := Window.base home x.toNat

theorem phys_start : phys Launch.Machine.srcAddr = Kernel.Spec.PageTable.privatePage.base := rfl
theorem phys_base : phys 0x100000000 = c6iMetalLayout.slotBase 0 := rfl

def Area (x : Word) (n : Nat) :=
  (0x100000000 ≤ x.toNat ∧ x.toNat+n ≤ 0x1013e9000) ∨
  (0x103ef0000 ≤ x.toNat ∧ x.toNat+n ≤ 0x103ff0000)

variable {s t : CPU} {x y : Word} {n i lo hi : Nat} {data : Bytes} {m m' : Ram}

theorem Area.span (ok : Area x n) : Window.Span pages x.toNat n := by
  intro k hk
  unfold Area at ok
  simp only [Window.IsMapped,Window.startVA,Window.extent,pages,decide_eq_true_eq]
  omega

theorem Area.limit (ok : Area x n) : x.toNat+n ≤ memoryLimit Mem := by
  change x.toNat+n ≤ 0x104000000
  unfold Area at ok
  omega

theorem Area.part (ok : Area x n) (h : i+hi ≤ n) : Area (bump x i) hi := by
  rw [Area,Window.advanced ok.span (by omega)]
  unfold Area at ok
  omega

theorem inSlot (m : Mem) (ok : Area x n) (hi : i < n) :
    PhysicalMemory.read m (bump x i) = PhysicalMemory.read m.ram (bump (phys x) i) :=
  mapped_read _ (Window.reaches_byte home ok.span hi)

theorem resident (m : Mem) (ok : Area x data.length)
    (h : Pipes.HoldsBytes m.ram (phys x) data) : Resident m x data :=
  fun i lt => (inSlot m ok lt).trans (h.resident i lt)

def Backed (m : Ram) :=
  ∀ x : Word, Window.IsMapped pages x.toNat → (PhysicalMemory.read m (phys x)).isSome

theorem Backed.ok (h : Backed s.external.ram) (sp : Window.Span pages x.toNat n) :
    Virtual.Usable s.external x n := by
  refine ⟨sp,?_⟩
  intro i lt
  have eq := Window.reaches_byte home sp lt
  obtain ⟨valid,addr⟩ := Window.translates.mp eq
  rw [mapped_read s.external eq]
  have point := h _ valid
  unfold phys Window.base at point
  rw [addr] at point
  exact point

theorem Backed.perms (h : Backed s.external.ram) (ok : Area x n) :
    DataReadable s x n ∧ DataWritable s x n :=
  Slot3.perms (h.ok ok.span) ok.limit

def Preserved (m m' : Ram) (lo hi : Nat) :=
  ∀ x : Word, Window.IsMapped pages x.toNat → (x.toNat < lo ∨ hi ≤ x.toNat) →
    PhysicalMemory.read m' (phys x) = PhysicalMemory.read m (phys x)

def Text (m : Ram) :=
  ∀ i < 0x26d6b, PhysicalMemory.read m (bump (phys 0x100000000) i) =
    some (Kernel.Spec.Elf.baByte ServiceElf.image (0x1000+i))

theorem Text.mapped (h : Text s.external.ram) : Mapped ServiceElf.image s := by
  intro i hi
  rw [ServiceElf.width] at hi
  rw [ServiceElf.address,ServiceElf.origin]
  have ok : Area 0x100000000 0x26d6b := by unfold Area; decide
  refine ⟨?_,?_⟩
  · change (bump 0x100000000 i).toNat < 0x104000000
    rw [Window.advanced ok.span (by omega)]
    have : (0x100000000 : Word).toNat = 0x100000000 := rfl
    omega
  rw [Separate.fetch]
  exact (inSlot s.external ok hi).trans (h i hi)

end JobChannel.HTTPS.Agent.ServiceElf.Slot
