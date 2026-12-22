import Harness.Proofs.Broker.Arena
import Harness.Proofs.Virtual.Initial
import Harness.Proofs.Virtual.Data
import Harness.Proofs.Transfer.Prefix
import Harness.Proofs.Virtual.Populate

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 950000
namespace JobChannel.Broker.Linked.Binary.Slot3
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open Harness.Proofs.KernelSupport.Paging Harness.Proofs.KernelSupport.LifterPaging Kernel.Spec.Layout
open JobChannel.Startup.RingThree JobChannel.Startup.Window JobChannel.Startup.Virtual
open X86.Machine.Bindings.PhysicalAccess
open Harness.Proofs.KernelSupport.PagingFixture (platform)
scoped instance profile : Bindings := platform
variable {a : Home} {live : Present} {m : Slot a live}
  {s t u : Cpu a live} {img : ByteArray} {i j n : Nat} {x v : Word} {b : Bytes}

scoped instance isolated (a : Home) (live : Present) : Binary.Separate (Slot a live) where
  other := Virtual.read_other
  fetch _ _ _ := Iff.rfl

def pages (i : Nat) : Bool := decide (i < 516 ∨ (0x3ef0 ≤ i ∧ i < 0x3ff0))

theorem textSpan (ok : n ≤ 0x3000) : Span pages Startup.entry.toNat n := by
  change Span pages 0x100000000 n
  intro k lt
  simp only [IsMapped,startVA,extent,pages,decide_eq_true_eq]
  omega

theorem globalSpan : Span pages keyBase.toNat 0x20006a := by
  change Span pages 0x100003000 0x20006a
  intro k lt
  simp only [IsMapped,startVA,extent,pages,decide_eq_true_eq]
  omega

def stackPage : Word := 0x103fef000

theorem stackSpan : Span pages stackPage.toNat 4096 := by
  change Span pages 0x103fef000 4096
  intro k lt
  simp only [IsMapped,startVA,extent,pages,decide_eq_true_eq]
  omega

theorem usable (sp : Span live x.toNat b.length) (data : Resident m x b)
    (lo : x.toNat ≤ v.toNat) (hi : v.toNat+n ≤ x.toNat+b.length) :
    Usable m v n := by
  let k := v.toNat - x.toNat
  have sum : x.toNat+k = v.toNat := by unfold k; omega
  have atV : bump x k = v := by
    apply BitVec.toNat_inj.mp
    rw [advanced sp (by omega),sum]
  exact ⟨by rw [← sum]; exact subspan sp (by omega),by
    intro j lt
    have rd := data (k+j) (by omega)
    rw [bump_add,atV] at rd
    change (PhysicalMemory.read m (bump v j)).isSome
    rw [rd]; trivial⟩

theorem perms (ok : Usable s.external v n) (high : v.toNat+n ≤ ceiling) :
    DataReadable s v n ∧ DataWritable s v n :=
  ⟨⟨high,ok⟩,⟨high,ok,ok.1⟩⟩

end JobChannel.Broker.Linked.Binary.Slot3
