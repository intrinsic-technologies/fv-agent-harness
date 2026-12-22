import Harness.Proofs.ProcessServiceLaunch
import Harness.Proofs.ProcessSlotTransport
import Harness.Proofs.Broker.Calls
import Harness.Proofs.Broker.SlotPatch

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec.Layout Kernel.Spec.Guarantees Kernel.Spec.Platform
open _root_.Harness.Proofs.ProcessSlotTransport
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

variable {home : Window.Home} {pages : Window.Present} {p : Fin 16}
    {s t : Virtual.Cpu home pages} {trace : TraceStates} {k l : Nat} {x y : PlatformState}
    {ptr : Word} {n : Nat} {out : Word → Prop} {known more : Nat → Bool}

private theorem bytePosition {v : Nat} (live : Window.IsMapped pages v) (p : Fin 16) :
    (slotByte p v).toNat = (c6iMetalLayout.slotBase p).toNat + (v - 0x100000000) := by
  have high : v < 0x104000000 := live.2.1
  have small : ∀ i : Fin 16, (c6iMetalLayout.slotBase i).toNat + 2^32 ≤ 2^64 := by decide
  have := small p
  rw [slotByte,BitVec.toNat_add_of_lt] <;>
    simp only [BitVec.toNat_ofNat,Window.startVA] <;> omega

theorem serviceByteInside {v : Nat} (live : Window.IsMapped pages v) (p : Fin 16) :
    (c6iMetalLayout.slotRange p).contains (slotByte p v) := by
  have high : v < 0x104000000 := live.2.1
  have size : ∀ i : Fin 16, 0x4000000 ≤ c6iMetalLayout.slotSize i := by decide
  have := size p
  rw [PhysRange.contains,LayoutConfig.slotRange,bytePosition live]
  dsimp only
  omega

private theorem outsideOutput (map : WindowMapped pages p x.cpu.external)
    (area : Window.Span pages ptr.toNat n) {v : Nat} (live : Window.IsMapped pages v)
    (off : v < ptr.toNat ∨ ptr.toNat+n ≤ v) :
    ¬ ProcessView.Buffer x p ptr.toNat n (slotByte p v) := by
  rintro ⟨i,lt,dest⟩
  have hit := area i lt
  have eq := Slot.ProcessLaunch.userByteAddress_unique (map _ hit) dest
  have pos := congrArg BitVec.toNat eq
  rw [bytePosition hit,bytePosition live] at pos
  have lo : 0x100000000 ≤ v := live.1
  have low : 0x100000000 ≤ ptr.toNat+i := hit.1
  omega

theorem serviceCopyOut (before : Agree p known s x)
    (map : WindowMapped pages p x.cpu.external)
    (area : Window.Span pages ptr.toNat n) (frame : ProcessView.Frame p x y out)
    (bound : ∀ z, out z → ProcessView.Buffer x p ptr.toNat n z)
    (delta : Binary.Change s t ptr.toNat (ptr.toNat+n))
    (copy : ∀ i < n, PhysicalMemory.read t.external (bump ptr i) =
      PhysicalMemory.read y.cpu.external (slotByte p (ptr.toNat+i)))
    (regs : RegAgree more t y.cpu) :
    Agree p more t y ∧ WindowMapped pages p y.cpu.external := by
  refine ⟨⟨regs,?_⟩,fun v hv => (frame.mappings _ _ _).mp (map v hv)⟩
  intro v live
  by_cases off : v < ptr.toNat ∨ ptr.toNat+n ≤ v
  · have high : v < 0x104000000 := live.2.1
    have span : (BitVec.ofNat 64 v).toNat = v := by rw [BitVec.toNat_ofNat]; omega
    rw [delta.other _ (by rw [span]; exact off),before.bytes _ live]
    exact (frame.bytes _ (serviceByteInside live p)
      (fun h => outsideOutput map area live off (bound _ h))).symm
  · have pos : v = ptr.toNat + (v-ptr.toNat) := by omega
    have addr : BitVec.ofNat 64 v = bump ptr (v-ptr.toNat) := by
      apply BitVec.eq_of_toNat_eq
      have high : v < 0x104000000 := live.2.1
      rw [BitVec.toNat_ofNat,Window.advanced area (by omega)]; omega
    rw [addr,copy _ (by omega),← pos]

theorem serviceResumeKept (before : Agree p known s (trace k)) (after : Agree p more t (trace l))
    (regs : ProcessView.Registers trace k l) :
    stackPtr t = stackPtr s ∧ Kept s t ∧ t.RIP = (trace (k+1)).cpu.GPR[1] := by
  refine ⟨?_,?_,after.regs.rip.trans regs.ip⟩
  · change t.GPR[4] = s.GPR[4]
    rw [before.regs.gpr ⟨4,by decide⟩,after.regs.gpr ⟨4,by decide⟩]
    exact regs.gpr 4 (by decide) (by decide)
  · intro j ok
    simp only [preserved,List.mem_cons,List.not_mem_nil,or_false] at ok
    rcases ok with rfl | rfl | rfl | rfl | rfl | rfl
    · change t.GPR[3] = s.GPR[3]
      rw [before.regs.gpr ⟨3,by decide⟩,after.regs.gpr ⟨3,by decide⟩]
      exact regs.gpr 3 (by decide) (by decide)
    · change t.GPR[5] = s.GPR[5]
      rw [before.regs.gpr ⟨5,by decide⟩,after.regs.gpr ⟨5,by decide⟩]
      exact regs.gpr 5 (by decide) (by decide)
    · change t.GPR[12] = s.GPR[12]
      rw [before.regs.gpr ⟨12,by decide⟩,after.regs.gpr ⟨12,by decide⟩]
      exact regs.gpr 12 (by decide) (by decide)
    · change t.GPR[13] = s.GPR[13]
      rw [before.regs.gpr ⟨13,by decide⟩,after.regs.gpr ⟨13,by decide⟩]
      exact regs.gpr 13 (by decide) (by decide)
    · change t.GPR[14] = s.GPR[14]
      rw [before.regs.gpr ⟨14,by decide⟩,after.regs.gpr ⟨14,by decide⟩]
      exact regs.gpr 14 (by decide) (by decide)
    · change t.GPR[15] = s.GPR[15]
      rw [before.regs.gpr ⟨15,by decide⟩,after.regs.gpr ⟨15,by decide⟩]
      exact regs.gpr 15 (by decide) (by decide)

end JobChannel.HTTPS.Agent.ServiceElf.Transport
