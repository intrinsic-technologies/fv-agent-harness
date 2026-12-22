import Harness.Proofs.ProcessTransportCursor
import Harness.Proofs.ProcessServiceLaunch
import Harness.Proofs.ProcessSlotTransport
import Harness.Proofs.ProcessWire

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport

open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.CoreTransfer JobChannel.Startup JobChannel.Gate
open Kernel.Spec.Platform Kernel.Spec.PageTable
open _root_.Harness.Proofs.ProcessSlotTransport
open _root_.Harness.Proofs.ProcessWire (Send)
open scoped JobChannel.Startup.Virtual

attribute [local irreducible] _root_.Harness.Spec.Runtime.Run.state

variable {r : KernelRun} {t : Nat} {a : Send} {s : Slot.CPU} {f : ByteArray}

theorem postedFrame {known : Nat → Bool} (posted : _root_.Harness.Proofs.ProcessWire.Posted r t a)
    (map : WindowMapped Slot.pages 0 (r.state a.issue).cpu.external)
    (sim : Agree 0 known s (r.state a.issue))
    (ptr : gpr s 7 = Global.txf) (len : (gpr s 6).toNat = f.size)
    (bound : f.size ≤ 1514) (bytes : Resident s.external Global.txf f.data.toList) :
    a.frame = f := by
  have dest : regRdi (r.state a.issue).cpu = Global.txf := by
    have eq : regRdi s = regRdi (r.state a.issue).cpu := sim.regs.gpr ⟨7,by decide⟩
    exact eq.symm.trans ptr
  have count : (regRsi (r.state a.issue).cpu).toNat = f.size := by
    have eq : regRsi s = regRsi (r.state a.issue).cpu := sim.regs.gpr ⟨6,by decide⟩
    exact (congrArg BitVec.toNat eq.symm).trans len
  have area : Slot.Area Global.txf f.size := by
    exact .inl ⟨by decide,Nat.le_trans (Nat.add_le_add_left bound _) (by decide)⟩
  apply ByteArray.ext
  apply Array.ext (posted.size.symm.trans count)
  intro i ha hf
  have hit := area.span i hf
  have point := sim.bytes _ hit
  have addr : BitVec.ofNat 64 (Global.txf.toNat + i) = bump Global.txf i := by
    rw [BitVec.ofNat_add,BitVec.ofNat_toNat,BitVec.setWidth_eq]
    rfl
  rw [addr] at point
  have value := posted.data ⟨i,ha⟩
  rw [dest] at value
  obtain ⟨_,pa,walk,read⟩ := value
  have same := Slot.ProcessLaunch.userByteAddress_unique (map _ hit) walk
  rw [same] at point
  have copy := bytes i (by simpa only [Array.length_toList] using hf)
  rw [Array.getElem_toList] at copy
  exact Option.some.inj ((point.trans read).symm.trans copy)

end JobChannel.HTTPS.Agent.ServiceElf.Transport
