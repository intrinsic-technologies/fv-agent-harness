import Kernel.Proofs.ProcRecoveryValidateCopy
import Kernel.Proofs.ProcRecoveryHeader
import Kernel.Proofs.ProcRecoveryTableBoot

namespace Kernel.Proofs.Direct.ProcRecovery.Validate
open X86.Machine X86Proofs Kernel.Proofs.KernelObjects.ElfLoader Kernel.Spec.World Kernel.Spec.Elf
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

structure Ready (s src info : Addr) (x y : View) : Prop where
  pc : y.pc = 0x206040
  sp : y.regs[4] = s+32
  bp : y.regs[5] = s+144
  error : y.regs[3] = negEnoexec
  r13 : y.regs[13] = info
  r15 : y.regs[15] = src
  entry : y.regs[0] = memLoad y.ram 0x629598 64
  count : y.regs[14] = (Count.value y.ram).setWidth 64
  magic : EhdrMagicValid y.ram
  frame : Frame (preserved s) (initial s x) y.ram

variable {s ret src info : Addr} {x y z : View}
variable {w : InitialWorld} {r : RoleLoader.Role}

theorem Read.ready (a : Read s src info x y) (b : Table.Post s y z)
    (magic : EhdrMagicValid z.ram) : Ready s src info x z := by
  refine ⟨b.pc,b.sp,(b.regs 5 (by decide) (by decide)).trans a.bp,
    (b.regs 3 (by decide) (by decide)).trans a.error,
    (b.regs 13 (by decide) (by decide)).trans a.r13,
    (b.regs 15 (by decide) (by decide)).trans a.r15,b.ax,b.count,magic,
    a.frame.trans (b.frame.mono ?_)⟩
  intro p q
  unfold preserved scratch Window at q
  unfold Table.outside Window
  omega

def stageCost (b : ByteArray) := headerCost + (18 + (17 + (Source.cost (56 * elfPhCount b) + 9)))

theorem stagedTable (h : Caller s ret src info x) (d : Source.Module w r src x.ram)
    (a : Ready s src info x y) (hdr : HeaderBytes y.ram (r.bytes w))
    (tbl : TableBytes y.ram (r.bytes w)) :
    ValidatedPhdrs y.ram (Count.value y.ram).toNat (elfSrcSize y.ram src) ∧
    ∃ i < (Count.value y.ram).toNat, phType y.ram (phAt i) = 1 ∧
      (phVa y.ram (phAt i)).toNat ≤ y.regs[0].toNat ∧
      y.regs[0].toNat < (phMemsz y.ram (phAt i) + phVa y.ram (phAt i)).toNat := by
  have source := h.moduleAfter a.frame d
  have count : (Count.value y.ram).toNat = elfPhCount (r.bytes w) := hdr.count
  have sz : elfSrcSize y.ram src = BitVec.ofNat 64 (r.bytes w).size := by
    apply BitVec.eq_of_toNat_eq
    rw [source.size,addr_nat (by have := d.image.elf.2.1; omega)]
  rw [count,sz,a.entry]
  obtain ⟨i,hi,ty,_,low,high⟩ := entry_segment hdr tbl d.image.elf
  exact ⟨tbl.valid d.image.elf,i,hi,ty,low,high⟩

end Kernel.Proofs.Direct.ProcRecovery.Validate
