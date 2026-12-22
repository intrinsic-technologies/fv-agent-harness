import Kernel.Proofs.ProcessFilePoolOpenHead

namespace Kernel.Proofs.Direct.ProcessOutside.OpenVisit.Pool
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Transport
open Kernel.Proofs.KernelObjects.Ramfs (inodeAddr inodeAddr_bounds fieldAddr_toNat)
open Direct.LoaderBoundary (AvoidCert Avoids)
open Registry.PC.Avoid (markOther)
open Registry.PC.Mx (unchanged)
open NetRun.DenialVisit (Widen LeafCert)
open SlotModel.FsRun SlotModel.FsRun.Open
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 950000
local notation "lm" => KernelLinkMap.pinned

def Masked (A : Addr → Prop) (p : Addr) : Prop :=
  OpenVisit.Release p ∨ ProcessFilePool.Headers p ∧ ¬ A p

def Row (r : Option Nat) (p : Addr) : Prop :=
  ∃ j, r = some j ∧ Window (0x211d60 + 24*j) 24 p

def Cell (p : Fin 16) (d : Fin 32) (q : Addr) : Prop :=
  Window (0x20d210 + 912*p.val + 776 + 4*d.val) 4 q

variable {A : Addr → Prop}

theorem narrow (q : Addr) (h : Widen (Masked A) q) : Widen Journal q := by
  rcases h with (old | ⟨row,_⟩) | pass
  · exact OpenVisit.widen q (.inl old)
  · exact .inl (.inl (.inr row.files))
  exact .inr pass

theorem store {a : Addr} {n : Nat} {v : BitVec n}
    (base : Avoids (Widen OpenVisit.Release) (Write.store a v).journal)
    (hi : a.toNat + n/8 ≤ 2^64) (inside : ∀ q, Window a.toNat (n/8) q → A q) :
    Avoids (Widen (Masked A)) (Write.store a v).journal := by
  have outside : Avoids (fun q => ¬ A q) (Write.store a v).journal :=
    .store base.1 (fun q h neg => neg (inside q h)) hi
  refine ⟨base.1,?_⟩
  rintro q b h ((old | ⟨_,neg⟩) | pass)
  · exact base.2 q b h (.inl old)
  · exact outside.2 q b h neg
  exact base.2 q b h (.inr pass)

open Kernel.Proofs.KernelObjects.FdPipe ForkTables OpenArgs
open SlotModel.FsRun.Open.Ofile

theorem fieldWrite {j : Nat} {n : Nat} {v : BitVec n} (hj : j < 128) (off : Nat)
    (fit : off + n/8 ≤ 24) :
    Avoids (Widen (Masked (Row (some j)))) (Write.store (ofileAddr j + BitVec.ofNat 64 off) v).journal := by
  have base := ofileAddr_nat j hj
  have ea : (ofileAddr j + BitVec.ofNat 64 off).toNat = 0x211d60 + 24*j + off := by
    rw [BitVec.toNat_add,base,BitVec.toNat_ofNat]
    omega
  refine Pool.store (OpenVisit.fileWrite (by omega) (by omega)) (by omega) ?_
  rintro q ⟨lo,hi⟩
  exact ⟨j,rfl,by omega,by omega⟩

theorem fieldWrite0 {j : Nat} {n : Nat} {v : BitVec n} (hj : j < 128) (fit : n/8 ≤ 24) :
    Avoids (Widen (Masked (Row (some j)))) (Write.store (ofileAddr j) v).journal := by
  have base := ofileAddr_nat j hj
  refine Pool.store (OpenVisit.fileWrite (by omega) (by omega)) (by omega) ?_
  rintro q ⟨lo,hi⟩
  exact ⟨j,rfl,by omega,by omega⟩

theorem fdWrite (p : Fin 16) (d : Fin 32) {n : Nat} {v : BitVec n} (off : Nat)
    (fit : off + n/8 ≤ 4) :
    Avoids (Widen (Masked (Cell p d))) (Write.store (fdAddr lm p d + BitVec.ofNat 64 off) v).journal := by
  have base := Direct.FsRecovery.descriptor_nat p d
  have hp := p.isLt
  have hd := d.isLt
  have ea : (fdAddr lm p d + BitVec.ofNat 64 off).toNat =
      0x20d210 + 912*p.val + 776 + 4*d.val + off := by
    rw [BitVec.toNat_add,base,BitVec.toNat_ofNat]
    omega
  refine Pool.store (OpenVisit.fdWrite p d off fit) (by omega) ?_
  rintro q ⟨lo,hi⟩
  exact ⟨by omega,by omega⟩

theorem fdWrite0 (p : Fin 16) (d : Fin 32) {n : Nat} {v : BitVec n} (fit : n/8 ≤ 4) :
    Avoids (Widen (Masked (Cell p d))) (Write.store (fdAddr lm p d) v).journal := by
  have base := Direct.FsRecovery.descriptor_nat p d
  have hp := p.isLt
  have hd := d.isLt
  refine Pool.store (OpenVisit.fdWrite0 p d fit) (by omega) ?_
  rintro q ⟨lo,hi⟩
  exact ⟨by omega,by omega⟩

theorem inc {x : View} {i : Nat} (hi : i < 256) (pc : x.pc = 0x2021ab)
    (refAddr : x.regs[8] = inodeAddr i + 32) :
    LeafCert Journal 3 x (fun y => y.pc = 0x2021c0 ∧ y.regs = Vector.set x.regs 0 x.regs[10] ∧
      y.ram = addRef x.ram i) := by
  have bounds := inodeAddr_bounds hi
  have pos : (inodeAddr i + 32).toNat = (inodeAddr i).toNat + 32 :=
    fieldAddr_toNat hi (c := 32) (by decide)
  apply AvoidCert.atPc pc
  jstep (markOther _ _ ip2021ab rfl unchanged rfl) with [incMem32X,refAddr]
  · exact (SlotModel.FsRecovery.Inode.inode hi).sub 32 4 (by decide)
  · refine guardStore (a := inodeAddr i + 32)
      (Paths.inodeWrite (off := 32) hi (by decide))
      (by omega) ?_
    intro q win
    apply Guard.apart hi (d := 32) (k := 4) (by decide) (.inl (by decide))
    unfold Window at win ⊢
    omega
  jstep (markOther _ _ ip2021ae rfl unchanged rfl) with []
  all_goals try exact trivial
  jstep (markOther _ _ ip2021b1 rfl unchanged rfl) with []
  all_goals try exact trivial
  exact .done ⟨rfl,rfl,rfl⟩

end Kernel.Proofs.Direct.ProcessOutside.OpenVisit.Pool
