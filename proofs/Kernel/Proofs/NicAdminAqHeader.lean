import Kernel.Proofs.NicAdminAqSites
import Kernel.Proofs.FlowCertDwords
import Kernel.Proofs.FlowCertGuardOps

namespace Kernel.Proofs.Direct.NicAdmin.Submit
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Guarantees
open scoped X86.Runtime.Syntax X86.Machine.Hardware
open FlowCert
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {x : View} {a : Addr} {h : Nat} {op : BitVec 8}

theorem entryAdd (hh : h < 13) :
    bump (h*64) + 0x1601000#64 = Tx.adminSqEntryAddr h := by
  rw [Tx.adminSqEntryAddr,Nat.mod_eq_of_lt (show h < 32 by omega),
    Nat.mul_comm 64, Nat.add_comm, BitVec.ofNat_add]
  rfl

theorem entryOr (hh : h < 13) :
    bump (h*64) ||| 0x1601000#64 = Tx.adminSqEntryAddr h := by
  rw [← entryAdd hh]
  have eq : ∀ i : Fin 13, bump (i.val*64) ||| 0x1601000#64 =
      bump (i.val*64) + 0x1601000#64 := by decide +kernel
  exact eq ⟨h,hh⟩

theorem entryOpcode (hh : h < 13) :
    bump (h*64) + 0x1601002#64 = Tx.adminSqEntryAddr h + 2 := by
  rw [← entryAdd hh,BitVec.add_assoc]
  rfl

def header (m : Ram) (h : Nat) (op : BitVec 8) :=
  memStore (memStore m (Tx.adminSqEntryAddr h) (BitVec.ofNat 16 h))
    (Tx.adminSqEntryAddr h + 2) op

theorem putId (pc : x.pc = 0x209db9) (hh : h < 13)
    (offset : x.regs[0] = bump (h*64)) (tag : x.regs[13] = bump h) :
    GuardPath 1 x (fun y => y.pc = 0x209dc1 ∧ y.regs = x.regs ∧
      y.ram = memStore x.ram (Tx.adminSqEntryAddr h) (BitVec.ofNat 16 h)) := by
  refine GuardPath.issue (.inr dma209db9) pc ?_ fun _ => ?_
  · change Inside Dma (x.regs[0] + 0x1601000#64) 2
    rw [offset,entryAdd hh]
    simpa using (adminInside h).sub 0 2 (by decide)
  · apply GuardPath.done
    refine ⟨?_,rfl,?_⟩
    · change x.pc + 8 = 0x209dc1
      rw [pc]; rfl
    · change memStore x.ram (x.regs[0] + 0x1601000#64) (x.regs[13].setWidth 16) = _
      rw [offset,entryAdd hh,tag,bump,BitVec.setWidth_ofNat_of_le (by decide)]

theorem putOpcode (pc : x.pc = 0x209dc1) (hh : h < 13)
    (offset : x.regs[0] = bump (h*64)) (di : x.regs[7] = a)
    (buf : Inside Workspace a 64) (byte : memLoad x.ram (a+2) 8 = op) :
    GuardPath 2 x (fun y => y.pc = 0x209dcb ∧ KeepsRegs [1] x.regs y.regs ∧
      y.ram = memStore x.ram (Tx.adminSqEntryAddr h + 2) op) := by
  apply GuardPath.atPc pc
  path_reg ip209dc1 with [Form.read8,di]
  · exact (buf.sub 2 1 (by decide)).mono fun _ hp => .inl hp
  refine GuardPath.issue (.inr dma209dc5) rfl ?_ fun _ => ?_
  · direct_regs [dma8,Form.store8,offset,entryOpcode hh]
    exact (adminInside h).sub 2 1 (by decide)
  · direct_regs [dma8,Form.store8,offset,entryOpcode hh]
    refine GuardPath.done ⟨rfl,?_,?_⟩
    · intro j hj keep
      simp at keep
      simp [Ne.symm keep]
    · simpa using congrArg (memStore x.ram (Tx.adminSqEntryAddr h + 2)) byte

theorem point (pc : x.pc = 0x209dcb) (hh : h < 13) (offset : x.regs[0] = bump (h*64)) :
    GuardPath 3 x (fun y => y.pc = 0x209de0 ∧ y.regs[0] = Tx.adminSqEntryAddr h ∧
      y.regs[1] = 1 ∧ KeepsRegs [0,1] x.regs y.regs ∧ y.ram = x.ram) := by
  apply GuardPath.atPc pc
  path_reg ip209dcb with [aqAddress,offset]
  path_direct ip209dd1
  path_direct ip209dd6
  refine GuardPath.done ⟨rfl,?_,by simp,?_,rfl⟩
  · simpa using entryOr hh
  · intro j hj keep
    simp at keep
    simp [Ne.symm keep.1,Ne.symm keep.2]

structure Header (h : Nat) (op : BitVec 8) (x y : View) : Prop where
  pc : y.pc = 0x209de0
  slot : y.regs[0] = Tx.adminSqEntryAddr h
  index : y.regs[1] = 1
  keep : KeepsRegs [0,1] x.regs y.regs
  ram : y.ram = header x.ram h op

theorem putHeader (pc : x.pc = 0x209db9) (hh : h < 13)
    (offset : x.regs[0] = bump (h*64)) (tag : x.regs[13] = bump h)
    (di : x.regs[7] = a) (buf : Inside Workspace a 64) (stack : a.toNat+64 ≤ 0x1240000)
    (byte : memLoad x.ram (a+2) 8 = op) : GuardPath 6 x (Header h op x) := by
  refine (putId pc hh offset tag).bind (m := 5) ?_
  rintro y ⟨yp,yr,ym⟩
  have sep : Separate (Tx.adminSqEntryAddr h) (16/8) (a+2) (8/8) := by
    have loc : (Tx.adminSqEntryAddr h).toNat = 0x1601000 + 64*(h%32) :=
      addr_nat (n := 0x1601000 + 64*(h%32)) (by omega)
    have off : (a+2).toNat = a.toNat+2 := addr_sum a 2 (by omega)
    unfold Separate
    omega
  have rd : memLoad y.ram (a+2) 8 = op := by rw [ym,read_past _ _ _ _ _ sep,byte]
  refine (putOpcode yp hh (by rw [yr,offset]) (by rw [yr,di]) buf rd).bind (m := 3) ?_
  rintro z ⟨zp,zr,zm⟩
  rw [yr] at zr
  refine (point zp hh ((zr 0 (by decide) (by decide)).trans offset)).weaken ?_
  rintro t ⟨tp,ax,cx,tr,tm⟩
  refine ⟨tp,ax,cx,(zr.mono (by simp)).trans tr,?_⟩
  rw [tm,zm,ym]
  rfl

end Kernel.Proofs.Direct.NicAdmin.Submit
