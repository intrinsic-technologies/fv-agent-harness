import Kernel.Proofs.NicAdminAttrValidationSites
import Kernel.Proofs.NicExecDirectionBase
import Kernel.Proofs.LoaderBoundaryDirectionReport
import Kernel.Proofs.NicAdminAttrByte
import Kernel.Proofs.NicAdminMacCopy

namespace Kernel.Proofs.Direct.NicAdmin.Attr.Validate
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
open NicExec (GuardCert)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

open Mac.Copy (index Source)
variable {w : InitialWorld} {x y z : View} {i : Nat}

def scanPc (i : Nat) : Addr := if i = 6 then 0x209a19 else 0x209a10

structure Scan (w : InitialWorld) (x : View) (i : Nat) (y : View) : Prop where
  pc : y.pc = scanPc i
  idx : y.regs[1] = index i
  zero : w.deviceMac = PacketFilter.zeroMac → y.regs[0].setWidth 8 = 0
  keep : KeepsRegs [0,1] x.regs y.regs
  ram : y.ram = x.ram

theorem scanStart (w : InitialWorld) (ip : x.pc = 0x209a07) : GuardCert 2 x (Scan w x 0) := by
  apply GuardCert.atPc ip
  guard_step ip209a07 with [Form.signed32,Form.assign]
  guard_step ip209a0e with [Form.xor_bits]
  refine .done ⟨rfl,?_,?_,?_,rfl⟩
  · simp [index,bump]
  · intro _
    simp
  · intro j hj ne
    simp at ne
    simp [Ne.symm ne.1,Ne.symm ne.2]

theorem scanBranch (f : StatusFlags) (j : Fin 6) :
    (if condHolds 5 (incSpec f (index j.val)).2 then (0x209a10 : Addr) else 0x209a19) =
      scanPc (j.val+1) := by
  have eq : ∀ t : Fin 6, (if !(index t.val + 1 == 0) then (0x209a10 : Addr) else 0x209a19) =
      scanPc (t.val+1) := by decide +kernel
  exact eq j

theorem scanAdvance (j : Fin 6) (ip : x.pc = 0x209a14) (idx : x.regs[1] = index j.val) :
    GuardCert 2 x (fun y => y.pc = scanPc (j.val+1) ∧
      y.regs = x.put 1 (index (j.val+1)) ∧ y.ram = x.ram) := by
  refine .issue ip209a14 ip trivial (fun _ => .nil) fun _ => ?_
  change GuardCert 1 ⟨x.pc+3,x.put 1 ((x.regs[1]+1).setWidth 64),
    (incSpec (StatusFlags.ofRFLAGS x.flags) x.regs[1]).2.store x.flags,x.ram⟩ _
  rw [ip,idx]
  refine GuardCert.jcc ip209a17 0x209a10 0x209a19 (by decide) rfl (by decide) rfl ?_
  refine .done ⟨?_,?_,rfl⟩
  · simp only [StatusFlags.ofRFLAGS_store,scanBranch]
  · have succ : ∀ t : Fin 6, (index t.val+1).setWidth 64 = index (t.val+1) :=
      by decide +kernel
    rw [succ j]

theorem Scan.read (pre : Scan w x i y) (lt : i < 6)
    (bx : x.regs[3] = 0x123fe98) (data : Source w x.ram) :
    GuardCert 1 y (fun z => z.pc = 0x209a14 ∧
      z.regs = y.put 0 (mergeGPR 8 (y.regs[0].setWidth 8 |||
        (MacLog.byte w ⟨i,lt⟩).toBitVec) y.regs[0]) ∧ z.ram = y.ram) := by
  have ip : y.pc = 0x209a10 := pre.pc.trans (ite_eq_right (Nat.ne_of_lt lt))
  have ea : y.ea macAddrMode 4 = 0x123feb8 + bump i := by
    have eq : ∀ j : Fin 6, 0x123fe98#64 + index j.val + 0x26#64 = 0x123feb8 + bump j.val :=
      by decide +kernel
    change y.regs[3] + (y.regs[1] <<< (0 : Nat)) + 0x26#64 = _
    rw [pre.keep 3 (by decide) (by decide),bx,pre.idx,BitVec.shiftLeft_zero]
    exact eq ⟨i,lt⟩
  refine .issue ip209a10 ip ?_ (fun _ => .nil) fun _ => .done ⟨?_,?_,rfl⟩
  · change Inside Inputs (y.ea macAddrMode 4) 1
    rw [ea]
    have ok : Inside Inputs 0x123feb8 6 := by direct_bounds
    exact ok.sub i 1 lt
  · change y.pc + 4 = _
    rw [ip]; rfl
  · change y.put 0 (mergeGPR 8 (y.regs[0].setWidth 8 |||
      memLoad y.ram (y.ea macAddrMode 4) 8) y.regs[0]) = _
    rw [ea,pre.ram,memLoad_8]
    change y.put 0 (mergeGPR 8 (y.regs[0].setWidth 8 |||
      ((peek x.ram (0x123feb8 + bump i)).getD 0).toBitVec) y.regs[0]) = _
    rw [data ⟨i,lt⟩]
    rfl

theorem zeroByte (zero : w.deviceMac = PacketFilter.zeroMac) (j : Fin 6) :
    (MacLog.byte w j).toBitVec = 0 := by
  unfold MacLog.byte
  rw [zero]
  exact (by decide +kernel :
    ∀ n : Fin 6, (Kernel.Spec.Elf.baByte PacketFilter.zeroMac.toBytes n.val).toBitVec = 0) j

theorem Scan.cycle (pre : Scan w x i y) (lt : i < 6)
    (bx : x.regs[3] = 0x123fe98) (data : Source w x.ram) :
    GuardCert 3 y (Scan w x (i+1)) := by
  refine (pre.read lt bx data).bind (m := 2) ?_
  rintro z ⟨ip,regs,ram⟩
  have idx : z.regs[1] = index i := by rw [regs]; simpa [View.put] using pre.idx
  refine (scanAdvance ⟨i,lt⟩ ip idx).weaken ?_
  rintro t ⟨pc,post,mem⟩
  refine ⟨pc,?_,?_,?_,mem.trans (ram.trans pre.ram)⟩
  · rw [post]; simp [View.put]
  · intro zero
    simp [post,regs,View.put,PrepParams.low_byte,pre.zero zero,zeroByte zero]
  · intro j hj ne
    have old := pre.keep j hj ne
    simp at ne
    simp [post,regs,View.put,Ne.symm ne.1,Ne.symm ne.2,old]

theorem scan (ip : x.pc = 0x209a07) (bx : x.regs[3] = 0x123fe98)
    (data : Source w x.ram) : GuardCert 20 x (Scan w x 6) :=
  (scanStart w ip).bind (m := 18) fun _ start =>
    GuardCert.iterate (Scan w x) (fun lt pre => pre.cycle lt bx data) 6 rfl start

end Kernel.Proofs.Direct.NicAdmin.Attr.Validate

namespace Kernel.Proofs.Direct.LoaderBoundary.Direction
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000
boundary_direction NicAdmin.Attr.Validate.scanStart
boundary_direction NicAdmin.Attr.Validate.scanAdvance
boundary_direction NicAdmin.Attr.Validate.Scan.read
boundary_direction NicAdmin.Attr.Validate.Scan.cycle
boundary_direction NicAdmin.Attr.Validate.scan
end Kernel.Proofs.Direct.LoaderBoundary.Direction
