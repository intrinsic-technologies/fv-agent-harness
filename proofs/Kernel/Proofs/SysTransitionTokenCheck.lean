import Kernel.Proofs.SysTransitionTokenSites
import Kernel.Proofs.SysTransitionPost

namespace Kernel.Proofs.Direct.SlotModel.SysTransition.Token
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Direct.LoaderBoundary (AvoidCert Avoids)
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1600000

def inode (m : Ram) : Addr := memLoad m 0x226bb0 64
def size (m : Ram) : Addr := memLoad m 0x226bb8 64
def block (m : Ram) : BitVec 32 := memLoad m 0x226c18 32
def pool (m : Ram) : Addr := memLoad m 0x20d000 64

def missing : Addr := 0xfffffffffffffffe
def invalid : Addr := 0xffffffffffffffea

structure Entry (x : View) : Prop where
  pc : x.pc = 0x200a3e
  sp : x.regs[4] = 0x123ff18
  ret : memLoad x.ram 0x123ff18 64 = 0x200cae
  proc : x.regs[7] = 0x20d210

structure Stage (x : View) (ip ax cx : Addr) (y : View) : Prop where
  pc : y.pc = ip
  err : y.regs[0] = ax
  len : y.regs[1] = cx
  keep : KeepsRegs [0,1] x.regs y.regs
  mem : y.ram = x.ram

variable {x y : View} {ax cx : Addr}

theorem insideFile {a : Addr} {n : Nat} (lo : 0x226bb0 ≤ a.toNat)
    (hi : a.toNat+n ≤ 0x226c1c) : Inside Inputs a n :=
  ⟨by omega,by omega,fun _ _ _ => Workspace.input (.inl ⟨by omega,by omega⟩)⟩

private theorem checkIdValue (entry : Entry x) (id : Addr)
    (rd : memLoad x.ram 0x226bb0#64 64 = id) :
    Code 3 x (Stage x (if id = 3 then 0x200a4f else 0x200aac) missing x.regs[1]) := by
  apply AvoidCert.atPc entry.pc
  slot_avoid_step ip200a3e with []
  slot_avoid_step ip200a45 with [Direct.Form.cmpMem8, rd]
  · exact insideFile (by decide) (by decide)
  refine AvoidCert.jcc ip200a4d 0x200aac 0x200a4f (by decide) rfl (by decide) rfl ?_
  apply AvoidCert.done
  refine ⟨?_,by simp [missing],by simp,?_,rfl⟩
  · simp only [StatusFlags.ofRFLAGS_store]
    exact ne_choice id 3 0x200a4f 0x200aac
  · intro j hj keep
    have ne : 0 ≠ j := by simp at keep; omega
    simp [ne]

theorem checkId (entry : Entry x) :
    Code 3 x (Stage x (if inode x.ram = 3 then 0x200a4f else 0x200aac) missing x.regs[1]) :=
  checkIdValue entry (inode x.ram) rfl

private theorem zeroChoice (af : Bool) (v : Addr) :
    (if condHolds 4 (testSpec af v v) then (0x200aac : Addr) else 0x200a5b) =
      (if v = 0 then 0x200aac else 0x200a5b) := by
  rw [Direct.Form.test_equal]
  simp

private theorem checkEmptyValue (s : Stage x 0x200a4f missing cx y) (len : Addr)
    (rd : memLoad y.ram 0x226bb8#64 64 = len) :
    Code 3 y (Stage x (if len = 0 then 0x200aac else 0x200a5b) missing len) := by
  apply AvoidCert.atPc s.pc
  slot_avoid_step ip200a4f with [rd]
  · exact insideFile (by decide) (by decide)
  slot_avoid_step ip200a56 with []
  refine AvoidCert.jcc ip200a59 0x200aac 0x200a5b (by decide) rfl (by decide) rfl ?_
  apply AvoidCert.done
  refine ⟨?_,by simp [s.err],by simp,?_,s.mem⟩
  · simp only [StatusFlags.ofRFLAGS_store]
    exact zeroChoice _ len
  · intro j hj keep
    have ne : 1 ≠ j := by simp at keep; omega
    simp [ne,s.keep j hj keep]

theorem checkEmpty (s : Stage x 0x200a4f missing cx y) :
    Code 3 y (Stage x (if size x.ram = 0 then 0x200aac else 0x200a5b) missing (size x.ram)) :=
  checkEmptyValue s (size x.ram) (by rw [s.mem]; rfl)

theorem checkLimit (s : Stage x 0x200a5b missing (size x.ram) y) :
    Code 3 y (Stage x (if 1024 < (size x.ram).toNat then 0x200aac else 0x200a6b)
      invalid (size x.ram)) := by
  apply AvoidCert.atPc s.pc
  slot_avoid_step ip200a5b with []
  slot_avoid_step ip200a62 with []
  refine AvoidCert.jcc ip200a69 0x200aac 0x200a6b (by decide) rfl (by decide) rfl ?_
  apply AvoidCert.done
  refine ⟨?_,by simp [invalid],by simp [s.len],?_,s.mem⟩
  · simp only [StatusFlags.ofRFLAGS_store]
    rw [PrepParams.cmp_ja]
    simp [s.len]
  · intro j hj keep
    have ne : 0 ≠ j := by simp at keep; omega
    simp [ne,s.keep j hj keep]

private theorem checkBlockValue (s : Stage x 0x200a6b invalid (size x.ram) y) (blk : BitVec 32)
    (rd : memLoad y.ram 0x226c18#64 32 = blk) :
    Code 2 y (Stage x (if blk = 1 then 0x200a74 else 0x200aac) invalid (size x.ram)) := by
  apply AvoidCert.atPc s.pc
  slot_avoid_step ip200a6b with [Direct.ProcessRun.cmpDword, rd]
  · exact insideFile (by decide) (by decide)
  refine AvoidCert.jcc ip200a72 0x200aac 0x200a74 (by decide) rfl (by decide) rfl ?_
  apply AvoidCert.done
  refine ⟨?_,s.err,s.len,s.keep,s.mem⟩
  simp only [StatusFlags.ofRFLAGS_store]
  exact ne_choice blk 1 0x200a74 0x200aac

theorem checkBlock (s : Stage x 0x200a6b invalid (size x.ram) y) :
    Code 2 y (Stage x (if block x.ram = 1 then 0x200a74 else 0x200aac) invalid (size x.ram)) :=
  checkBlockValue s (block x.ram) (by rw [s.mem]; rfl)

structure ErrorReturn (x : View) (err : Addr) (z : View) : Prop where
  pc : z.pc = 0x200cae
  value : z.regs[0] = err
  sp : z.regs[4] = 0x123ff20
  keep : KeepsRegs [0,1,4] x.regs z.regs
  mem : z.ram = x.ram

theorem reject (entry : Entry x) (s : Stage x 0x200aac ax cx y) :
    Code 1 y (ErrorReturn x ax) := by
  have sp : y.sp = 0x123ff18 := (s.keep 4 (by decide) (by decide)).trans entry.sp
  refine AvoidCert.retTo ip200aac 0x200cae (by decide) s.pc ?_ ?_ (.done ?_)
  · rw [sp]
    direct_bounds
  · rw [s.mem,sp,entry.ret]
  refine ⟨rfl,by simp [View.put,s.err],by simp [View.put,sp],?_,s.mem⟩
  intro j hj keep
  have ne : 4 ≠ j := by simp at keep; omega
  simp [View.put,ne,s.keep j hj (by simp at keep ⊢; omega)]

end Kernel.Proofs.Direct.SlotModel.SysTransition.Token
