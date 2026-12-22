import Kernel.Proofs.ConsoleRunLiteral

namespace Kernel.Proofs.Direct.Console.Report
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

def Kept (i n : Nat) (p : Addr) : Prop :=
  ¬ Window 0x123fd30 16 p ∧ ¬ Window (0x123fd40+i) n p

structure Copied (x : View) (ret : Addr) (i : Nat) (bytes : List UInt8) (y : View) : Prop where
  pc : y.pc = ret
  sp : y.regs[4] = 0x123fd40
  keep : KeepsRegs [0,1,2,4,7] x.regs y.regs
  frame : Frame (Kept i bytes.length) x.ram y.ram
  buf : Tx.Buffer i bytes y.ram

def callee (x : View) (ret : Addr) : View :=
  ⟨0x206e60,x.put 4 0x123fd38,x.flags,memStore x.ram 0x123fd38 ret⟩

variable {x y : View} {a pc ret : Addr} {bytes : List UInt8} {i n : Nat}

theorem call_frame (x : View) (ret : Addr) :
    Frame (fun p => ¬ Window 0x123fd30 16 p) x.ram (callee x ret).ram := by
  change Frame _ x.ram (memStore x.ram 0x123fd38 ret)
  direct_frame []

theorem call_rom [NetworkConfig] (code : Immutable x.ram) (ret : Addr) : Immutable (callee x ret).ram := by
  apply code.frame
  refine (call_frame x ret).mono ?_
  intro p hp
  unfold Window
  unfold imm inText inRO at hp
  omega

theorem offset (hi : i ≤ 280) : (Tx.atByte i).toNat = 0x123fd40+i :=
  addr_sum _ _ (by simp; omega)

theorem write_area : Inside Workspace 0x123fd40 280 := by direct_guard []

theorem caller (lit : Literal a bytes)
    (fit : i+bytes.length ≤ 280) (low : ret.toNat < 2^30)
    (dst : x.regs[7] = Tx.atByte i) (src : x.regs[6] = a)
    (len : x.regs[2] = bump bytes.length) :
    PrepCopy.Bus.Caller 0x123fd30 ret (Tx.atByte i) a bytes.length (callee x ret) := by
  have top := lit.2.1
  have d := offset (i := i) (by omega)
  refine ⟨rfl,?_,?_,?_,?_,?_,low,?_,fun _ => lit.inside.mono (fun _ => Inputs.rom),
    fun _ => write_area.sub i _ fit,?_,?_,?_⟩
  · simp [callee,View.put]
  · simpa [callee,View.put] using dst
  · simpa [callee,View.put] using src
  · simpa [callee,View.put] using len
  · direct_guard []
  · exact word64_at _ _ _
  · intro _
    unfold Separate
    simp only [BitVec.reduceToNat]
    omega
  · intro _
    unfold Separate
    rw [d]
    simp only [BitVec.reduceToNat]
    omega
  · intro _
    unfold Separate
    rw [d]
    omega

theorem post_copy [NetworkConfig] (code : Immutable x.ram) (lit : Literal a bytes) (fit : i+bytes.length ≤ 280)
    (post : PrepCopy.Bus.Post 0x123fd30 ret (Tx.atByte i) a bytes.length (callee x ret) y) :
    Copied x ret i bytes y := by
  refine ⟨post.pc,post.sp,?_,?_,lit.buffer (call_rom code ret) fit post.copied⟩
  · intro j hj ne
    rw [post.regs j hj ne]
    simp at ne
    simp (disch := omega) [callee,View.put]
  · refine ((call_frame x ret).mono fun _ hp => hp.1).trans (post.frame.mono ?_)
    intro p hp
    unfold PrepCopy.outside
    rw [offset (by omega)]
    refine ⟨hp.2,?_⟩
    have out := hp.1
    unfold Window at *
    simp only [BitVec.reduceToNat]
    omega

theorem copy [NetworkConfig] {disp : BitVec 32} (site : Site pc (Form.call disp))
    (target : pc+5+disp.signExtend 64 = 0x206e60) (after : pc+5 = ret)
    (low : ret.toNat < 2^30) (ip : x.pc = pc) (sp : x.regs[4] = 0x123fd40)
    (code : Immutable x.ram) (lit : Literal a bytes) (fit : i+bytes.length ≤ 280)
    (dst : x.regs[7] = Tx.atByte i) (src : x.regs[6] = a)
    (len : x.regs[2] = bump bytes.length) :
    NicExec.GuardCert (PrepCopy.Bus.cost bytes.length+1) x (Copied x ret i bytes) := by
  have rsp : x.sp - 8 = 0x123fd38 := by change x.regs[4] - 8 = _; rw [sp]; rfl
  refine NicExec.GuardCert.call site 0x206e60 ret target after (by decide) ip ?_ ?_ ?_
  · rw [rsp]
    direct_guard []
  · rw [rsp]; decide
  rw [rsp]
  have args := caller lit fit low dst src len
  have start : 0x62a9dc ≤ (Tx.atByte i).toNat := by rw [offset (by omega)]; omega
  exact (PrepCopy.Bus.memcpyGuard args (by decide) start).weaken fun _ h =>
    post_copy code lit fit h

end Kernel.Proofs.Direct.Console.Report
