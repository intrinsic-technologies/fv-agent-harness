import Kernel.Proofs.ProcRecoveryLoadFile

namespace Kernel.Proofs.Direct.ProcRecovery.Load
open X86 X86.Machine X86Proofs Kernel.Proofs.KernelObjects.ElfLoader
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

def readBranch (m : Ram) (src : Addr) : Addr :=
  if elfSrcKind m src = 0 then 0x20647f else 0x206438

structure Fragment (i : Fin 16) (s done d start count pc : Addr) (y t : View) : Prop
    extends Cursor i s done t where
  ip : t.pc = pc
  ptr : t.regs[2] = HighCopy.kva d
  bytes : t.regs[3] = count
  offset : t.regs[6] = start
  flag : t.regs[0].setWidth 8 = 0
  frame : Frame (offLookup s) y.ram t.ram

variable {i : Fin 16} {s src info done off d start count : Addr}
  {x y z : View} {m t : Ram}

theorem Caller.srcRange (h : Caller i s src info x) : Inside Inputs src 24 := by
  have := h.low
  have := h.stack
  have := h.dest
  have := h.high
  refine ⟨by omega,by omega,?_⟩
  intro p l r
  have w : Workspace p := by unfold Workspace; omega
  unfold Inputs
  grind

theorem Caller.srcFrame (h : Caller i s src info x) (fr : Frame (Load.offLookup s) m t) :
    Frame (Window src.toNat 24) m t := by
  have := h.low
  have := h.stack
  have := h.dest
  refine fr.mono ?_
  intro p hp bad
  unfold Window at hp
  unfold Window at bad
  omega

theorem rangeCheck (h : Caller i s src info x) (a : Reading i s done d count y z)
    (offset : memLoad y.ram (s-88) 64 = off) (source : memLoad y.ram (s-56) 64 = src)
    (fit : (done+off).toNat + count.toNat ≤ (elfSrcSize y.ram src).toNat) :
    Cert 11 z (Fragment i s done d (done+off) count (readBranch y.ram src) y) := by
  have spill : s+0xffffffffffffffc8#64 = s-56 := by bv_omega
  have addr : s+0xffffffffffffffa8#64 = s-88 := by bv_omega
  have saved : memLoad z.ram (s-56#64) 64 = src :=
    (a.frame.load (n := 64) (h.offLookup 56 (by decide))).trans source
  have pos : memLoad z.ram (s-88#64) 64 = off :=
    (a.frame.load (n := 64) (h.offLookup 88 (by decide))).trans offset
  have desc := h.srcRange
  have ix : Inside Inputs src 4 :=
    ⟨by have := desc.1; omega,desc.2.1,fun p l u => desc.2.2 p l (by omega)⟩
  have words := h.srcFrame a.frame
  have sz : memLoad z.ram (src+16#64) 64 = elfSrcSize y.ram src :=
    size_frame words desc.2.1 desc.1
  have kind : memLoad z.ram src 32 = elfSrcKind y.ram src :=
    words.load (n := 32) ⟨ix.1,ix.2.1,fun _ l u => ⟨l,by omega⟩⟩
  apply Cert.atPc a.pc
  read_step ip206415 with [a.bp,addr,pos]
  · exact h.stackInput 88 (by decide)
  reg_step ip206419 with [a.progress]
  read_step ip20641d with [a.bp,spill,saved]
  · exact h.stackInput 56 (by decide)
  read_step ip206421 with [sz]
  · exact desc.sub 16 8 (by decide)
  reg_step ip206425 with [UserMap.sub64,UserMap.sub_value]
  reg_step ip206428 with [PrepCert.Form.setByte,PrepParams.byteWrite]
  reg_step ip20642b with [Form.cmp64,a.bytes]
  reg_step ip20642e with [PrepCert.Form.setByte,PrepParams.byteWrite]
  reg_step ip206431 with [PrepCert.Form.orBytes,PrepParams.byteAlu,setWidth8_mergeGPR8]
  reg_step ip206433 with [ProcessRun.cmpDword,kind]
  · exact ix
  direct_jcc ip206436 to 0x20647f else 0x206438
  apply Cert.done
  refine ⟨⟨⟨?_,?_,?_⟩,?_⟩,?_,?_,?_,?_,?_,a.frame⟩
  · simpa using a.sp
  · simpa using a.bp
  · simpa using a.proc
  · simpa using a.progress
  · have eq (v : BitVec 32) : condHolds 4#4 (cmpSpec v 0#32) = (v == 0#32) :=
      PrepParams.cmp_je v _
    simp [eq,readBranch]
  · simpa using a.ptr
  · simpa using a.bytes
  · simp
  · simpa [setWidth8_mergeGPR8,Source.short,Source.borrow] using
      (Source.inBounds (elfSrcSize y.ram src) (done+off) count).mpr fit

theorem moduleBranch (a : Fragment i s done d start count (readBranch y.ram src) y z)
    (kind : elfSrcKind y.ram src = 0) :
    Cert 2 z (Fragment i s done d start count 0x20648d y) := by
  have pc : z.pc = 0x20647f := by rw [a.ip,readBranch,ite_eq_left kind]
  apply Cert.atPc pc
  reg_step ip20647f with [PrepCert.Form.testBytes,a.flag]
  direct_jcc ip206481 to 0x20648d else 0x206483
  apply Cert.done
  exact ⟨⟨⟨a.sp,a.bp,a.proc⟩,a.progress⟩,rfl,a.ptr,a.bytes,a.offset,a.flag,a.frame⟩

theorem inodeBranch (a : Fragment i s done d start count (readBranch y.ram src) y z)
    (kind : elfSrcKind y.ram src ≠ 0) :
    Cert 2 z (Fragment i s done d start count 0x20643c y) := by
  have pc : z.pc = 0x206438 := by rw [a.ip,readBranch,ite_eq_right kind]
  apply Cert.atPc pc
  reg_step ip206438 with [PrepCert.Form.testBytes,a.flag]
  direct_jcc ip20643a to 0x206454 else 0x20643c
  apply Cert.done
  exact ⟨⟨⟨a.sp,a.bp,a.proc⟩,a.progress⟩,rfl,a.ptr,a.bytes,a.offset,a.flag,a.frame⟩

end Kernel.Proofs.Direct.ProcRecovery.Load
