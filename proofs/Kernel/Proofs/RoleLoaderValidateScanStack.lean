import Kernel.Proofs.RoleLoaderValidateScanSlot
import Kernel.Proofs.RoleLoaderValidateStack

namespace Kernel.Proofs.Direct.SlotModel.StackCopy
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Proofs.KernelObjects.ElfLoader
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

local macro "sk " site:term:max " with " "[" facts:term,* "]" : tactic => `(tactic|
  (refine SCert.issue $site ?_ ?_ (fun _ => ?_) (tame_auto $site bool_true_rfl mxField_rfl)
     (fun _ => ?_)
   case refine_1 => first | rfl | (direct_regs [$facts,*]; done)
   all_goals try s_norm [$facts,*]
   case refine_3 => first | exact InStack.nil | in_stack [$facts,*]))

set_option hygiene false in
local macro "gd " k:term:max w:term:max : tactic => `(tactic|
  first | exact areaI.sub $k $w (by decide) | exact areaS.sub $k $w (by decide))

section Start
variable {s ret src info entry : Addr} {x y : View} {m : Ram} {n : BitVec 16}

theorem Local.Kernel.Proofs.Direct.SlotModel.ProcRecovery.Scan.test
    (h : Direct.ProcRecovery.Validate.Caller s ret src info x)
    (a : Direct.ProcRecovery.Validate.Ready s src info x y) :
    SCert 4 y (Direct.ProcRecovery.Scan.Counted s src info y.regs[0]
      (Direct.ProcRecovery.Count.value y.ram) y.ram) := by
  have nz : 1 ≤ (Direct.ProcRecovery.Count.value y.ram).toNat :=
    ((Direct.ProcRecovery.Header.all_iff _).mp a.magic).2 |>
      (Direct.ProcRecovery.Count.accepted_iff _).mp |> And.left
  have zero (af : Bool) := (Direct.ProcRecovery.Scan.tested _ nz af).1
  have nonzero (af : Bool) := (Direct.ProcRecovery.Scan.tested _ nz af).2
  have low := h.low
  have high := h.high
  have areaS := SlotModel.ProcRecovery.Validate.Caller.localArea h
  have areaI : Inside Direct.Inputs s 160 := areaS.mono fun _ => SlotModel.Workspace.input
  apply SCert.atPc a.pc
  sk ProcRecovery.Scan.ip206040 with [a.bp,BitVec.add_assoc]
  · (try simp [a.bp,BitVec.add_assoc]); gd 72 8
  sk ProcRecovery.ip206044 with [Direct.ProcRecovery.test16X,a.count]
  sk ProcRecovery.Scan.ip206048 with [PrepCert.Form.setByteX,PrepParams.byteWrite,nonzero]
  s_jcc32 ProcRecovery.Scan.ip20604c to 0x20617b else 0x206052
  all_goals try direct_normalize
  apply SCert.done
  refine ⟨⟨?_,?_,?_,?_,?_⟩,?_,?_,?_,?_⟩
  · simpa using a.sp
  · simpa using a.bp
  · simpa using a.error
  · simpa using a.r13
  · simpa using a.r15
  · simp [zero]
  · simp [setWidth8_mergeGPR8,setccSpec]
  · simpa using a.count
  · simp [a.bp,BitVec.add_assoc]

theorem Local.Kernel.Proofs.Direct.SlotModel.ProcRecovery.Scan.counters
    (h : Direct.ProcRecovery.Validate.Caller s ret src info x)
    (a : Direct.ProcRecovery.Scan.Counted s src info entry n m y) :
    SCert 8 y (Direct.ProcRecovery.Scan.Seed s src info entry n m) := by
  have low := h.low
  have high := h.high
  have areaS := SlotModel.ProcRecovery.Validate.Caller.localArea h
  have areaI : Inside Direct.Inputs s 160 := areaS.mono fun _ => SlotModel.Workspace.input
  apply SCert.atPc a.pc
  sk ProcRecovery.Scan.ip206052 with []
  sk ProcRecovery.Scan.ip206054 with [a.bp,BitVec.add_assoc]
  · (try simp [a.bp,BitVec.add_assoc]); gd 88 8
  sk ProcRecovery.Scan.ip206058 with [a.bp,BitVec.add_assoc]
  · (try simp [a.bp,BitVec.add_assoc]); gd 40 8
  sk ProcRecovery.ip20605c with [Direct.ProcRecovery.movzx16X,a.nreg,Direct.Form.xor_self]
  sk ProcRecovery.Scan.ip206060 with []
  sk ProcRecovery.ip206063 with [Direct.ProcRecovery.neg64,Direct.ProcRecovery.neg_value]
  sk ProcRecovery.Scan.ip206066 with [Form.subImm8,Form.imm32X,Form.mulImm32,Form.shiftCL,Form.storeImm8,Form.storeImm32,Form.store32X,Form.cmpMem8,Form.orMem64,Form.mul_value,Form.sub_value,a.bp,BitVec.add_assoc]
  sk ProcRecovery.Scan.ip20606c with [Form.subImm8,Form.imm32X,Form.mulImm32,Form.shiftCL,Form.storeImm8,Form.storeImm32,Form.store32X,Form.cmpMem8,Form.orMem64,Form.mul_value,Form.sub_value,a.bp,BitVec.add_assoc]
  apply SCert.done
  refine ⟨⟨⟨?_,?_,?_,?_,?_⟩,?_,?_,?_,?_,?_⟩,rfl,?_⟩
  · simpa using a.sp
  · simpa using a.bp
  · simpa using a.error
  · simpa using a.r13
  · simpa using a.r15
  · simpa using a.dil
  · simp
  · simp
  · simp [Direct.ProcRecovery.phAt,elfPhdrsAddr]
  · simp [bump]
  · simp [Direct.ProcRecovery.Scan.first,a.mem,a.bp,BitVec.add_assoc]

theorem Local.Kernel.Proofs.Direct.SlotModel.ProcRecovery.Scan.locals
    (h : Direct.ProcRecovery.Validate.Caller s ret src info x)
    (a : Direct.ProcRecovery.Scan.Seed s src info entry n m y) :
    SCert 7 y (fun z => Direct.ProcRecovery.Scan.Head s src info n 0 z ∧
      z.ram = Direct.ProcRecovery.Scan.startMem s src entry n m) := by
  have low := h.low
  have high := h.high
  have areaS := SlotModel.ProcRecovery.Validate.Caller.localArea h
  have areaI : Inside Direct.Inputs s 160 := areaS.mono fun _ => SlotModel.Workspace.input
  apply SCert.atPc a.pc
  sk ProcRecovery.Scan.ip206072 with []
  sk ProcRecovery.Scan.ip206074 with [a.bp,BitVec.add_assoc]
  · (try simp [a.bp,BitVec.add_assoc]); gd 80 8
  sk ProcRecovery.Scan.ip206078 with [FsRecovery.Fork.storeImm32,Direct.Form.xor_self,a.bp,BitVec.add_assoc]
  · (try simp [a.bp,BitVec.add_assoc]); gd 96 4
  sk ProcRecovery.Scan.ip20607f with []
  sk ProcRecovery.Scan.ip206082 with [a.bp,BitVec.add_assoc]
  · (try simp [a.bp,BitVec.add_assoc]); gd 32 8
  sk ProcRecovery.Scan.ip206086 with [a.bp,BitVec.add_assoc]
  · (try simp [a.bp,BitVec.add_assoc]); gd 56 8
  sk ProcRecovery.Scan.ip20608a with [a.bp,BitVec.add_assoc]
  · (try simp [a.bp,BitVec.add_assoc]); gd 64 8
  apply SCert.done
  refine ⟨⟨⟨⟨?_,?_,?_,?_,?_⟩,?_,?_,?_,?_,?_⟩,rfl,?_⟩,?_⟩
  · simpa using a.sp
  · simpa using a.bp
  · simpa using a.error
  · simpa using a.r13
  · simpa using a.r15
  · simpa using a.dil
  · simpa using a.len
  · simpa using a.neg
  · simpa using a.row
  · simpa using a.index
  · simpa using a.r13
  · simp [Direct.ProcRecovery.Scan.startMem,a.mem,a.bp,a.len,a.neg,a.r15,BitVec.add_assoc]

end Start

stack_read ProcRecovery.Scan.start

stack_read ProcRecovery.Check.restore
stack_read ProcRecovery.Check.reject

section Check
variable {s ph size : Addr} {x y : View}

theorem Local.Kernel.Proofs.Direct.SlotModel.ProcRecovery.Check.accept
    (h : Direct.ProcRecovery.Check.Caller s ph size x) (a : Direct.ProcRecovery.Check.Active s x y)
    (pc : y.pc = 0x2062a4) (len : y.regs[1] = phMemsz x.ram ph)
    (va : y.regs[6] = phVa x.ram ph) :
    SCert 5 y (Direct.ProcRecovery.Check.Post s ph x true) := by
  have low := h.low
  have high := h.high
  have dst := (a.regs 2 (by decide) (by decide)).trans h.dst
  have put : Inside SlotModel.Workspace (s + 32) 8 :=
    (SlotModel.ProcRecovery.Check.Caller.stack h).sub 32 8 (by decide)
  apply SCert.atPc pc
  sk ProcRecovery.Check.ip2062a4 with [len,va]
  sk ProcRecovery.Check.ip2062a7 with [dst]
  · first | (rw [dst]; exact put) | exact put | (rw [dst]; exact put.mono fun _ => SlotModel.Workspace.input)
  sk ProcRecovery.Check.ip2062aa with []
  apply Local.Kernel.Proofs.Direct.SlotModel.ProcRecovery.Check.restore h
  refine ⟨rfl,?_,a.regs.trans ?_,?_,?_⟩
  · simpa using a.sp
  · intro j hj keep
    simp [Direct.ProcRecovery.Check.scratch] at keep
    simp [Ne.symm keep.1,Ne.symm keep.2.1]
  · simp [Direct.ProcRecovery.Check.returned,Direct.ProcRecovery.Check.endVal,a.mem,dst]
  · simp [Direct.Form.xor_self]

theorem Local.Kernel.Proofs.Direct.SlotModel.ProcRecovery.Check.start
    (h : Direct.ProcRecovery.Check.Caller s ph size x) :
    SCert 7 x (fun y => Direct.ProcRecovery.Check.Sizes s ph size x y ∧
      y.pc = Direct.ProcRecovery.Check.target (Direct.ProcRecovery.Check.big x.ram ph) 0x206268) := by
  have low := h.low
  have high := h.high
  have off : x.regs[4] - 8#64 = s := by rw [h.sp]; exact BitVec.add_sub_cancel _ _
  have file : memLoad (memStore x.ram s x.regs[5]) (ph + 32#64) 64 = phFilesz x.ram ph :=
    Direct.ProcRecovery.Check.Caller.read h 32 (by decide)
  have len : memLoad (memStore x.ram s x.regs[5]) (ph + 40#64) 64 = phMemsz x.ram ph :=
    Direct.ProcRecovery.Check.Caller.read h 40 (by decide)
  apply SCert.atPc h.pc
  s_store ProcRecovery.Check.ip206250 tame (tame_pc (by decide) mxField_rfl) with [off]
  · first | exact SlotModel.ProcRecovery.Check.Caller.saved h | (rw [off]; exact SlotModel.ProcRecovery.Check.Caller.saved h)
  · in_stack [off]
  sk ProcRecovery.Check.ip206251 with []
  sk ProcRecovery.Check.ip206254 with []
  · rw [h.arg]; exact (Direct.ProcRecovery.Check.Caller.field h 32 (by decide)).1
  sk ProcRecovery.Check.ip206258 with []
  · rw [h.arg]; exact (Direct.ProcRecovery.Check.Caller.field h 40 (by decide)).1
  sk ProcRecovery.Check.ip20625c with [off,h.arg,file,len]
  sk ProcRecovery.Check.ip206263 with [Form.store8X,Form.store8,Form.read8,Form.rom8,Form.nop2,Form.cmp64]
  s_jcc ProcRecovery.Check.ip206266 to 0x2062ac else 0x206268
  all_goals try direct_normalize
  apply SCert.done
  refine ⟨⟨⟨?_,?_,?_,?_⟩,?_,?_,?_,?_⟩,?_⟩
  · simp
  · intro j hj keep
    simp [Direct.ProcRecovery.Check.scratch] at keep
    obtain ⟨na,nc,sp,bp,_,_,r8⟩ := keep
    simp [Ne.symm na,Ne.symm nc,Ne.symm sp,Ne.symm bp,Ne.symm r8]
  · rfl
  · simp [negEnoexec]
  · simpa using h.arg
  · simpa using h.len
  · simp
  · simp
  · rfl

end Check

stack_read ProcRecovery.Check.testSize
stack_read ProcRecovery.Check.fileBound
stack_read ProcRecovery.Check.addressBound
stack_read ProcRecovery.Check.setLimit
stack_read ProcRecovery.Check.endBound

section Setup
variable {s src info ret : Addr} {x z : View} {n : BitVec 16} {i : Nat}

theorem Local.Kernel.Proofs.Direct.SlotModel.ProcRecovery.Scan.setup
    (h : Direct.ProcRecovery.Validate.Caller s ret src info z)
    (c : Direct.ProcRecovery.Scan.Cursor s src info n i x)
    (pc : x.pc = 0x2060b0) (hi : i < 16) :
    SCert 6 x (Direct.ProcRecovery.Scan.Called s src i x) := by
  have st : Direct.ProcRecovery.Table.Stack s x := ⟨c.sp,h.low,h.high⟩
  have low := h.low
  have high := h.high
  have areaS := SlotModel.ProcRecovery.Validate.Caller.localArea h
  have areaI : Inside Direct.Inputs s 160 := areaS.mono fun _ => SlotModel.Workspace.input
  have off : (s+16).toNat = s.toNat+16 := addr_sum s 16 (by omega)
  have length :
      memLoad (memStore (memStore x.ram (s+103) 1#8) (s+48) 0#64) (src+16) 64 =
        elfSrcSize x.ram src := by
    have := h.afterSp
    have := h.separate
    have := h.fits
    simp (disch := (unfold Separate; simp [BitVec.toNat_add]; omega)) only
      [elfSrcSize,read_past]
  apply SCert.atPc pc
  sk ProcRecovery.Scan.ip2060b0 with [Form.store8X,Form.store8,Form.read8,Form.rom8,Form.nop2,Form.cmp64,c.bp,c.dil,BitVec.add_assoc]
  · gd 103 1
  sk ProcRecovery.Scan.ip2060b4 with [c.bp,BitVec.add_assoc]
  · (try simp [c.bp,BitVec.add_assoc]); gd 48 8
  sk ProcRecovery.Scan.ip2060bc with []
  · rw [c.r15]; exact (Direct.ProcRecovery.Validate.Caller.input h).sub 16 8 (by decide)
  sk ProcRecovery.Scan.ip2060c0 with []
  sk ProcRecovery.Scan.ip2060c3 with [c.bp,BitVec.add_assoc]
  s_call ProcRecovery.Scan.ip2060c7 to 0x206250 return 0x2060cc with [st.slot]
  all_goals try (first
    | (rw [st.slot]; exact SlotModel.ProcRecovery.Table.Stack.store st)
    | exact SlotModel.ProcRecovery.Table.Stack.store st
    | (rw [st.slot]; omega)
    | omega)
  apply SCert.done
  refine ⟨Direct.ProcRecovery.Check.Caller.atRow hi rfl ?_ ?_ ?_ ?_ ?_ (by omega) (by omega),?_,?_⟩
  · simp [st.slot,BitVec.add_assoc]
  · simpa using c.row
  · simpa [c.r15] using length
  · simp [BitVec.add_assoc]
  · simp [st.slot,BitVec.add_assoc,word64_at]
  · intro j hj keep
    simp at keep
    obtain ⟨a,b,d,e⟩ := keep
    simp [Ne.symm a,Ne.symm b,Ne.symm d,Ne.symm e]
  · simp [Direct.ProcRecovery.Scan.prepared,st.slot]

theorem Local.Kernel.Proofs.Direct.SlotModel.ProcRecovery.Scan.segmentArgs
    (st : Direct.ProcRecovery.Table.Stack s x) (pc : x.pc = 0x2060d6)
    (row : x.regs[12] = Direct.ProcRecovery.phAt i) :
    SCert 2 x (Direct.ProcRecovery.Table.Setup s 0x2060e0 (Direct.ProcRecovery.phAt i+16) x) := by
  have low := st.low
  have high := st.high
  apply SCert.atPc pc
  s_step ProcRecovery.Scan.ip2060d6 with [row]
  s_call ProcRecovery.Scan.ip2060db to 0x206240 return 0x2060e0 with [st.slot]
  all_goals try (first
    | (rw [st.slot]; exact SlotModel.ProcRecovery.Table.Stack.store st)
    | exact SlotModel.ProcRecovery.Table.Stack.store st
    | (rw [st.slot]; omega)
    | omega)
  apply SCert.done
  refine ⟨rfl,?_,?_,?_,?_⟩
  · simp [st.slot]
  · simp
  · intro j hj keep
    simp at keep
    simp [Ne.symm keep.1,Ne.symm keep.2]
  · simp [st.slot]

end Setup

stack_read ProcRecovery.Scan.segment
stack_read ProcRecovery.Check.offsetBound
stack_read ProcRecovery.Check.scan
stack_read ProcRecovery.Check.remaining
stack_read ProcRecovery.Check.finish
stack_read ProcRecovery.Check.run
stack_read ProcRecovery.Check.accepted
stack_read ProcRecovery.Scan.accepted
stack_read ProcRecovery.Scan.checkRow
stack_read ProcRecovery.Scan.status
stack_read ProcRecovery.Scan.fail
stack_read ProcRecovery.Scan.increment
stack_read ProcRecovery.Scan.advance
stack_read ProcRecovery.Scan.route
stack_read ProcRecovery.Scan.reload
stack_read ProcRecovery.Scan.failed
stack_read ProcRecovery.Scan.fetch

stack_read ProcRecovery.Scan.resume

namespace ScanK
open Kernel.Proofs.Direct.ProcRecovery.Scan (Acc)
variable {s ret src info entry last : Addr} {x y w : View} {i : Nat} {n : BitVec 16} {a : Acc}

theorem mark (h : Direct.ProcRecovery.Validate.Caller s ret src info w)
    (c : Direct.ProcRecovery.Scan.Loaded s src info i x y)
    (l : Direct.ProcRecovery.Scan.Fixed s src entry n y.ram)
    (v : Direct.ProcRecovery.Scan.Values s a y.ram) :
    SCert 10 y (Direct.ProcRecovery.Scan.Marked s
      (Direct.ProcRecovery.Check.endVal x.ram (Direct.ProcRecovery.phAt i))
      (a.update entry x.ram i) y) := by
  have low := h.low
  have high := h.high
  have areaS := SlotModel.ProcRecovery.Validate.Caller.localArea h
  have areaI : Inside Direct.Inputs s 160 := areaS.mono fun _ => SlotModel.Workspace.input
  have top : memLoad y.ram (s+48#64) 64 =
      Direct.ProcRecovery.Check.endVal x.ram (Direct.ProcRecovery.phAt i) := c.last
  have point : memLoad y.ram (s+72#64) 64 = entry := l.point
  have seen : memLoad y.ram (s+88#64) 64 = Direct.ProcRecovery.Scan.flag a.found := v.found
  apply SCert.atPc c.pc
  sk ProcRecovery.Scan.ip2060e0 with [c.bp,BitVec.add_assoc]
  · (try simp [c.bp,BitVec.add_assoc]); gd 48 8
  sk ProcRecovery.Scan.ip2060e4 with [c.bp,BitVec.add_assoc]
  · (try simp [c.bp,BitVec.add_assoc]); gd 72 8
  sk ProcRecovery.Scan.ip2060e8 with [Form.store8X,Form.store8,Form.read8,Form.rom8,Form.nop2,Form.cmp64,c.bp,BitVec.add_assoc,top,point]
  sk ProcRecovery.Scan.ip2060eb with [c.bp,BitVec.add_assoc]
  · (try simp [c.bp,BitVec.add_assoc]); gd 88 8
  sk ProcRecovery.Scan.ip2060ef with [c.bp,BitVec.add_assoc,seen]
  sk ProcRecovery.Scan.ip2060f1 with [Form.subImm8,Form.imm32X,Form.mulImm32,Form.shiftCL,Form.storeImm8,Form.storeImm32,Form.store32X,Form.cmpMem8,Form.orMem64,Form.mul_value,Form.sub_value]
  sk ProcRecovery.Scan.ip2060f7 with [PrepMap.cmov32X]
  sk ProcRecovery.Scan.ip2060fb with [Form.store8X,Form.store8,Form.read8,Form.rom8,Form.nop2,Form.cmp64,c.va]
  sk ProcRecovery.Scan.ip2060fe with [PrepMap.cmov32]
  sk ProcRecovery.Scan.ip206101 with [c.bp,BitVec.add_assoc]
  · gd 88 8
  apply SCert.done
  refine ⟨rfl,?_,?_,?_⟩
  · simp
  · intro j hj keep
    simp at keep
    obtain ⟨b,d,e,f,g⟩ := keep
    simp [Ne.symm b,Ne.symm d,Ne.symm e,Ne.symm f,Ne.symm g]
  · have eq := Direct.ProcRecovery.Scan.cover_value a.found entry
      (phVa x.ram (Direct.ProcRecovery.phAt i))
      (Direct.ProcRecovery.Check.endVal x.ram (Direct.ProcRecovery.phAt i))
    simp [cmovSpec] at eq
    simp [Direct.ProcRecovery.Scan.marked,Direct.ProcRecovery.Scan.Acc.update,c.bp,
      BitVec.add_assoc,eq]

theorem storeTotals {old : Addr} {count : Nat}
    (h : Direct.ProcRecovery.Validate.Caller s ret src info w)
    (pc : x.pc = 0x206105) (bp : x.regs[5] = s+144)
    (high : memLoad x.ram (s+80#64) 64 = old) (top : x.regs[1] = last)
    (inc : memLoad (memStore x.ram (s+80#64) (Direct.ProcRecovery.Scan.higher old last))
      (s+96#64) 32 + 1#32 = BitVec.ofNat 32 count) :
    SCert 6 x (Direct.ProcRecovery.Scan.Stored s (Direct.ProcRecovery.Scan.higher old last)
      count x) := by
  have low := h.low
  have hi := h.high
  have areaS := SlotModel.ProcRecovery.Validate.Caller.localArea h
  have areaI : Inside Direct.Inputs s 160 := areaS.mono fun _ => SlotModel.Workspace.input
  have pick := Direct.ProcRecovery.Scan.higher_value old last
  simp [cmovSpec] at pick
  apply SCert.atPc pc
  sk ProcRecovery.Scan.ip206105 with [bp,BitVec.add_assoc]
  · (try simp [bp,BitVec.add_assoc]); gd 80 8
  sk ProcRecovery.Scan.ip206109 with [Form.store8X,Form.store8,Form.read8,Form.rom8,Form.nop2,Form.cmp64,bp,BitVec.add_assoc,high,top]
  sk ProcRecovery.Scan.ip20610c with [top,pick]
  sk ProcRecovery.Scan.ip206110 with [bp,BitVec.add_assoc]
  · gd 80 8
  sk ProcRecovery.Scan.ip206114 with [FsRecovery.Fork.incMem32,bp,BitVec.add_assoc]
  · gd 96 4
  sk ProcRecovery.Scan.ip206117 with []
  apply SCert.done
  refine ⟨rfl,?_,?_,?_⟩
  · simp [Direct.Form.xor_self]
  · intro j hj keep
    simp at keep
    simp [Ne.symm keep.1,Ne.symm keep.2]
  · simp [inc]

theorem finishMark {m : Ram} (h : Direct.ProcRecovery.Validate.Caller s ret src info w)
    (c : Direct.ProcRecovery.Scan.Waiting s src info i x)
    (v : Direct.ProcRecovery.Scan.Values s a x.ram)
    (r : Direct.ProcRecovery.Scan.Marked s
      (Direct.ProcRecovery.Check.endVal m (Direct.ProcRecovery.phAt i))
      (a.update entry m i) x y) :
    SCert 6 y (Direct.ProcRecovery.Scan.Folded s src info i (a.update entry m i) x) := by
  have stack := Direct.ProcRecovery.Validate.Caller.localArea h
  have bp := (r.regs 5 (by decide) (by decide)).trans c.bp
  have run := storeTotals (count := a.loads+1) h r.pc bp (r.high stack v) r.top (r.inc stack v)
  refine SCert.weaken run fun z out => ?_
  have mem : z.ram = Direct.ProcRecovery.Scan.recorded s (a.update entry m i) x.ram := by
    rw [out.mem,r.mem]
    rfl
  have g : KeepsRegs [0,1,2,6,7,8] x.regs z.regs := by
    refine KeepsRegs.trans (r.regs.mono ?_) (out.regs.mono ?_) <;>
      intro j hj <;> simp at hj <;> simp <;> grind
  refine ⟨⟨⟨?_,?_,?_,?_,?_⟩,?_,?_,?_⟩,out.pc,out.code,mem⟩
  · exact (g 4 (by decide) (by decide)).trans c.sp
  · exact (g 5 (by decide) (by decide)).trans c.bp
  · exact (g 3 (by decide) (by decide)).trans c.error
  · exact (g 13 (by decide) (by decide)).trans c.r13
  · exact (g 15 (by decide) (by decide)).trans c.r15
  · exact (g 12 (by decide) (by decide)).trans c.row
  · exact (g 14 (by decide) (by decide)).trans c.index
  · have := stack.1
    rw [mem,Direct.ProcRecovery.Scan.recorded,Direct.ProcRecovery.Scan.marked]
    simp (disch := (unfold Separate; simp [BitVec.toNat_add]; omega)) only [read_past]
    exact c.dil

theorem fold (h : Direct.ProcRecovery.Validate.Caller s ret src info w)
    (c : Direct.ProcRecovery.Scan.Loaded s src info i x y)
    (l : Direct.ProcRecovery.Scan.Fixed s src entry n x.ram)
    (v : Direct.ProcRecovery.Scan.Values s a x.ram)
    (hi : i < n.toNat) (small : n.toNat ≤ 16) :
    SCert 31 y (Direct.ProcRecovery.Scan.Next s src info entry n i (a.update entry x.ram i) x.ram) := by
  have stack := Direct.ProcRecovery.Validate.Caller.localArea h
  have areaS := SlotModel.ProcRecovery.Validate.Caller.localArea h
  have fixed := l.frame stack (c.frame.mono fun _ h => .inr (.inl h))
  have vals := v.frame stack (c.frame.mono fun _ h => .inr (.inr h))
  refine Rules.bind (mark h c fixed vals) (m := 21) fun _ r => ?_
  refine Rules.bind (finishMark h c.toWaiting vals r) (m := 15) fun _ d => ?_
  exact SCert.weaken (Local.Kernel.Proofs.Direct.SlotModel.ProcRecovery.Scan.resume areaS d fixed hi small)
    fun _ q => ⟨q.next,q.fixed,q.values,(c.frame.mono fun _ => Or.inl).trans q.frame⟩

end ScanK

stack_read ProcRecovery.Scan.classify
stack_read ProcRecovery.Scan.bad
stack_read ProcRecovery.Scan.eligible
stack_read ProcRecovery.Scan.dispatch

section Row
open Kernel.Proofs.Direct.ProcRecovery.Scan (Acc)
variable {s src info entry ret : Addr} {x w : View} {n : BitVec 16} {i : Nat} {a : Acc}

theorem Local.Kernel.Proofs.Direct.SlotModel.ProcRecovery.Scan.loadRow
    (h : Direct.ProcRecovery.Validate.Caller s ret src info w)
    (c : Direct.ProcRecovery.Scan.Head s src info n i x)
    (l : Direct.ProcRecovery.Scan.Fixed s src entry n x.ram)
    (v : Direct.ProcRecovery.Scan.Values s a x.ram)
    (hi : i < n.toNat) (small : n.toNat ≤ 16)
    (load : phType x.ram (Direct.ProcRecovery.phAt i) = 1)
    (valid : PhdrValid x.ram (Direct.ProcRecovery.phAt i) (elfSrcSize x.ram src)) :
    SCert 82 x (Direct.ProcRecovery.Scan.Next s src info entry n i (a.update entry x.ram i) x.ram) := by
  have lt : i < 16 := by omega
  refine Rules.bind (Local.Kernel.Proofs.Direct.SlotModel.ProcRecovery.Scan.dispatch c lt
    (by rw [load]; decide) (by rw [load]; decide)) (m := 74) fun y r => ?_
  have pc : y.pc = 0x2060b0 := by rw [r.ip,ite_eq_left load]
  rw [← r.mem] at valid l v ⊢
  refine Rules.bind (Local.Kernel.Proofs.Direct.SlotModel.ProcRecovery.Scan.accepted h r.toCursor
    pc lt valid) (m := 41) fun _ ok => ?_
  exact Rules.bind (Local.Kernel.Proofs.Direct.SlotModel.ProcRecovery.Scan.fetch h.low h.high ok lt)
    (m := 31) fun _ d => ScanK.fold h d l v hi small

end Row

stack_read ProcRecovery.Scan.reject
stack_read ProcRecovery.Scan.skipRow
stack_read ProcRecovery.Scan.rejectRow
stack_read ProcRecovery.Scan.gcycleA
stack_read ProcRecovery.Scan.flags
stack_read ProcRecovery.Scan.decideExit
stack_read ProcRecovery.Scan.decision
stack_read ProcRecovery.Scan.giterateA
stack_read ProcRecovery.Scan.rejectG

section Write
open Kernel.Proofs.Direct.ProcRecovery.Scan (Acc)
variable {s src info entry ret : Addr} {n : BitVec 16} {a : Acc} {x y w : View}

theorem Local.Kernel.Proofs.Direct.SlotModel.ProcRecovery.Scan.write
    (h : Direct.ProcRecovery.Validate.Caller s ret src info w)
    (c : Direct.ProcRecovery.Scan.Complete s src info entry n a x)
    (d : Direct.ProcRecovery.Scan.Decision s info x y) :
    SCert 5 y (Direct.ProcRecovery.Scan.Written s info entry a.high n x) := by
  have pc : y.pc = 0x206187 := by rw [d.pc,ite_eq_left c.accept]
  have low := h.low
  have high := h.high
  have after := h.afterSp
  have sep := h.separate
  have fits := h.fits
  have areaS := SlotModel.ProcRecovery.Validate.Caller.localArea h
  have areaI : Inside Direct.Inputs s 160 := areaS.mono fun _ => SlotModel.Workspace.input
  have area := SlotModel.ProcRecovery.Scan.destination h
  have point : memLoad y.ram (s+72#64) 64 = entry := by rw [d.mem]; exact c.fixed.point
  have brk := d.brk.trans (congrArg Direct.ProcRecovery.Scan.aligned c.values.high)
  have count := congrArg (BitVec.setWidth 32) (d.count.trans c.fixed.count)
  have len := count.trans (Direct.ProcRecovery.Scan.count32 n)
  apply SCert.atPc pc
  sk ProcRecovery.Scan.ip206187 with []
  · (try simp [d.bp,BitVec.add_assoc]); gd 72 8
  sk ProcRecovery.Scan.ip20618b with [BitVec.add_assoc,d.dest]
  · exact ⟨by have := area.1; omega,area.2.1,fun _ l u => area.2.2 _ l (by omega)⟩
  sk ProcRecovery.Scan.ip20618e with [BitVec.add_assoc,d.dest]
  · exact area.sub 8 8 (by decide)
  sk ProcRecovery.Scan.ip206192 with [Form.store32X,d.bp,BitVec.add_assoc,point,d.dest,brk,len]
  · exact area.sub 16 4 (by decide)
  sk ProcRecovery.Scan.ip206196 with []
  apply SCert.done
  refine ⟨rfl,?_,?_,?_⟩
  · simpa using d.sp
  · simp [Direct.Form.xor_self]
  · simp [Direct.ProcRecovery.Scan.publish,d.mem]

end Write

stack_read ProcRecovery.Scan.finish
stack_read ProcRecovery.Validate.restoreSuccessGen
stack_read ProcRecovery.Validate.finishFrom

end Kernel.Proofs.Direct.SlotModel.StackCopy
