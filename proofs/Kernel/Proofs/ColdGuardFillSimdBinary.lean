import Kernel.Proofs.ColdGuardFillSimdFetch

namespace Kernel.Proofs.Direct.UserInstr
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open scoped X86.Machine.Hardware X86.Runtime.Syntax
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
set_option backward.isDefEq.lazyWhnfCore false

def fxPacked : List (BitVec 8) :=
  [0xd1,0xd2,0xd3,0xd4,0xd5,0xd6,0xd7,
   0xd8,0xd9,0xda,0xdb,0xdc,0xdd,0xde,0xdf,
   0xe0,0xe1,0xe2,0xe3,0xe4,0xe5,0xe6,0xe7,
   0xe8,0xe9,0xea,0xeb,0xec,0xed,0xee,0xef,
   0xf1,0xf2,0xf3,0xf4,0xf5,0xf6,0xf7,
   0xf8,0xf9,0xfa,0xfb,0xfc,0xfd,0xfe]

namespace Packed
open Fx (Action)

abbrev Operation (n : Nat) :=
  BitVec n → BitVec n → Except (Runtime.Error Empty) (BitVec n)

structure Binary where
  mm : Operation 64
  xx : Operation 128
  mm_ok : ∀ a b, ∃ r, mm a b = .ok r
  xx_ok : ∀ a b, ∃ r, xx a b = .ok r

def dest (c : Instruction_Context) (reg : BitVec 3) :=
  Runtime.concatBits (leftSize := 2) (rightSize := 3)
    (Runtime.concatBits (leftSize := 1) (rightSize := 1) c.rex_r4 c.rex_r3) reg

variable [inst : Bindings]

def mmCheck (c : Instruction_Context) (cont : Action Unit) : Action Unit := do
  if not (c.rep_prefix == 0) then liftM Report_Invalid_Opcode
  if c.lock_prefix_present then liftM Report_Invalid_Opcode
  if c.osz_prefix_present then liftM Report_Invalid_Opcode
  if c.rep_prefix != 0 then liftM Report_Invalid_Opcode
  if (← CR0.EM) == 0b1 then liftM Report_Invalid_Opcode
  if (← CR0.TS) == 0b1 then liftM Report_Not_Available_Exception
  FP87.Check_For_Pending_Unmasked_Floating_Point_Exceptions
  cont

def xxCheck (c : Instruction_Context) (cont : Action Unit) : Action Unit := do
  if not (c.rep_prefix == 0) then liftM Report_Invalid_Opcode
  if c.lock_prefix_present then liftM Report_Invalid_Opcode
  if c.rep_prefix != 0 then liftM Report_Invalid_Opcode
  if (← CR4.OSFXSR) == 0b0 then liftM Report_Invalid_Opcode
  if (← CR0.EM) == 0b1 then liftM Report_Invalid_Opcode
  if (← CR0.TS) == 0b1 then liftM Report_Not_Available_Exception
  cont

def Binary.mmFinish (f : Binary) (ip : Addr) (reg : BitVec 3) (a b : BitVec 64) :
    Action Unit := do
  FP87_Status.setTOP 0b000
  modify ({ · with Next_IP := ip })
  let result ← f.mm a b
  Write_MMX reg result
  FP87_Tag_Word.assign (← Std.Bits.Zero 16)

def Binary.xxFinish (f : Binary) (ip : Addr) (c : Instruction_Context)
    (reg : BitVec 3) (a b : BitVec 128) : Action Unit := do
  modify ({ · with Next_IP := ip })
  let result ← f.xx a b
  Write_XMM (size := 128) (dest c reg) result (c.vex_prefix_present or c.evex_prefix_present)

def Binary.mmReg (f : Binary) (ip : Addr) (c : Instruction_Context)
    (reg rm : BitVec 3) : Action Unit := do
  let a := Runtime.BitSlice.get (← Read_MMX reg) 0 64
  let b := Runtime.BitSlice.get (← Read_MMX rm) 0 64
  mmCheck c (f.mmFinish ip reg a b)

def Binary.xxReg (f : Binary) (ip : Addr) (c : Instruction_Context)
    (md : BitVec 2) (reg rm : BitVec 3) : Action Unit := do
  let a ← Read_XMM (dest c reg) 128
  let b ← Read_XMM (← Calculate_RM md rm c) 128
  xxCheck c (f.xxFinish ip c reg a b)

def Binary.mmMem (f : Binary) (ip : Addr) (c : Instruction_Context)
    (md : BitVec 2) (reg rm : BitVec 3) : Action Unit := do
  let (off,seg,next,rip,_) ← Effective_Address c.address_size c md rm 1 ip
  let a := Runtime.BitSlice.get (← Read_MMX reg) 0 64
  let addr ← Handle_RIP_Relative_Address c.address_size rip off next
  mmCheck c do
    let b ← Logical_Mem_Read seg addr 64 Memory_Access_Type.Memory_Read
      Memory_Alignment_Type.Normal_Alignment false
    f.mmFinish next reg a b

def Binary.xxMem (f : Binary) (ip : Addr) (c : Instruction_Context)
    (md : BitVec 2) (reg rm : BitVec 3) : Action Unit := do
  let (off,seg,next,rip,_) ← Effective_Address c.address_size c md rm 1 ip
  let a ← Read_XMM (dest c reg) 128
  let addr ← Handle_RIP_Relative_Address c.address_size rip off next
  xxCheck c do
    let b ← Logical_Mem_Read seg addr 128 Memory_Access_Type.Memory_Read
      Memory_Alignment_Type.Explicitly_Aligned false
    f.xxFinish next c reg a b

def Binary.select (f : Binary) (ip : Addr) (c : Instruction_Context)
    (b : BitVec 8) : Action Unit := do
  let md := b[7:6]
  let reg := b[5:3]
  let rm := b[2:0]
  let choice ← Select_Legacy_1_Opcode_D1 c (← In_64Bit_Mode) (← CPUID_MMX) (← CPUID_SSE2) b
  if choice == 1 then
    f.mmMem (← Std.Bits.Add_int (n := 64) ip 2) c md reg rm
    return ()
  if choice == -1 then
    Unimplemented_Feature "disabled decoder capability: CPUID_MMX" false true
    return ()
  if choice == 2 then
    f.mmReg (← Std.Bits.Add_int (n := 64) ip 2) c reg rm
    return ()
  if choice == -2 then
    Unimplemented_Feature "disabled decoder capability: CPUID_MMX" false true
    return ()
  if choice == 3 then
    f.xxMem (← Std.Bits.Add_int (n := 64) ip 2) c md reg rm
    return ()
  if choice == -3 then
    Unimplemented_Feature "disabled decoder capability: CPUID_SSE2" false true
    return ()
  if choice == 4 then
    f.xxReg (← Std.Bits.Add_int (n := 64) ip 2) c md reg rm
    return ()
  if choice == -4 then
    Unimplemented_Feature "disabled decoder capability: CPUID_SSE2" false true
    return ()
  Unimplemented_Feature "unselected instruction form" false true

def Binary.decode (f : Binary) : Addr → Instruction_Context → Action Unit :=
  getMod f.select

end Packed
end Kernel.Proofs.Direct.UserInstr
