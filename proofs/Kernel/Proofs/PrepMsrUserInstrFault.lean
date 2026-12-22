import Kernel.Proofs.UserInstrOpcode
import Kernel.Proofs.ClockRead

namespace Kernel.Proofs.Direct.UserInstr
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {i : Fin 16} {s z : BusCpu} {c : Instruction_Context} {ip : Addr}
  {x : BitVec 8} {n j : Nat} {keep : Bool}

namespace SystemOp

def denial (invalid : Bool) : Prefix.Error :=
  if invalid then Prefix.ud else .raised (.Exception_Info ⟨GP_Exception,0,0⟩)

theorem current (mode : Prefix.Mode s) (v : Prefix.Variant i s z) (k : Nat) :
    Current_Mode.run (afterFetches z k) = (.ok .IA32e_Mode,afterFetches z k) := by
  obtain ⟨_,_,_,_,rfl⟩ := v
  exact currentMode_run _ mode.paging mode.lma

theorem outside (vm : s.VMX_Operation_Mode = .Outside_VMX_Operation)
    (v : Prefix.Variant i s z) (k : Nat) :
    (afterFetches z k).VMX_Operation_Mode = .Outside_VMX_Operation := by
  obtain ⟨_,_,_,_,rfl⟩ := v
  exact vm

variable [inst : Bindings]

set_option hygiene false in
local macro "select_system" dec:ident : tactic => `(tactic| (
  unfold $dec
  spec_bind_with mode
  spec_bind_rfl
  spec_bind_rfl!
  spec_bind_rfl
  refine (specM_bind_pure_unit_run _ s).trans ?_))

theorem invd (ip : Addr) (c : Instruction_Context) (mode : In64BitMode s)
    (user : s.CPL = 3) :
    (Decode_Legacy_1_Opcode_08 ip c).run s = (.error (denial c.lock_prefix_present),s) := by
  select_system Decode_Legacy_1_Opcode_08
  unfold Instructions.INVD
  cases lock : c.lock_prefix_present
  · spec_bind_with (get_run s)
    rw [user]
    rfl
  · rfl

theorem wbinvd (ip : Addr) (c : Instruction_Context) (mode : In64BitMode s)
    (user : s.CPL = 3) (vm : s.VMX_Operation_Mode = .Outside_VMX_Operation) :
    (Decode_Legacy_1_Opcode_09 ip c).run s = (.error (denial c.lock_prefix_present),s) := by
  select_system Decode_Legacy_1_Opcode_09
  unfold Instructions.WBINVD_1
  cases lock : c.lock_prefix_present
  · spec_bind_with (ClockRead.outside vm)
    spec_bind_with (get_run s)
    rw [user]
    rfl
  · rfl

set_option hygiene false in
local macro "msr_check" action:ident : tactic => `(tactic| (
  unfold $action
  rw [rex]
  cases lock : c.lock_prefix_present
  · spec_run_until [Current_Mode => cur]
    rw [user]
    rfl
  · rfl))

theorem wrmsr (ip : Addr) (c : Instruction_Context) (mode : In64BitMode s)
    (user : s.CPL = 3) (rex : c.rex2_prefix_present = false)
    (cur : Current_Mode.run s = (.ok .IA32e_Mode,s)) :
    (Decode_Legacy_1_Opcode_30 ip c).run s = (.error (denial c.lock_prefix_present),s) := by
  select_system Decode_Legacy_1_Opcode_30
  msr_check Instructions.WRMSR

theorem rdmsr (ip : Addr) (c : Instruction_Context) (mode : In64BitMode s)
    (user : s.CPL = 3) (rex : c.rex2_prefix_present = false)
    (cur : Current_Mode.run s = (.ok .IA32e_Mode,s)) :
    (Decode_Legacy_1_Opcode_32 ip c).run s = (.error (denial c.lock_prefix_present),s) := by
  select_system Decode_Legacy_1_Opcode_32
  msr_check Instructions.RDMSR

theorem rdtsc (ip : Addr) (c : Instruction_Context) (mode : In64BitMode s)
    (rex : c.rex2_prefix_present = false) (cr : s.CR4 = 0x620)
    (vm : s.VMX_Operation_Mode = .Outside_VMX_Operation) {tick : Addr}
    (time : ReadsTime inst tick) :
    (Decode_Legacy_1_Opcode_31 ip c).run s =
      if c.lock_prefix_present then (.error Prefix.ud,s)
      else (.ok (),{s with Next_IP := BitVec.add ip 1#64, GPR := ClockRead.stamp s.GPR tick}) := by
  have tsd : X86.CR4.TSD.run s = (.ok 0,s) := by
    change (Except.ok (s.CR4.extractLsb' 2 1),s) = _
    rw [cr]
    rfl
  select_system Decode_Legacy_1_Opcode_31
  unfold Instructions.RDTSC
  rw [rex]
  cases lock : c.lock_prefix_present
  · spec_bind_with tsd
    spec_bind_with (get_run s)
    spec_bind_rfl
    spec_bind_with (ClockRead.outside vm)
    spec_bind_rfl
    exact ClockRead.operation time _
  · rfl

end SystemOp

variable [inst : Bindings]

theorem Opcode.denied (op : Opcode i s true c ip x n j keep) (h : FullReady s)
    (invalid : Bool) (k : Nat) (run : ∀ z, Prefix.Variant i s z →
      (decoder true ip c).run (afterFetches z n) =
        some (.error (SystemOp.denial invalid),afterFetches z k)) : FullReplay i s := by
  cases invalid with
  | true => exact .fault h k ⟨UD_Exception,0,0⟩ (.inr (.inr rfl)) fun z v => op.error v (run z v)
  | false => exact .fault h k ⟨GP_Exception,0,0⟩ (.inl rfl) fun z v => op.error v (run z v)

theorem Opcode.cacheMsr (op : Opcode i s true c ip x n j keep) (h : FullReady s)
    (mode : Prefix.Mode s) (vm : s.VMX_Operation_Mode = .Outside_VMX_Operation)
    (member : x ∈ ([0x08,0x09,0x30,0x32] : List (BitVec 8))) : FullReplay i s := by
  apply op.denied h c.lock_prefix_present j
  intro z v
  have rex := op.legacy.1.1.2.1
  have md := mode.after v j
  have user : (afterFetches z j).CPL = 3 := (h.variant v).ready.user
  change (Decode_Legacy_1 ip c).run (afterFetches z n) = _
  unfold Decode_Legacy_1
  rw [ite_eq_right (fun a => Bool.false_ne_true (rex.symm.trans a))]
  rw [partialSpecM_liftTotal_bind_run _ _ (op.read z v),partialSpecM_liftTotal_bind_run _ _ md]
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl
  · exact congrArg some (SystemOp.invd ip c md user)
  · exact congrArg some (SystemOp.wbinvd ip c md user (SystemOp.outside vm v j))
  · exact congrArg some (SystemOp.wrmsr ip c md user rex (SystemOp.current mode v j))
  · exact congrArg some (SystemOp.rdmsr ip c md user rex (SystemOp.current mode v j))

end Kernel.Proofs.Direct.UserInstr
