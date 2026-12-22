import Kernel.Proofs.PrepMsrUserInstrMov
import Kernel.Proofs.PrepMsrUserInstrModrm

namespace Kernel.Proofs.Direct.UserInstr
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec SystemOp
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable [inst : Bindings] {i : Fin 16} {s : BusCpu} {c : Instruction_Context} {ip : Addr}
  {x : BitVec 8} {n j : Nat} {keep : Bool}

theorem SystemOp.action_denied (member : x ∈ moves) (ip : Addr)
    (c : Instruction_Context) (b : BitVec 8) : Denied (action x ip c b) := by
  simp only [moves,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl
  · exact fromCR (BitVec.add ip 2#64) c b[5:3] b[2:0]
  · exact fromDR (BitVec.add ip 2#64) c b[5:3] b[2:0]
  · exact toCR (BitVec.add ip 2#64) c b[5:3] b[2:0]
  · exact toDR (BitVec.add ip 2#64) c b[5:3] b[2:0]

theorem Opcode.moveSystem (op : Opcode i s true c ip x n j keep) (h : FullReady s)
    (mode : Prefix.Mode s) (vm : s.VMX_Operation_Mode = .Outside_VMX_Operation)
    (cr : s.CR4 = 0x620) (mem : Prefix.Bytes i s) (member : x ∈ moves) : FullReplay i s := by
  obtain ⟨r,k,f,read⟩ := mem.fetch (n := j) (BitVec.add ip 1#64)
  cases r with
  | error e =>
    obtain ⟨info,rfl,vector⟩ := f e rfl
    refine .fault h k info (vector.imp_right Or.inl) ?_
    intro z v
    apply op.error v
    exact decodeMove op member mode v (read z v)
  | ok b =>
    obtain ⟨invalid,run⟩ := action_denied member ip c b
    apply op.denied h invalid k
    intro z v
    have ctl : (afterFetches z k).CR4 = 0x620 := by
      obtain ⟨_,_,_,_,rfl⟩ := v
      exact cr
    have ring : Ring (afterFetches z k) :=
      ⟨mode.after v k,current mode v k,(h.variant v).ready.user,outside vm v k,ctl⟩
    exact (decodeMove op member mode v (read z v)).trans (congrArg some (run _ ring))

end Kernel.Proofs.Direct.UserInstr
