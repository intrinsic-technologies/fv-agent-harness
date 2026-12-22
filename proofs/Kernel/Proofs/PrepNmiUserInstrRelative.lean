import Kernel.Proofs.PrepNmiUserInstrCount
import Kernel.Proofs.UserInstrLive

namespace Kernel.Proofs.Direct.UserInstr
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.maxSteps 500

variable {i : Fin 16} {s : BusCpu} {c : Instruction_Context} {ip : Addr}
    {x : BitVec 8} {n j size : Nat} {esc keep : Bool}

namespace Branch

theorem sequential (low : ip.toNat < 2^46) (width : size = 8 ∨ size = 32) :
    Canonical (next ip size) := by
  change Canonical (ip + 1#64 + BitVec.ofNat 64 (size / 8))
  rw [BitVec.add_assoc]
  rcases width with rfl | rfl
  · exact Canonical.next (k := 2) low (by decide)
  · exact Canonical.next (k := 5) low (by decide)

def registers (s : BusCpu) (take : Bool) (regs : Runtime.Array 32 Addr)
    (endIP dest : Addr) : Regs :=
  ⟨s.RFLAGS,endIP,if take then dest else s.RIP,if take then true else s.Branch_Taken,regs⟩

theorem resume (low : ip.toNat < 2^46) (width : size = 8 ∨ size = 32)
    (take : Bool) (regs : Runtime.Array 32 Addr) (disp : BitVec size) (k : Nat) :
    ResumeOK s ((registers s take regs (next ip size) (target ip disp)).finish s keep k) := by
  cases take
  · exact ResumeOK.straight rfl (sequential low width)
  · exact ResumeOK.taken rfl (relative ip low disp width)

variable [inst : Bindings]

theorem replay (op : Opcode i s esc c ip x n j keep) (d : DecoderState inst i s)
    (width : size = 8 ∨ size = 32) (reject take : Bool) (regs : Runtime.Array 32 Addr)
    (run : ∀ {z : BusCpu} {k : Nat} {r : Result (BitVec size)}, Prefix.Variant i s z →
      (Mem_Fetch (BitVec.add ip 1#64) size).run (afterFetches z j) = (r,afterFetches z k) →
      (decoder esc ip c).run (afterFetches z n) =
        some (outcome reject ip take regs (afterFetches z k) r)) : PathReplay i s := by
  obtain ⟨r,count,fault,_,_,_,fetch⟩ := UserAccess.fetch d.hardware d.code d.memory.holes
    (d.memory.slots i) j (BitVec.add ip 1#64) size (width.imp_right (fun eq => .inr (.inl eq)))
  apply FullReplay.path
  cases r with
  | error e =>
    obtain ⟨info,rfl,vector⟩ := fault e rfl
    exact .fault d.ready (j+count) info (vector.imp_right Or.inl)
      (fun z v => op.error v (run v (fetch z v)))
  | ok disp =>
    cases reject with
    | true =>
      exact .fault d.ready (j+count) ⟨UD_Exception,0,0⟩ (.inr (.inr rfl))
        (fun z v => op.error v (run v (fetch z v)))
    | false =>
      refine op.registers d.ready d.mode.lma (registers s take regs (next ip size) (target ip disp))
        (.refl _) (j+count) (resume (op.low d) width take regs disp _) ?_
      intro z v
      rw [run v (fetch z v)]
      obtain ⟨_,_,_,_,rfl⟩ := v
      cases take <;> rfl

end Branch

variable [inst : Bindings]

def relativePrimary : List (BitVec 8) := jccOpcodes8 ++ [0xe0,0xe1,0xe2,0xe3,0xe9,0xeb]
def branchEscape : List (BitVec 8) := jccOpcodes32

theorem Opcode.relativeEscape (op : Opcode i s true c ip x n j keep)
    (d : DecoderState inst i s) (member : x ∈ branchEscape) : PathReplay i s :=
  Branch.replay (size := 32) op d (.inr rfl) c.lock_prefix_present (Branch.test x s) s.GPR
    (fun v f => Branch.jcc32 op member d.hardware d.mode (op.low d) v f)

theorem Opcode.relativePrimary (op : Opcode i s false c ip x n j keep)
    (d : DecoderState inst i s) (member : x ∈ relativePrimary) : PathReplay i s := by
  rcases List.mem_append.mp member with cond | other
  · exact Branch.replay (size := 8) op d (.inl rfl) c.lock_prefix_present (Branch.test x s) s.GPR
      (fun v f => Branch.jcc8 op cond d.hardware d.mode (op.low d) v f)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at other
  rcases other with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Branch.replay (size := 8) op d (.inl rfl)
      (inst.processor.config.MODEP5 || c.lock_prefix_present)
      (Branch.countTake c.address_size .LOOPNE s) (Branch.countRegs c.address_size s)
      (fun v f => Branch.loopNE op d.hardware d.mode (op.low d) v f)
  · exact Branch.replay (size := 8) op d (.inl rfl)
      (inst.processor.config.MODEP5 || c.lock_prefix_present)
      (Branch.countTake c.address_size .LOOPE s) (Branch.countRegs c.address_size s)
      (fun v f => Branch.loopE op d.hardware d.mode (op.low d) v f)
  · exact Branch.replay (size := 8) op d (.inl rfl) c.lock_prefix_present
      (Branch.countTake c.address_size .LOOP s) (Branch.countRegs c.address_size s)
      (fun v f => Branch.loopAlways op d.hardware d.mode (op.low d) v f)
  · exact Branch.replay (size := 8) op d (.inl rfl) c.lock_prefix_present
      (Branch.zeroTake c.address_size s) s.GPR
      (fun v f => Branch.jcxz op d.hardware d.mode (op.low d) v f)
  · exact Branch.replay (size := 32) op d (.inr rfl) c.lock_prefix_present true s.GPR
      (fun v f => Branch.jmp32 op d.hardware d.mode (op.low d) v f)
  · exact Branch.replay (size := 8) op d (.inl rfl) c.lock_prefix_present true s.GPR
      (fun v f => Branch.jmp8 op d.hardware d.mode (op.low d) v f)

end Kernel.Proofs.Direct.UserInstr
