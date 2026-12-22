import Kernel.Proofs.UserInstrBswap
import Kernel.Proofs.UserInstrImmByte
import X86Proofs.Step.Decode.Legacy0Opcode91
import X86Proofs.Instructions.Xchg.Generated.Acc.Form

namespace Kernel.Proofs.Direct.UserInstr
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open scoped X86.Machine.Hardware X86.Runtime.Syntax
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000
set_option pp.structureInstances false

variable {i : Fin 16} {s z : BusCpu} {n j : Nat} {ip : Addr}
  {c : Instruction_Context} {keep : Bool} {x : BitVec 8}

private theorem exchangeLock (m : In64BitMode z)
    (size : c.operand_size = 16 ∨ c.operand_size = 32 ∨ c.operand_size = 64)
    (lock : c.lock_prefix_present = true) (a : Addr) (op : BitVec 8) :
    (Instructions.XCHG_GPRv_OrAX_0 a c op).run z = (.error Prefix.ud,z) := by
  have form : {c with operand_size := c.operand_size, lock_prefix_present := true} = c := by
    rw [← lock]
  rw [← form]
  rcases size with h | h | h
  all_goals
    rw [h]
    unfold Instructions.XCHG_GPRv_OrAX_0
    spec_bind_with (readGPR_run _ _ _ (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) m)
    rfl

private def exchangeResult (w : Nat) (r : BitVec 5) (s : BusCpu) (a : Addr) : BusCpu :=
  writeResultPair s 0 r ((Operand.reg r : Operand w).read s)
    ((Operand.reg 0 : Operand w).read s) a

private theorem exchangeRun (m : In64BitMode z)
    (size : c.operand_size = 16 ∨ c.operand_size = 32 ∨ c.operand_size = 64)
    (lock : c.lock_prefix_present = false) (a : Addr) (op : BitVec 8) :
    (Instructions.XCHG_GPRv_OrAX_0 a c op).run z =
      (.ok (),exchangeResult c.operand_size.toNat
        (gprNumber c.rex_b4 c.rex_b3 (op.extractLsb' 0 3)) z a) := by
  rcases size with h | h | h
  · rw [xchg_r16_ax_form _ _ _ _ m h lock,h]
    rfl
  · rw [xchg_r_rax_form _ _ _ _ m 32 (by decide) h lock,h]
    rfl
  · rw [xchg_r_rax_form _ _ _ _ m 64 (by decide) h lock,h]
    rfl

variable [inst : Bindings]

theorem Opcode.exchangeAcc (op : Opcode i s false c ip x n j keep)
    (d : DecoderState inst i s)
    (run : ∀ z, Prefix.Variant i s z → (Decode_Legacy_0 ip c).run (afterFetches z n) =
      some ((Instructions.XCHG_GPRv_OrAX_0 (BitVec.add ip 1#64) c x).run (afterFetches z j))) :
    PathReplay i s := by
  have size := op.legacy.operand
  cases lock : c.lock_prefix_present
  · let a := BitVec.add ip 1#64
    let r := gprNumber c.rex_b4 c.rex_b3 (x.extractLsb' 0 3)
    let u := {Regs.linear s a s.RFLAGS with
      regs := (exchangeResult c.operand_size.toNat r s a).GPR}
    refine (op.registers d.ready d.mode.lma u (.refl _) j
      (.straight rfl (Canonical.next (op.low d) (k := 1) (by decide))) ?_).path
    intro z v
    change (Decode_Legacy_0 ip c).run _ = _
    rw [run z v,exchangeRun (d.mode.after v j) size lock]
    obtain ⟨_,_,_,_,rfl⟩ := v
    rfl
  · refine op.locked d j ?_
    intro z v
    change (Decode_Legacy_0 ip c).run _ = _
    rw [run z v,exchangeLock (d.mode.after v j) size lock]

def exchangePrimary : List (BitVec 8) := [0x91,0x92,0x93,0x94,0x95,0x96,0x97]

theorem Opcode.exchange91 (op : Opcode i s false c ip x n j keep)
    (d : DecoderState inst i s) (member : x ∈ exchangePrimary) : PathReplay i s := by
  have byte : UInt8.ofBitVec x ∈ [0x91,0x92,0x93,0x94,0x95,0x96,0x97] := by
    simp only [exchangePrimary,List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  refine op.exchangeAcc d ?_
  intro z v
  have m := d.mode.after v j
  rw [decodeLegacy0_run_of_opcode91to97 _ _ _ _ op.legacy.1.1.2.1 _ byte (op.read z v) m,
    decodeLegacy0Opcode91_run_of_xchg _ _ _ _ m (features d.hardware.machine.env _)]

end Kernel.Proofs.Direct.UserInstr
