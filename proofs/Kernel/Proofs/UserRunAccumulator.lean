import Kernel.Proofs.UserRunExchange
import Kernel.Proofs.UserRunExtend
import X86Proofs.Instructions.Pause.Form
import X86Proofs.Instructions.Nop.Form
import X86Proofs.Step.Decode.Legacy0Opcode90

namespace Kernel.Proofs.Direct.UserInstr
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open scoped X86.Machine.Hardware X86.Runtime.Syntax
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000
set_option pp.structureInstances false

def accumulatorPrimary : List (BitVec 8) := 0x90 :: exchangePrimary ++ [0x98,0x99]

variable [inst : Bindings] {i : Fin 16} {s : BusCpu} {n j : Nat} {ip : Addr}
  {c : Instruction_Context} {keep : Bool} {x : BitVec 8}

private theorem quiet90 (op : Opcode i s false c ip 0x90 n j keep) (d : DecoderState inst i s)
    (run : ∀ z, Prefix.Variant i s z → (Decode_Legacy_0 ip c).run (afterFetches z n) =
      if c.lock_prefix_present then some (.error Prefix.ud,afterFetches z j)
      else some (.ok (),withNextIP (afterFetches z j) (BitVec.add ip 1#64))) :
    PathReplay i s := by
  cases lock : c.lock_prefix_present
  · let a := BitVec.add ip 1#64
    refine (op.registers d.ready d.mode.lma (Regs.linear s a s.RFLAGS) (.refl _) j
      (.straight rfl (Canonical.next (op.low d) (k := 1) (by decide))) ?_).path
    intro z v
    have eq := run z v
    rw [lock] at eq
    obtain ⟨_,_,_,_,rfl⟩ := v
    exact eq
  · refine op.locked d j ?_
    intro z v
    have eq := run z v
    rw [lock] at eq
    exact eq

private theorem pause90 (op : Opcode i s false c ip 0x90 n j keep) (d : DecoderState inst i s)
    (rep : c.rep_prefix = 243) : PathReplay i s := by
  refine quiet90 op d ?_
  intro z v
  have m := d.mode.after v j
  rw [decodeLegacy0_run_of_opcode90 _ _ _ _ op.legacy.1.1.2.1 (op.read z v) m,
    decodeLegacy0Opcode90_run_of_pause _ _ _ _ rep m (features d.hardware.machine.env _)]
  cases lock : c.lock_prefix_present
  · have vm : (afterFetches z j).VMX_Operation_Mode ≠ VMX_Operation_Type.VMX_Non_Root := by
      obtain ⟨_,_,_,_,rfl⟩ := v
      change s.VMX_Operation_Mode ≠ _
      rw [d.vm]
      intro bad
      contradiction
    exact congrArg some (pause_form _ _ _ lock vm)
  · unfold Instructions.PAUSE
    rw [lock]
    rfl

private theorem nop90 (op : Opcode i s false c ip 0x90 n j keep) (d : DecoderState inst i s)
    (sel : Select_Legacy_0_Opcode_90 c true 0 = .ok 2) : PathReplay i s := by
  refine quiet90 op d ?_
  intro z v
  have m := d.mode.after v j
  have feat := features d.hardware.machine.env (afterFetches z j)
  rw [decodeLegacy0_run_of_opcode90 _ _ _ _ op.legacy.1.1.2.1 (op.read z v) m]
  have raw : (Decode_Legacy_0_Opcode_90 ip c 0x90).run (afterFetches z j) =
      (Instructions.NOP_90 (BitVec.add ip 1#64) c).run (afterFetches z j) := by
    unfold Decode_Legacy_0_Opcode_90
    decoder_select (afterFetches z j) m feat [] sel
    refine (specM_bind_run (liftM (Std.Bits.Add_int (n := 64) ip 1)) _
      (s := afterFetches z j) rfl).trans ?_
    exact specM_bind_pure_unit_run _ _
  rw [raw]
  unfold Instructions.NOP_90
  cases c.lock_prefix_present <;> rfl

private theorem swap90 (op : Opcode i s false c ip 0x90 n j keep) (d : DecoderState inst i s)
    (sel : Select_Legacy_0_Opcode_90 c true 0 = .ok 1) : PathReplay i s := by
  refine op.exchangeAcc d ?_
  intro z v
  have m := d.mode.after v j
  have feat := features d.hardware.machine.env (afterFetches z j)
  rw [decodeLegacy0_run_of_opcode90 _ _ _ _ op.legacy.1.1.2.1 (op.read z v) m]
  apply congrArg some
  unfold Decode_Legacy_0_Opcode_90
  decoder_select (afterFetches z j) m feat [] sel
  refine (specM_bind_run (liftM (Std.Bits.Add_int (n := 64) ip 1)) _
    (s := afterFetches z j) rfl).trans ?_
  exact specM_bind_pure_unit_run _ _

theorem Opcode.accumulator90 (op : Opcode i s false c ip 0x90 n j keep)
    (d : DecoderState inst i s) : PathReplay i s := by
  by_cases rep : c.rep_prefix = 0 ∨ c.rep_prefix = 242
  · rcases (show ∀ b : BitVec 1, b = 0 ∨ b = 1 by decide) c.rex_b3 with hb | hb
    · apply nop90 op d
      rcases rep with hr | hr <;> unfold Select_Legacy_0_Opcode_90 <;> rw [hr,hb] <;> rfl
    · apply swap90 op d
      rcases rep with hr | hr <;> unfold Select_Legacy_0_Opcode_90 <;> rw [hr,hb] <;> rfl
  by_cases pause : c.rep_prefix = 243
  · exact pause90 op d pause
  have sel : Select_Legacy_0_Opcode_90 c true 0 = .ok 0 := by
    have h0 : c.rep_prefix ≠ 0 := fun eq => rep (.inl eq)
    have h2 : c.rep_prefix ≠ 242 := fun eq => rep (.inr eq)
    unfold Select_Legacy_0_Opcode_90
    rw [beq_eq_false_iff_ne.mpr h0,beq_eq_false_iff_ne.mpr h2,beq_eq_false_iff_ne.mpr pause]
    rcases (show ∀ b : BitVec 1, b = 0 ∨ b = 1 by decide) c.rex_b3 with hb | hb <;> rw [hb] <;> rfl
  refine FullReplay.path (.gap (msg := "unimplemented feature: unselected instruction form")
    (by decide +kernel) j ?_)
  intro z v
  apply op.error v
  have m := d.mode.after v j
  have feat := features d.hardware.machine.env (afterFetches z j)
  change (Decode_Legacy_0 ip c).run _ = _
  rw [decodeLegacy0_run_of_opcode90 _ _ _ _ op.legacy.1.1.2.1 (op.read z v) m]
  apply congrArg some
  unfold Decode_Legacy_0_Opcode_90
  decoder_select (afterFetches z j) m feat [] sel
  rfl

theorem Opcode.accumulator (op : Opcode i s false c ip x n j keep)
    (d : DecoderState inst i s) (member : x ∈ accumulatorPrimary) : PathReplay i s := by
  change x ∈ (0x90 :: (exchangePrimary ++ [0x98,0x99])) at member
  simp only [List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at member
  rcases member with rfl | swap | rfl | rfl
  · exact op.accumulator90 d
  · exact op.exchange91 d swap
  · exact op.extend98 d
  · exact op.extend99 d

end Kernel.Proofs.Direct.UserInstr
