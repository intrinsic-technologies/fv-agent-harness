import Kernel.Proofs.PrepPciSimdFeatures
import Kernel.Proofs.PrepPciSimdMod
import X86Proofs.Step.Decode.Legacy1Opcode50
import X86Proofs.Instructions.Movmskps.Generated.RX.Form
import X86Proofs.Instructions.Movmskpd.Generated.RX.Form

namespace Kernel.Proofs.Direct.UserInstr
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000
set_option backward.isDefEq.lazyWhnfCore false
set_option pp.structureInstances false

variable [inst : Bindings] {i : Fin 16} {s z : BusCpu} {ip : Addr} {c : Instruction_Context}
  {n j k : Nat} {b : BitVec 8} {keep : Bool}

theorem DecoderState.sseAfter (d : DecoderState inst i s) (v : Prefix.Variant i s z) (k : Nat) :
    Prelude.SupportedSSE inst.processor (afterFetches z k) := by
  refine ⟨Fx.sse d.hardware.machine.env _,?_,?_⟩
  · obtain ⟨_,_,_,_,rfl⟩ := v
    change Prelude.CR0.SSEEnabled s.CR0
    rw [d.hardware.machine.cr0]
    exact ⟨rfl,rfl⟩
  · obtain ⟨_,_,_,_,rfl⟩ := v
    change Prelude.CR4.SSEEnabled s.CR4
    rw [d.hardware.machine.cr4]
    exact ⟨rfl,rfl⟩

def Fx.maskAction (ip : Addr) (c : Instruction_Context) (reg rm : BitVec 3) : Prefix.SM Unit :=
  if c.osz_prefix_present then Instructions.MOVMSKPD_GPR32_XMMpd ip c 3 reg rm
  else Instructions.MOVMSKPS_GPR32_XMMps ip c 3 reg rm

private theorem maskDecode (read : Fx.ModByte i s ip j k b)
    (op : Opcode i s true c ip 0x50 n j keep) (d : DecoderState inst i s)
    (md : b.extractLsb' 6 2 = 3) (v : Prefix.Variant i s z) :
    (decoder true ip c).run (afterFetches z n) =
      some ((Fx.maskAction (BitVec.add ip 2#64) c (b.extractLsb' 3 3)
        (b.extractLsb' 0 3)).run (afterFetches z k)) := by
  change (Decode_Legacy_1 ip c).run _ = _
  rw [decodeLegacy1_run_of_opcode50 _ _ ip c op.legacy.1.1.2.1 (d.mode.after v j) (op.read z v)]
  have env := d.hardware.machine.env
  unfold Fx.maskAction
  cases osz : c.osz_prefix_present
  · rw [decodeLegacy1Opcode50_run_of_register _ _ ip c osz b md (d.mode.after v k)
      (features env _) (Fx.sse env _) (read z v),md]
    rfl
  · rw [decodeLegacy1Opcode50_run_of_66_register _ _ ip c osz b md (d.mode.after v k)
      (features env _) (Fx.sse2 env _) (read z v),md]
    rfl

omit inst in
private theorem maskBad (mode : In64BitMode s) (reg rm : BitVec 3)
    (evex : c.evex_prefix_present = false)
    (bad : ¬(c.rep_prefix = 0 ∧ c.lock_prefix_present = false)) :
    (Fx.maskAction ip c reg rm).run s = (.error Prefix.ud,s) := by
  unfold Fx.maskAction
  split
  · unfold Instructions.MOVMSKPD_GPR32_XMMpd
    simp only [calculateRM_run_of_mod3 rm c evex,liftM_ok]
    spec_bind_with (readXMM128_run _ _ mode)
    by_cases rep : c.rep_prefix = 0
    · have lock : c.lock_prefix_present = true := by
        cases h : c.lock_prefix_present
        · exact (bad ⟨rep,h⟩).elim
        · rfl
      rw [rep,lock]; rfl
    · rw [beq_eq_false_iff_ne.mpr rep]; rfl
  · unfold Instructions.MOVMSKPS_GPR32_XMMps
    simp only [calculateRM_run_of_mod3 rm c evex,liftM_ok]
    spec_bind_with (readXMM128_run _ _ mode)
    by_cases rep : c.rep_prefix = 0
    · have lock : c.lock_prefix_present = true := by
        cases h : c.lock_prefix_present
        · exact (bad ⟨rep,h⟩).elim
        · rfl
      rw [rep,lock]; rfl
    · rw [beq_eq_false_iff_ne.mpr rep]; rfl

theorem Fx.ModByte.maskReg (read : Fx.ModByte i s ip j k b)
    (op : Opcode i s true c ip 0x50 n j keep) (d : DecoderState inst i s)
    (md : b.extractLsb' 6 2 = 3) : PathReplay i s := by
  have evex := op.legacy.1.1.2.2.2.1
  by_cases good : c.rep_prefix = 0 ∧ c.lock_prefix_present = false
  · let src : Operand 128 := .xmm (gprNumber c.rex_b4 c.rex_b3 (b.extractLsb' 0 3))
    let dst : Operand 32 := .reg (gprNumber c.rex_r4 c.rex_r3 (b.extractLsb' 3 3))
    let w : Nat := if c.osz_prefix_present then 64 else 32
    refine op.wrote d k (BitVec.add ip 2#64) (Canonical.next (op.low d) (k := 2) (by decide))
      dst ⟨_,.inl rfl⟩ (movmskSpec w (src.read s)) ?_
    intro z v
    rw [maskDecode read op d md v]
    have mode := d.mode.after v k
    have supported := d.sseAfter v k
    unfold Fx.maskAction w
    cases osz : c.osz_prefix_present
    · simp only [Bool.false_eq_true,↓reduceIte]
      rw [movmskps_r32_xmm_form _ _ _ _ _ mode supported good.1 good.2 osz evex]
      obtain ⟨_,_,_,_,rfl⟩ := v
      rfl
    · simp only [↓reduceIte]
      rw [movmskpd_r32_xmm_form _ _ _ _ _ mode supported good.1 good.2 evex]
      obtain ⟨_,_,_,_,rfl⟩ := v
      rfl
  · refine op.locked d k ?_
    intro z v
    rw [maskDecode read op d md v,maskBad (d.mode.after v k) _ _ evex good]

end Kernel.Proofs.Direct.UserInstr
