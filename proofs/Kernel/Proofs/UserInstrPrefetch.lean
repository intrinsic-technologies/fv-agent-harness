import Kernel.Proofs.UserInstrHint
import X86Proofs.Step.Decode.Legacy1Opcode18

namespace Kernel.Proofs.Direct.UserInstr
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open scoped X86.Machine.Hardware X86.Runtime.Syntax
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable [inst : Bindings] {i : Fin 16} {s t : BusCpu} {n j : Nat} {ip : Addr}
  {c : Instruction_Context} {keep : Bool}

omit inst in
theorem modrmRegCases (r : BitVec 3) :
    r = 0#3 ∨ r = 1#3 ∨ r = 2#3 ∨ r = 3#3 ∨ r = 4#3 ∨ r = 5#3 ∨ r = 6#3 ∨ r = 7#3 := by
  revert r
  decide

private def hint18 (r : BitVec 3) : Option Hint :=
  if r = 0 then some .nta else if r = 1 then some .t0 else
    if r = 2 then some .t1 else if r = 3 then some .t2 else none

private def body18 (ip : Addr) (c : Instruction_Context) (b : BitVec 8) : Prefix.SM Unit :=
  if b.extractLsb' 6 2 = 3#2 then Instructions.NOP_90 (BitVec.add ip 2#64) c else
    match hint18 (b.extractLsb' 3 3) with
    | some h => h.body (BitVec.add ip 2#64) c (b.extractLsb' 6 2) (b.extractLsb' 0 3)
    | none => Instructions.NOP_MEMv_GPRv_0F19 (BitVec.add ip 2#64) c (b.extractLsb' 6 2)
        (b.extractLsb' 0 3)

private theorem decode18 (ip : Addr) (c : Instruction_Context) (s t : BusCpu) (b : BitVec 8)
    (read : (Mem_Fetch (BitVec.add ip 1#64) 8).run s = (.ok b,t))
    (m : In64BitMode t) (f : DecoderFeatures t) :
    (Decode_Legacy_1_Opcode_18 ip c).run s = (body18 ip c b).run t := by
  unfold body18
  split
  · rename_i md
    rcases modrmRegCases (b.extractLsb' 3 3) with r | r | r | r | r | r | r | r
    · exact decodeLegacy1Opcode18_run_of_r0_register s t ip c b md r m f read
    · exact decodeLegacy1Opcode18_run_of_r1_register s t ip c b md r m f read
    · exact decodeLegacy1Opcode18_run_of_r2_register s t ip c b md r m f read
    · exact decodeLegacy1Opcode18_run_of_r3_register s t ip c b md r m f read
    · exact decodeLegacy1Opcode18_run_of_r4_register s t ip c b md r m f read
    · exact decodeLegacy1Opcode18_run_of_r5_register s t ip c b md r m f read
    · exact decodeLegacy1Opcode18_run_of_r6_register s t ip c b md r m f read
    · exact decodeLegacy1Opcode18_run_of_r7_register s t ip c b md r m f read
  · rename_i md
    rcases modrmRegCases (b.extractLsb' 3 3) with r | r | r | r | r | r | r | r <;> rw [r]
    · exact decodeLegacy1Opcode18_run_of_prefetch .nta s t ip c b md r m f read
    · exact decodeLegacy1Opcode18_run_of_prefetch .t0 s t ip c b md r m f read
    · exact decodeLegacy1Opcode18_run_of_prefetch .t1 s t ip c b md r m f read
    · exact decodeLegacy1Opcode18_run_of_prefetch .t2 s t ip c b md r m f read
    · exact decodeLegacy1Opcode18_run_of_r4_memory s t ip c b md r m f read
    · exact decodeLegacy1Opcode18_run_of_r5_memory s t ip c b md r m f read
    · exact decodeLegacy1Opcode18_run_of_r6_memory s t ip c b md r m f read
    · exact decodeLegacy1Opcode18_run_of_r7_memory s t ip c b md r m f read

theorem Opcode.prefetch (op : Opcode i s true c ip 0x18 n j keep) (d : DecoderState inst i s)
    (extra : OperandState s) : PathReplay i s := by
  have dispatch : op.RunsForm j (Decode_Legacy_1_Opcode_18 ip c) := fun z v =>
    decodeLegacy1_run_of_opcode18 _ _ _ _ op.legacy.1.1.2.1 (d.mode.after v j) (op.read z v)
  have fail (z u : BusCpu) (e : Prefix.Error)
      (read : (Mem_Fetch (BitVec.add ip 1#64) 8).run z = (.error e,u)) :
      (Decode_Legacy_1_Opcode_18 ip c).run z = (.error e,u) := by
    unfold Decode_Legacy_1_Opcode_18
    spec_bind_rfl
    exact specM_bind_run_error _ _ read
  rcases op.modRM d _ dispatch fail (body18 ip c) (decode18 ip c) with done | ⟨b,k,form⟩
  · exact done
  unfold body18 at form
  split at form
  · exact op.nopAt d k _ (Canonical.next (op.low d) (k := 2) (by decide)) form
  · rename_i md
    split at form
    · exact op.prefetchMemory d extra k _ _ _ md form
    · exact op.nopParsed d k _ _ md form

theorem Opcode.prefetchReserved (op : Opcode i s true c ip 0x0d n j keep)
    (d : DecoderState inst i s) (k : Nat) (mod : BitVec 2) (rm : BitVec 3)
    (form : op.RunsForm k
      (Instructions.PREFETCH_RESERVED_0F0Dr2 (BitVec.add ip 2#64) c mod rm)) :
    PathReplay i s := by
  obtain ⟨r,l,f,ok,run⟩ := d.addressEnd op.legacy k (BitVec.add ip 2#64) mod rm
  cases r with
  | error e =>
    refine op.addressError d l (f e rfl) ?_
    intro z v
    rw [form z v]
    unfold Instructions.PREFETCH_RESERVED_0F0Dr2
    exact congrArg some (specM_bind_run_error _ _ (run z v))
  | ok next =>
    cases lock : c.lock_prefix_present
    · obtain ⟨q,m,g,bit⟩ := Prefix.ReadsUd.cpuidBit (i := i) (s := s) (n := l)
        d.hardware.machine.env 0x00000007 0x00000000 0b10 0b00000
      cases q with
      | error e =>
        refine op.addressError d m (g e rfl) ?_
        intro z v
        rw [form z v]
        unfold Instructions.PREFETCH_RESERVED_0F0Dr2
        apply congrArg some
        spec_bind_with (run z v)
        rw [lock]
        exact specM_bind_run_error _ _ (bit z v)
      | ok present =>
        cases present
        · refine op.nopAt d m next (.afterModRM (op.low d) (ok next rfl)) ?_
          intro z v
          rw [form z v]
          unfold Instructions.PREFETCH_RESERVED_0F0Dr2 Instructions.NOP_90
          apply congrArg some
          spec_bind_with (run z v)
          rw [lock]
          spec_bind_with (bit z v)
          rfl
        · refine (FullReplay.gap
            (msg := "unimplemented feature: unselected PREFETCHWT1 instruction form")
            (by decide +kernel) m fun z v => op.error v ?_).path
          rw [form z v]
          unfold Instructions.PREFETCH_RESERVED_0F0Dr2
          apply congrArg some
          spec_bind_with (run z v)
          rw [lock]
          spec_bind_with (bit z v)
          rfl
    · refine op.locked d l ?_
      intro z v
      rw [form z v]
      unfold Instructions.PREFETCH_RESERVED_0F0Dr2
      apply congrArg some
      spec_bind_with (run z v)
      rw [lock]
      rfl

private def body0D (ip : Addr) (c : Instruction_Context) (b : BitVec 8) : Prefix.SM Unit :=
  if b.extractLsb' 6 2 = 3#2 then Instructions.NOP_90 (BitVec.add ip 2#64) c
  else if b.extractLsb' 3 3 = 1#3 ∨ b.extractLsb' 3 3 = 3#3 then
    Hint.write.body (BitVec.add ip 2#64) c (b.extractLsb' 6 2) (b.extractLsb' 0 3)
  else if b.extractLsb' 3 3 = 2#3 then
    Instructions.PREFETCH_RESERVED_0F0Dr2 (BitVec.add ip 2#64) c (b.extractLsb' 6 2)
      (b.extractLsb' 0 3)
  else
    Instructions.NOP_MEMv_0F1F (BitVec.add ip 2#64) c (b.extractLsb' 6 2) (b.extractLsb' 0 3)

set_option hygiene false in
local macro "form0D" k:num form:term:max : tactic => `(tactic| (
  have sel : Select_Legacy_1_Opcode_0D c true b = .ok $k := by
    simp [Select_Legacy_1_Opcode_0D,x86_runtime,pure,Except.pure,md,r,HAnd.hAnd,AndOp.and,
      strictAnd]
  have run : (Decode_Legacy_1_Opcode_0D ip c).run s = ($form).run t := by
    unfold Decode_Legacy_1_Opcode_0D
    decode_modrm_form s t ip read m f sel
  exact run))

private theorem decode0D (ip : Addr) (c : Instruction_Context) (s t : BusCpu) (b : BitVec 8)
    (read : (Mem_Fetch (BitVec.add ip 1#64) 8).run s = (.ok b,t))
    (m : In64BitMode t) (f : DecoderFeatures t) :
    (Decode_Legacy_1_Opcode_0D ip c).run s = (body0D ip c b).run t := by
  unfold body0D
  split
  · rename_i md
    have r := md
    form0D 3 (Instructions.NOP_GPRv_GPRv_0F0D (BitVec.add ip 2#64) c)
  · rename_i md
    split
    · rename_i r
      rcases r with r | r
      · form0D 1 (Instructions.PREFETCHW_0F0Dr1 (BitVec.add ip 2#64) c (b.extractLsb' 6 2)
          (b.extractLsb' 0 3))
      · form0D 2 (Instructions.PREFETCHW_0F0Dr3 (BitVec.add ip 2#64) c (b.extractLsb' 6 2)
          (b.extractLsb' 0 3))
    · rename_i r13
      split
      · rename_i r
        form0D 5 (Instructions.PREFETCH_RESERVED_0F0Dr2 (BitVec.add ip 2#64) c
          (b.extractLsb' 6 2) (b.extractLsb' 0 3))
      · rename_i r2
        rcases modrmRegCases (b.extractLsb' 3 3) with r | r | r | r | r | r | r | r
        · form0D 4 (Instructions.PREFETCH_EXCLUSIVE_MEMmprefetch (BitVec.add ip 2#64) c
            (b.extractLsb' 6 2) (b.extractLsb' 0 3))
        · exact absurd (.inl r) r13
        · exact absurd r r2
        · exact absurd (.inr r) r13
        · form0D 6 (Instructions.PREFETCH_RESERVED_0F0Dr4 (BitVec.add ip 2#64) c
            (b.extractLsb' 6 2) (b.extractLsb' 0 3))
        · form0D 7 (Instructions.PREFETCH_RESERVED_0F0Dr5 (BitVec.add ip 2#64) c
            (b.extractLsb' 6 2) (b.extractLsb' 0 3))
        · form0D 8 (Instructions.PREFETCH_RESERVED_0F0Dr6 (BitVec.add ip 2#64) c
            (b.extractLsb' 6 2) (b.extractLsb' 0 3))
        · form0D 9 (Instructions.PREFETCH_RESERVED_0F0Dr7 (BitVec.add ip 2#64) c
            (b.extractLsb' 6 2) (b.extractLsb' 0 3))

theorem Opcode.prefetchW (op : Opcode i s true c ip 0x0d n j keep) (d : DecoderState inst i s)
    (extra : OperandState s) : PathReplay i s := by
  have dispatch : op.RunsForm j (Decode_Legacy_1_Opcode_0D ip c) := by
    intro z v
    change (Decode_Legacy_1 ip c).run _ = _
    unfold Decode_Legacy_1
    rw [ite_eq_right (fun a => Bool.false_ne_true (op.legacy.1.1.2.1.symm.trans a))]
    rw [partialSpecM_liftTotal_bind_run _ _ (op.read z v)]
    rw [partialSpecM_liftTotal_bind_run _ _ (d.mode.after v j)]
    rfl
  have fail (z u : BusCpu) (e : Prefix.Error)
      (read : (Mem_Fetch (BitVec.add ip 1#64) 8).run z = (.error e,u)) :
      (Decode_Legacy_1_Opcode_0D ip c).run z = (.error e,u) := by
    unfold Decode_Legacy_1_Opcode_0D
    spec_bind_rfl
    exact specM_bind_run_error _ _ read
  rcases op.modRM d _ dispatch fail (body0D ip c) (decode0D ip c) with done | ⟨b,k,form⟩
  · exact done
  unfold body0D at form
  split at form
  · exact op.nopAt d k _ (Canonical.next (op.low d) (k := 2) (by decide)) form
  · rename_i md
    split at form
    · exact op.prefetchMemory d extra k .write _ _ md form
    · split at form
      · exact op.prefetchReserved d k _ _ form
      · exact op.nopMemory d k _ _ md form

end Kernel.Proofs.Direct.UserInstr
