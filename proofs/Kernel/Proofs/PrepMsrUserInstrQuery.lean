import Kernel.Proofs.PrepMsrUserInstrCpuid
import Kernel.Proofs.PrepMsrUserInstrIssued
import Kernel.Proofs.UserInstrRegister
import Kernel.Proofs.UserInstrSyscall

namespace Kernel.Proofs.Direct.UserInstr
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable [inst : Bindings] {i : Fin 16} {s z : BusCpu} {c : Instruction_Context}
  {ip : Addr} {x : BitVec 8} {n j : Nat} {keep : Bool}

private theorem systemRegs (op : Opcode i s true c ip x n j keep) (h : FullReady s)
    (mode : Prefix.Mode s) (low : ip.toNat < 2^46) (rs : Runtime.Array 32 Addr)
    (run : ∀ z, Prefix.Variant i s z → (decoder true ip c).run (afterFetches z n) =
      some (.ok (),{SystemOp.issued z j ip with GPR := rs})) : PathReplay i s := by
  let u : Regs := {Regs.linear s (BitVec.add ip 1#64) s.RFLAGS with regs := rs}
  refine FullReplay.path (op.registers h mode.lma u (.refl _) j
    (ResumeOK.straight rfl (Canonical.next low (k := 1) (by decide))) ?_)
  intro z v
  have eq := run z v
  obtain ⟨_,_,_,_,rfl⟩ := v
  exact eq

private theorem dispatchA2 (op : Opcode i s true c ip 0xa2 n j keep)
    (mode : Prefix.Mode s) (env : Walk.PlatformControls inst)
    (vm : s.VMX_Operation_Mode = .Outside_VMX_Operation) (v : Prefix.Variant i s z) :
    (decoder true ip c).run (afterFetches z n) = some
      (if c.lock_prefix_present then (.error Prefix.ud,afterFetches z j)
        else Instructions.Operations.CPUID.run (SystemOp.issued z j ip)) := by
  have md := mode.after v j
  change (Decode_Legacy_1 ip c).run (afterFetches z n) = _
  rw [decodeLegacy1_run_of_opcodeA2 _ _ ip c op.legacy.1.1.2.1 md (op.read z v),
      decodeLegacy1OpcodeA2_run_of_cpuid _ _ _ md (features env _),
      SystemOp.cpuid _ _ (SystemOp.outside vm v j)]
  rfl

namespace SystemOp

omit inst in
private theorem regsEq (v : Prefix.Variant i s z) : z.GPR = s.GPR := by
  obtain ⟨_,_,_,_,eq⟩ := v
  exact congrArg (·.GPR) eq

omit inst in
private theorem issuedFixed (v : Prefix.Variant i s z) (j : Nat) (ip : Addr) :
    fixedPart (issued z j ip) = fixedPart s := v.fixed j

omit inst in
private theorem sameFault {t : BusCpu} (eq : fixedPart t = fixedPart s) :
    faulting t = faulting s := by
  have info : t.PLATFORM_INFO = s.PLATFORM_INFO := congrArg (·.PLATFORM_INFO) eq
  have feat : t.FEATURE_ENABLES = s.FEATURE_ENABLES := congrArg (·.FEATURE_ENABLES) eq
  have ring : t.CPL = s.CPL := congrArg (·.CPL) eq
  have smm : t.«SMM::In_SMM» = s.«SMM::In_SMM» := congrArg (·.«SMM::In_SMM») eq
  unfold faulting
  rw [info,feat,ring,smm]

private theorem sameAnswer {t : BusCpu} (eq : fixedPart t = fixedPart s)
    (regs : t.GPR = s.GPR) (fault : faulting s = false) (r : Cpuid.Registers)
    (ans : cpuidResult inst.processor s (leaf s) (subleaf s) = .ok r) :
    Instructions.Operations.CPUID.run t =
      (.ok (),{t with GPR := PrepPci.answerRegs s.GPR (capped s (leaf s) r)}) := by
  have misc : t.IA32_MISC_ENABLE = s.IA32_MISC_ENABLE := congrArg (·.IA32_MISC_ENABLE) eq
  have eql : leaf t = leaf s := by
    unfold leaf limited
    rw [misc,regs]
  have eqc : capped t (leaf t) r = capped s (leaf s) r := by
    unfold capped
    rw [misc,eql]
  have query : cpuidResult inst.processor t (leaf t) (subleaf t) = .ok r := by
    rw [cpuidResult_of_sameControls (SameControls.of_fixedPart eq),eql]
    unfold subleaf
    rw [regs]
    exact ans
  refine (cpuidRead t ((sameFault eq).trans fault) r query).trans ?_
  rw [eqc,regs]

end SystemOp

theorem Opcode.cpuid (op : Opcode i s true c ip 0xa2 n j keep) (h : FullReady s)
    (mode : Prefix.Mode s) (env : Walk.PlatformControls inst)
    (vm : s.VMX_Operation_Mode = .Outside_VMX_Operation) (low : ip.toNat < 2^46) : PathReplay i s := by
  cases lock : c.lock_prefix_present with
  | true =>
    apply FullReplay.path
    apply op.ud h
    intro z v
    rw [dispatchA2 op mode env vm v,lock]
    rfl
  | false =>
    cases fault : SystemOp.faulting s with
    | true =>
      apply op.issuedGP h
      intro z v
      rw [dispatchA2 op mode env vm v,lock]
      exact congrArg some (SystemOp.cpuidFault (SystemOp.issued z j ip)
        ((SystemOp.sameFault (SystemOp.issuedFixed v j ip)).trans fault))
    | false =>
      obtain ⟨r,ans⟩ := SystemOp.answer env s
      refine systemRegs op h mode low
        (PrepPci.answerRegs s.GPR (SystemOp.capped s (SystemOp.leaf s) r)) ?_
      intro z v
      rw [dispatchA2 op mode env vm v,lock]
      exact congrArg some (SystemOp.sameAnswer (SystemOp.issuedFixed v j ip)
        (SystemOp.regsEq (z := z) v) fault r ans)

private theorem opcode31 (op : Opcode i s true c ip 0x31 n j keep)
    (mode : Prefix.Mode s) (v : Prefix.Variant i s z) :
    (decoder true ip c).run (afterFetches z n) =
      some ((Decode_Legacy_1_Opcode_31 ip c).run (afterFetches z j)) := by
  have rex := op.legacy.1.1.2.1
  change (Decode_Legacy_1 ip c).run (afterFetches z n) = _
  unfold Decode_Legacy_1
  rw [ite_eq_right (fun a => Bool.false_ne_true (rex.symm.trans a))]
  rw [partialSpecM_liftTotal_bind_run _ _ (op.read z v),
      partialSpecM_liftTotal_bind_run _ _ (mode.after v j)]
  rfl

private theorem dispatch31 (op : Opcode i s true c ip 0x31 n j keep)
    (mode : Prefix.Mode s) (vm : s.VMX_Operation_Mode = .Outside_VMX_Operation)
    (cr : s.CR4 = 0x620) {tick : Addr} (time : ReadsTime inst tick)
    (v : Prefix.Variant i s z) :
    (decoder true ip c).run (afterFetches z n) = some
      (if c.lock_prefix_present then (.error Prefix.ud,afterFetches z j)
        else (.ok (),{SystemOp.issued z j ip with GPR := ClockRead.stamp s.GPR tick})) := by
  have regs : (afterFetches z j).GPR = s.GPR := SystemOp.regsEq (z := z) v
  rw [opcode31 op mode v,SystemOp.rdtsc ip c (mode.after v j) op.legacy.1.1.2.1
    ((v.same j).cr4.trans cr) (SystemOp.outside vm v j) time, regs]
  rfl

theorem Opcode.rdtsc (op : Opcode i s true c ip 0x31 n j keep) (h : FullReady s)
    (mode : Prefix.Mode s) (vm : s.VMX_Operation_Mode = .Outside_VMX_Operation)
    (cr : s.CR4 = 0x620) {tick : Addr} (time : ReadsTime inst tick)
    (low : ip.toNat < 2^46) : PathReplay i s := by
  cases lock : c.lock_prefix_present with
  | true =>
    apply FullReplay.path
    apply op.ud h
    intro z v
    rw [dispatch31 op mode vm cr time v,lock]
    rfl
  | false =>
    apply systemRegs op h mode low (ClockRead.stamp s.GPR tick)
    intro z v
    rw [dispatch31 op mode vm cr time v,lock]
    rfl

end Kernel.Proofs.Direct.UserInstr
