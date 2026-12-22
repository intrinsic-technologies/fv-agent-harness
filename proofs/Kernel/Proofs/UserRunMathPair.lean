import Kernel.Proofs.UserRunMathLoad
import Kernel.Proofs.UserInstrHint

namespace Kernel.Proofs.Direct.UserInstr.Multiply
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000
set_option pp.structureInstances false

inductive PairOp where
  | forward
  | reverse
  | count
  | product

def PairOp.kind : PairOp → Kind
  | .forward => .forward
  | .reverse => .reverse
  | .count => .count
  | .product => .product

def dst (c : Instruction_Context) (reg : BitVec 3) := gprNumber c.rex_r4 c.rex_r3 reg
def src (c : Instruction_Context) (rm : BitVec 3) := gprNumber c.rex_b4 c.rex_b3 rm

def operand (z : BusCpu) (c : Instruction_Context) (r : BitVec 5) :=
  z.GPR[gprIndex r].setWidth c.operand_size.toNat

variable [inst : Bindings] {i : Fin 16} {s z t : BusCpu} {n j : Nat} {ip : Addr}
  {c : Instruction_Context} {keep : Bool} {byte : BitVec 8}

def PairOp.enabled (h : PairOp) (s : BusCpu) : Prop :=
  h = .count → Prelude.ReportsCPUFeature inst.processor s CPUID_LZCNT_Encoding true

theorem PairOp.transfer {h : PairOp} (on : h.enabled s) (v : Prefix.Variant i s z) (k : Nat) :
    h.enabled (afterFetches z k) :=
  fun eq => reportsCPUFeature_of_sameControls (v.same k) (on eq)

def PairOp.rr (h : PairOp) (a : Addr) (c : Instruction_Context) (reg rm : BitVec 3) :
    Prefix.SM Unit :=
  match h with
  | .forward => Instructions.BSF_GPRv_GPRv_0 a c reg rm
  | .reverse => Instructions.BSR_GPRv_GPRv_0 a c reg rm
  | .count => Instructions.LZCNT_GPRv_GPRv a c reg rm
  | .product => Instructions.IMUL_GPRv_GPRv a c reg rm

def PairOp.rm (h : PairOp) (a : Addr) (c : Instruction_Context) (md : BitVec 2)
    (reg rm : BitVec 3) : Prefix.SM Unit :=
  match h with
  | .forward => Instructions.BSF_GPRv_MEMv_0 a c md reg rm
  | .reverse => Instructions.BSR_GPRv_MEMv_0 a c md reg rm
  | .count => Instructions.LZCNT_GPRv_MEMv a c md reg rm
  | .product => Instructions.IMUL_GPRv_MEMv a c md reg rm

theorem PairOp.regRun (h : PairOp) (a : Addr) (reg rm : BitVec 3)
    (width : c.operand_size = 16 ∨ c.operand_size = 32 ∨ c.operand_size = 64)
    (m : In64BitMode z) (on : h.enabled z) :
    (h.rr a c reg rm).run z =
      if c.lock_prefix_present then (.error Prefix.ud,z)
      else (finish h.kind c.operand_size (dst c reg) (operand z c (src c rm))
        (operand z c (dst c reg))).run {z with Next_IP := a} := by
  have rd (r : BitVec 5) := readGPR_run z r c.operand_size (by omega) (by omega) m
  cases h
  · simp only [PairOp.rr,Instructions.BSF_GPRv_GPRv_0,concatBits_gprNumber]
    spec_bind_with (rd (src c rm))
    cases c.lock_prefix_present <;> rfl
  · simp only [PairOp.rr,Instructions.BSR_GPRv_GPRv_0,concatBits_gprNumber]
    spec_bind_with (rd (src c rm))
    cases c.lock_prefix_present <;> rfl
  · simp only [PairOp.rr,Instructions.LZCNT_GPRv_GPRv,concatBits_gprNumber]
    spec_bind_with (rd (src c rm))
    spec_bind_with (readCPUIDFeature_run (on rfl))
    cases c.lock_prefix_present <;> rfl
  · simp only [PairOp.rr,Instructions.IMUL_GPRv_GPRv,concatBits_gprNumber]
    spec_bind_with (rd (dst c reg))
    spec_bind_with (rd (src c rm))
    cases c.lock_prefix_present <;> rfl

theorem PairOp.badAddress (h : PairOp) (md : BitVec 2) (reg rm : BitVec 3) {err : Prefix.Error}
    (bad : (Effective_Address c.address_size c md rm 1 ip).run z = (.error err,t)) :
    (h.rm ip c md reg rm).run z = (.error err,t) := by
  cases h <;> simp only [PairOp.rm]
  · unfold Instructions.BSF_GPRv_MEMv_0
    exact specM_bind_run_error _ _ bad
  · unfold Instructions.BSR_GPRv_MEMv_0
    exact specM_bind_run_error _ _ bad
  · unfold Instructions.LZCNT_GPRv_MEMv
    exact specM_bind_run_error _ _ bad
  · unfold Instructions.IMUL_GPRv_MEMv
    exact specM_bind_run_error _ _ bad

theorem PairOp.memRun (h : PairOp) (md : BitVec 2) (reg rm : BitVec 3)
    (width : c.operand_size = 16 ∨ c.operand_size = 32 ∨ c.operand_size = 64)
    (m : In64BitMode t) (on : h.enabled t)
    {off next addr : Addr} {seg : Segment} {rip rsp : Bool}
    (ea : (Effective_Address c.address_size c md rm 1 ip).run z =
      (.ok (off,seg,next,rip,rsp),t))
    (rel : Handle_RIP_Relative_Address c.address_size rip off next = .ok addr) :
    (h.rm ip c md reg rm).run z =
      if c.lock_prefix_present then (.error Prefix.ud,t)
      else (loaded h.kind c.operand_size (dst c reg) (operand t c (dst c reg))
        seg addr next).run t := by
  cases h
  · simp only [PairOp.rm,Instructions.BSF_GPRv_MEMv_0,concatBits_gprNumber]
    spec_bind_with ea
    spec_bind_with (liftM_run_of_ok rel t)
    cases c.lock_prefix_present <;> rfl
  · simp only [PairOp.rm,Instructions.BSR_GPRv_MEMv_0,concatBits_gprNumber]
    spec_bind_with ea
    spec_bind_with (liftM_run_of_ok rel t)
    cases c.lock_prefix_present <;> rfl
  · simp only [PairOp.rm,Instructions.LZCNT_GPRv_MEMv,concatBits_gprNumber]
    spec_bind_with ea
    spec_bind_with (liftM_run_of_ok rel t)
    spec_bind_with (readCPUIDFeature_run (on rfl))
    cases c.lock_prefix_present <;> rfl
  · simp only [PairOp.rm,Instructions.IMUL_GPRv_MEMv,concatBits_gprNumber]
    spec_bind_with ea
    spec_bind_with (readGPR_run t (dst c reg) c.operand_size (by omega) (by omega) m)
    spec_bind_with (liftM_run_of_ok rel t)
    cases c.lock_prefix_present <;> rfl

def PairOp.body (h : PairOp) (ip : Addr) (c : Instruction_Context) (b : BitVec 8) :
    Prefix.SM Unit :=
  if b.extractLsb' 6 2 = 3 then
    h.rr (BitVec.add ip 2#64) c (b.extractLsb' 3 3) (b.extractLsb' 0 3)
  else
    h.rm (BitVec.add ip 2#64) c (b.extractLsb' 6 2) (b.extractLsb' 3 3) (b.extractLsb' 0 3)

theorem PairOp.replay (h : PairOp) (op : Opcode i s true c ip byte n j keep)
    (d : DecoderState inst i s) (extra : OperandState s) (on : h.enabled s)
    (b : BitVec 8) (k : Nat) (form : op.RunsForm k (h.body ip c b)) : PathReplay i s := by
  let md := b.extractLsb' 6 2
  let r := b.extractLsb' 3 3
  let rm := b.extractLsb' 0 3
  let a := BitVec.add ip 2#64
  let y := operand s c (dst c r)
  unfold PairOp.body at form
  split at form
  · cases lock : c.lock_prefix_present
    · refine register op d h.kind (dst c r) (operand s c (src c rm)) y a
        (.next (op.low d) (k := 2) (by decide)) k ?_
      intro z v
      rw [form z v,h.regRun a r rm op.legacy.operand (d.mode.after v k) (PairOp.transfer on v k),lock]
      obtain ⟨_,_,_,_,rfl⟩ := v
      rfl
    · refine op.locked d k ?_
      intro z v
      rw [form z v,h.regRun a r rm op.legacy.operand (d.mode.after v k) (PairOp.transfer on v k),lock]
      rfl
  · rename_i hm
    obtain ⟨out,l,f,ok,run⟩ := d.address op.legacy k a md rm 1 hm
    cases out with
    | error err =>
      refine op.fetchError d l (f err rfl) ?_
      intro z v
      exact (form z v).trans (congrArg some (h.badAddress md r rm (run z v)))
    | ok addr =>
      obtain ⟨off,seg,next,rip,rsp⟩ := addr
      obtain ⟨which,adv⟩ := ok off seg next rip rsp rfl
      obtain ⟨p,rel⟩ := op.legacy.relative rip off next
      cases lock : c.lock_prefix_present
      · refine memory op d extra h.kind (dst c r) y seg which p next
          (.afterModRM (op.low d) adv) l ?_
        intro z v
        rw [form z v,h.memRun md r rm op.legacy.operand (d.mode.after v l) (PairOp.transfer on v l)
          (run z v) rel,lock]
        obtain ⟨_,_,_,_,rfl⟩ := v
        rfl
      · refine op.locked d l ?_
        intro z v
        rw [form z v,h.memRun md r rm op.legacy.operand (d.mode.after v l) (PairOp.transfer on v l)
          (run z v) rel,lock]
        rfl

end Kernel.Proofs.Direct.UserInstr.Multiply
