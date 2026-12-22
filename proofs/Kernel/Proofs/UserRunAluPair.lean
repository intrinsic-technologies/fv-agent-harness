import Kernel.Proofs.UserRunAluLoad

namespace Kernel.Proofs.Direct.UserInstr.AluSource
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open AluImm (Kind)
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000
set_option pp.structureInstances false

def regIndex (c : Instruction_Context) (r : BitVec 3) := gprNumber c.rex_r4 c.rex_r3 r
def rmIndex (c : Instruction_Context) (r : BitVec 3) := gprNumber c.rex_b4 c.rex_b3 r

def rr (f : Registers) (kind : Kind) (rev : Bool) (a : Addr) (c : Instruction_Context)
    (reg rm : BitVec 3) : Prefix.SM Unit :=
  let r := regIndex c reg
  let q := rmIndex c rm
  let commit := fun u v => do
    if c.lock_prefix_present then
      liftM Report_Invalid_Opcode
    modify ({ · with Next_IP := a })
    finish f kind rev r u v
  if rev then do
    let v ← f.read q
    let u ← f.read r
    commit u v
  else do
    let u ← f.read r
    let v ← f.read q
    commit u v

variable {f : Registers} {z s t : BusCpu} {c : Instruction_Context} {ip : Addr}

theorem rrRun (h : Valid f) (kind : Kind) (rev : Bool) (reg rm : BitVec 3)
    (m : In64BitMode z) (same : z.GPR = s.GPR) :
    (rr f kind rev ip c reg rm).run z =
      if c.lock_prefix_present then (.error Prefix.ud,z)
      else (finish f kind rev (regIndex c reg) ((f.operand (regIndex c reg)).read s)
        ((f.operand (rmIndex c rm)).read s)).run {z with Next_IP := ip} := by
  have read (r : BitVec 5) : (f.read r).run z = (.ok ((f.operand r).read s),z) := by
    rw [h.read z r m,h.same r same]
  unfold rr
  cases rev
  · simp only [Bool.false_eq_true,↓reduceIte]
    spec_bind_with (read (regIndex c reg))
    spec_bind_with (read (rmIndex c rm))
    cases c.lock_prefix_present <;> rfl
  · simp only [↓reduceIte]
    spec_bind_with (read (rmIndex c rm))
    spec_bind_with (read (regIndex c reg))
    cases c.lock_prefix_present <;> rfl

variable [inst : Bindings] {i : Fin 16} {x : BitVec 8} {n j : Nat} {keep : Bool}

def mem (f : Registers) (kind : Kind) (rev : Bool) (a : Addr) (c : Instruction_Context)
    (md : BitVec 2) (reg rm : BitVec 3) : Prefix.SM Unit := do
  let (off,seg,next,rip,_) ← Effective_Address c.address_size c md rm 1 a
  let u ← f.read (regIndex c reg)
  let addr ← Handle_RIP_Relative_Address c.address_size rip off next
  if c.lock_prefix_present then
    liftM Report_Invalid_Opcode
  load f kind rev (regIndex c reg) u seg addr next

theorem memRun (h : Valid f) (kind : Kind) (rev : Bool) (md : BitVec 2) (reg rm : BitVec 3)
    (m : In64BitMode t) (same : t.GPR = s.GPR)
    {off next addr : Addr} {seg : Segment} {rip rsp : Bool}
    (ea : (Effective_Address c.address_size c md rm 1 ip).run z =
      (.ok (off,seg,next,rip,rsp),t))
    (rel : Handle_RIP_Relative_Address c.address_size rip off next = .ok addr) :
    (mem f kind rev ip c md reg rm).run z =
      if c.lock_prefix_present then (.error Prefix.ud,t)
      else (load f kind rev (regIndex c reg) ((f.operand (regIndex c reg)).read s)
        seg addr next).run t := by
  unfold mem
  spec_bind_with ea
  spec_bind_with (h.read t (regIndex c reg) m)
  spec_bind_with (liftM_run_of_ok rel t)
  rw [h.same (regIndex c reg) same]
  cases c.lock_prefix_present <;> rfl

def body (f : Registers) (kind : Kind) (rev : Bool) (ip : Addr) (c : Instruction_Context)
    (b : BitVec 8) : Prefix.SM Unit :=
  if b.extractLsb' 6 2 = 3 then
    rr f kind rev (BitVec.add ip 2#64) c (b.extractLsb' 3 3) (b.extractLsb' 0 3)
  else
    mem f kind rev (BitVec.add ip 2#64) c (b.extractLsb' 6 2) (b.extractLsb' 3 3) (b.extractLsb' 0 3)

theorem replay (op : Opcode i s false c ip x n j keep) (d : DecoderState inst i s)
    (extra : OperandState s) (h : Valid f) (kind : Kind) (rev : Bool) (k : Nat) (b : BitVec 8)
    (form : op.RunsForm k (body f kind rev ip c b)) : PathReplay i s := by
  let md := b.extractLsb' 6 2
  let reg := b.extractLsb' 3 3
  let rm := b.extractLsb' 0 3
  let a := BitVec.add ip 2#64
  let r := regIndex c reg
  let u := (f.operand r).read s
  unfold body at form
  split at form
  · cases lock : c.lock_prefix_present
    · refine completed op d h kind rev r u ((f.operand (rmIndex c rm)).read s) a
        (.next (op.low d) (k := 2) (by decide)) (afterFetches s k).oracle [] ?_
      intro z v
      rw [form z v,rrRun h kind rev reg rm (d.mode.after v k) (v.gpr k),lock]
      obtain ⟨_,_,_,_,rfl⟩ := v
      rfl
    · refine op.locked d k ?_
      intro z v
      rw [form z v,rrRun h kind rev reg rm (d.mode.after v k) (v.gpr k),lock]
      rfl
  · rename_i hm
    obtain ⟨out,l,fault,ok,run⟩ := d.address op.legacy k a md rm 1 hm
    cases out with
    | error err =>
      refine op.fetchError d l (fault err rfl) ?_
      intro z v
      rw [form z v]
      unfold mem
      exact congrArg some (specM_bind_run_error _ _ (run z v))
    | ok args =>
      obtain ⟨off,seg,next,rip,rsp⟩ := args
      obtain ⟨which,adv⟩ := ok off seg next rip rsp rfl
      obtain ⟨p,rel⟩ := op.legacy.relative rip off next
      cases lock : c.lock_prefix_present
      · refine memory op d extra h kind rev r u seg which p next
          (.afterModRM (op.low d) adv) l ?_
        intro z v
        rw [form z v,memRun h kind rev md reg rm (d.mode.after v l) (v.gpr l) (run z v) rel,lock]
        rfl
      · refine op.locked d l ?_
        intro z v
        rw [form z v,memRun h kind rev md reg rm (d.mode.after v l) (v.gpr l) (run z v) rel,lock]
        rfl

end Kernel.Proofs.Direct.UserInstr.AluSource
