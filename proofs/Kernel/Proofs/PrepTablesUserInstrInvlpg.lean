import Kernel.Proofs.PrepTablesUserInstrWord

namespace Kernel.Proofs.Direct.UserInstr.TableCase
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open scoped X86.Machine.Hardware X86.Runtime.Syntax
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000
set_option pp.structureInstances false

variable {i : Fin 16} {s : BusCpu} {c : Instruction_Context} {ip : Addr}
  {m : BitVec 8} {n j k : Nat} {keep : Bool}

variable [inst : Bindings]

def invalidate (c : Instruction_Context) (mod : BitVec 2) (seg : Segment) (a next : Addr) :
    Walk.Action Unit := do
  if (c.lock_prefix_present or mod == 0b11) then
    liftM (Report_Invalid_Opcode)
  modify ({ · with Next_IP := next })
  Instructions.Operations.INVLPG seg a

theorem invalidateFault (s : BusCpu) (user : s.CPL = 3)
    {mod : BitVec 2} (hm : mod ≠ 3#2) (seg : Segment) (a next : Addr)
    (lock : c.lock_prefix_present = false) :
    (invalidate c mod seg a next).run s = (.error gp0,{s with Next_IP := next}) := by
  have clear : (c.lock_prefix_present or mod == 0b11) = false := by
    rw [lock,show (mod == 0b11) = false by exact beq_eq_false_iff_ne.mpr hm]
    rfl
  unfold invalidate
  rw [clear]
  spec_bind_rfl
  unfold Instructions.Operations.INVLPG
  spec_bind_with (get_run {s with Next_IP := next})
  simp only [user]
  rfl

theorem invalidateLocked (s : BusCpu) (mod : BitVec 2) (seg : Segment) (a next : Addr)
    (lock : c.lock_prefix_present = true) :
    (invalidate c mod seg a next).run s = (.error Prefix.ud,s) := by
  have clear : (c.lock_prefix_present or mod == 0b11) = true := by
    rw [lock]
    cases (mod == 0b11) <;> rfl
  rw [invalidate,clear]
  rfl

omit inst in
theorem invlpgSelect (c : Instruction_Context) (hm : m.extractLsb' 6 2 ≠ 3#2)
    (hr : m.extractLsb' 3 3 = 7) : Select_Legacy_1_Opcode_01 c true m = .ok 10 := by
  simp [Select_Legacy_1_Opcode_01,x86_runtime,pure,Except.pure,hm,hr,HAnd.hAnd,AndOp.and,strictAnd]

theorem invlpgAction (ip : Addr) (c : Instruction_Context) (m : BitVec 8) :
    Instructions.INVLPG_MEMb (BitVec.add ip 2#64) c (m.extractLsb' 6 2) (m.extractLsb' 0 3) =
      addrForm ip c m (invalidate c (m.extractLsb' 6 2)) := by
  unfold Instructions.INVLPG_MEMb addrForm
  refine congrArg (fun f => (Effective_Address c.address_size c
    (m.extractLsb' 6 2) (m.extractLsb' 0 3) 1 (BitVec.add ip 2#64) >>= f : Walk.Action Unit)) ?_
  funext ⟨off,seg,next,rip,rsp⟩
  refine congrArg (fun f => ((liftM (Handle_RIP_Relative_Address c.address_size rip off next) :
    Walk.Action Addr) >>= f : Walk.Action Unit)) ?_
  funext a
  unfold invalidate
  rfl

theorem invlpgDecode {t : BusCpu} (pick : Select_Legacy_1_Opcode_01 c true m = .ok 10)
    (read : (Mem_Fetch (BitVec.add ip 1#64) 8).run s = (.ok m,t))
    (mode : In64BitMode t) (hf : DecoderFeatures t) :
    (Decode_Legacy_1_Opcode_01 ip c).run s =
      (Instructions.INVLPG_MEMb (BitVec.add ip 2#64) c (m.extractLsb' 6 2)
        (m.extractLsb' 0 3)).run t := by
  unfold Decode_Legacy_1_Opcode_01
  decode_modrm_form s t ip read mode hf pick

theorem invlpgForm (h : TableCase i s .group7 c ip m n j k keep) (d : DecoderState inst i s)
    (hm : m.extractLsb' 6 2 ≠ 3#2) (hr : m.extractLsb' 3 3 = 7) :
    h.Route k (addrForm ip c m (invalidate c (m.extractLsb' 6 2))) := by
  intro z v
  rw [h.dispatch d.mode v]
  apply congrArg some
  simp only [TableOp.body]
  rw [invlpgDecode (invlpgSelect c hm hr) (h.read z v) (d.mode.after v k)
    (features d.hardware.machine.env _),invlpgAction ip c m]

theorem invlpg (h : TableCase i s .group7 c ip m n j k keep) (d : DecoderState inst i s)
    (extra : OperandState s) (hm : m.extractLsb' 6 2 ≠ 3#2) (hr : m.extractLsb' 3 3 = 7) :
    FullReplay i s := by
  rcases h.address d extra hm _ (h.invlpgForm d hm hr) with done|⟨seg,a,next,_,l,_,_,form⟩
  · exact done
  cases lock : c.lock_prefix_present with
  | true =>
    refine h.invalid d l ?_
    intro z v
    rw [form z v,invalidateLocked _ _ _ _ _ lock]
  | false =>
    refine h.op.memoryException d (Regs.linear s next s.RFLAGS) (.refl _)
      (Selector.effects s l false false) (Selector.confined i _ _ _ _)
      ⟨GP_Exception,0,0⟩ (show UserFault.Hardware GP_Exception by unfold UserFault.Hardware; decide)
      (show GP_Exception ≠ 1 by decide) ?_
    intro z v
    rw [form z v,invalidateFault _ (controls d v l).user hm seg a next lock,
      Selector.effects_next v l false false next]
    rfl

end Kernel.Proofs.Direct.UserInstr.TableCase
