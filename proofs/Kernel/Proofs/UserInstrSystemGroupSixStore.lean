import Kernel.Proofs.UserInstrSystemGroupSix
import Kernel.Proofs.UserAccessMoveReg
import Kernel.Proofs.UserAccessWrite

namespace Kernel.Proofs.Direct.UserInstr
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Statement
open scoped X86.Machine.Hardware X86.Runtime.Syntax
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

variable [inst : Bindings] {i : Fin 16} {s : BusCpu} {c : Instruction_Context}
  {ip : Addr} {x : BitVec 8} {n j : Nat} {keep : Bool}

theorem Opcode.sldtMemory (op : Opcode i s true c ip x n j keep) (d : DecoderState inst i s)
    (extra : OperandState s) (gap : WordAt s.external.ram 0x1200018 0x00cf13000000ffff) (k : Nat)
    (md : BitVec 2) (rm : BitVec 3) (hm : md ≠ 3)
    (form : op.RunsForm k (Instructions.SLDT_MEMw (BitVec.add ip 2#64) c md rm)) : PathReplay i s := by
  have src : Selector.Source inst i s := ⟨d.hardware,d.ldtr,gap⟩
  have here (z : BusCpu) (v : Prefix.Variant i s z) (m : Nat) :
      Selector.Source inst i (afterFetches z m) :=
    (src.variant v).transfer rfl rfl
  have vm (z : BusCpu) (v : Prefix.Variant i s z) (m : Nat) :
      (afterFetches z m).VMX_Operation_Mode = .Outside_VMX_Operation := by
    obtain ⟨_,_,_,_,rfl⟩ := v
    exact d.vm
  obtain ⟨out,l,fault,ok,run⟩ := d.address op.legacy k (BitVec.add ip 2#64) md rm 1 hm
  cases out with
  | error err =>
    refine op.fetchError d l (fault err rfl) ?_
    intro z v
    rw [form z v]
    unfold Instructions.SLDT_MEMw
    exact congrArg some (specM_bind_run_error _ _ (run z v))
  | ok args =>
    obtain ⟨off,seg,next,rip,rsp⟩ := args
    obtain ⟨which,adv⟩ := ok off seg next rip rsp rfl
    obtain ⟨p,rel⟩ := op.legacy.relative rip off next
    have can : Canonical next := .afterModRM (op.low d) adv
    have value (z : BusCpu) (v : Prefix.Variant i s z) :
        (Instructions.Operations.SLDT 16 : Prefix.SM (Runtime.Bits 16)).run
            {afterFetches z l with Next_IP := next} =
          (.ok (sldtSpec 16 (mkNullSeg false).selector),{afterFetches z l with Next_IP := next}) := by
      refine (sldt_operation _ 16 (by decide)).trans ?_
      have e : ({afterFetches z l with Next_IP := next} : BusCpu).LDTR = mkNullSeg false := (here z v l).ldtr
      rw [e]
    cases lock : c.lock_prefix_present
    · obtain ⟨_,hs⟩ := extra.segment d op.legacy which p
      have acc : UserAccess.AccessState inst i {afterFetches s l with Next_IP := next} :=
        ((UserAccess.moveAccess d).after l).next next
      have w16 : UserAccess.Width 16 := by unfold UserAccess.Width; omega
      rcases UserAccess.write acc.hardware acc.holes acc.backed hs w16 (sldtSpec 16 (mkNullSeg false).selector)
          .Normal_Alignment false false .Memory_Type_Unknown false with ⟨e,err,fail⟩ | ⟨ops,hc,okw⟩
      · refine (op.memoryFault d (Regs.linear s next s.RFLAGS) (.refl _)
          ⟨(afterFetches {afterFetches s l with Next_IP := next} 1).oracle,[],[]⟩
          (by intro p hp; cases hp) err ?_).path
        intro z v
        rw [form z v]
        apply congrArg some
        unfold Instructions.SLDT_MEMw
        spec_bind_with (run z v)
        spec_bind_with (liftM_run_of_ok rel _)
        rw [lock]
        spec_run_until [Current_Mode => Selector.mode (here z v l).hw,
          MonadState.get => Six.getFix (vm z v l) (here z v l).hw.cpl,
          CR4.UMIP => Six.umip (here z v l).hw.machine.cr4,
          Instructions.Operations.SLDT => value z v]
        refine (fail _ (UserAccess.variantNext (UserAccess.variantAfter v l) next)).trans ?_
        obtain ⟨_,_,_,_,rfl⟩ := v
        rfl
      · refine (op.memory d (Regs.linear s next s.RFLAGS) (.refl _)
          ⟨(UserAccess.afterStore {afterFetches s l with Next_IP := next} ops).oracle,["store"],ops⟩ hc
          (.straight rfl can) ?_).path
        intro z v
        rw [form z v]
        apply congrArg some
        unfold Instructions.SLDT_MEMw
        spec_bind_with (run z v)
        spec_bind_with (liftM_run_of_ok rel _)
        rw [lock]
        spec_run_until [Current_Mode => Selector.mode (here z v l).hw,
          MonadState.get => Six.getFix (vm z v l) (here z v l).hw.cpl,
          CR4.UMIP => Six.umip (here z v l).hw.machine.cr4,
          Instructions.Operations.SLDT => value z v]
        refine (okw _ (UserAccess.variantNext (UserAccess.variantAfter v l) next)).trans ?_
        obtain ⟨_,_,_,_,rfl⟩ := v
        rfl
    · refine op.locked d l ?_
      intro z v
      rw [form z v]
      apply congrArg some
      unfold Instructions.SLDT_MEMw
      spec_bind_with (run z v)
      spec_bind_with (liftM_run_of_ok rel _)
      rw [lock]
      rfl

theorem Opcode.strMemory (op : Opcode i s true c ip x n j keep) (d : DecoderState inst i s)
    (extra : OperandState s) (gap : WordAt s.external.ram 0x1200018 0x00cf13000000ffff) (k : Nat)
    (md : BitVec 2) (rm : BitVec 3) (hm : md ≠ 3)
    (form : op.RunsForm k (Instructions.STR_MEMw (BitVec.add ip 2#64) c md rm)) : PathReplay i s := by
  have src : Selector.Source inst i s := ⟨d.hardware,d.ldtr,gap⟩
  have here (z : BusCpu) (v : Prefix.Variant i s z) (m : Nat) :
      Selector.Source inst i (afterFetches z m) :=
    (src.variant v).transfer rfl rfl
  have vm (z : BusCpu) (v : Prefix.Variant i s z) (m : Nat) :
      (afterFetches z m).VMX_Operation_Mode = .Outside_VMX_Operation := by
    obtain ⟨_,_,_,_,rfl⟩ := v
    exact d.vm
  obtain ⟨out,l,fault,ok,run⟩ := d.address op.legacy k (BitVec.add ip 2#64) md rm 1 hm
  cases out with
  | error err =>
    refine op.fetchError d l (fault err rfl) ?_
    intro z v
    rw [form z v]
    unfold Instructions.STR_MEMw
    exact congrArg some (specM_bind_run_error _ _ (run z v))
  | ok args =>
    obtain ⟨off,seg,next,rip,rsp⟩ := args
    obtain ⟨which,adv⟩ := ok off seg next rip rsp rfl
    obtain ⟨p,rel⟩ := op.legacy.relative rip off next
    have can : Canonical next := .afterModRM (op.low d) adv
    have value (z : BusCpu) (v : Prefix.Variant i s z) :
        (Instructions.Operations.STR 16 : Prefix.SM (Runtime.Bits 16)).run
            {afterFetches z l with Next_IP := next} =
          (.ok (strSpec 16 DescriptorRead.ktr.selector),{afterFetches z l with Next_IP := next}) := by
      refine (str_operation _ 16 (by decide)).trans ?_
      have e : ({afterFetches z l with Next_IP := next} : BusCpu).TR = DescriptorRead.ktr := (here z v l).hw.tables.tr
      rw [e]
    cases lock : c.lock_prefix_present
    · obtain ⟨_,hs⟩ := extra.segment d op.legacy which p
      have acc : UserAccess.AccessState inst i {afterFetches s l with Next_IP := next} :=
        ((UserAccess.moveAccess d).after l).next next
      have w16 : UserAccess.Width 16 := by unfold UserAccess.Width; omega
      rcases UserAccess.write acc.hardware acc.holes acc.backed hs w16 (strSpec 16 DescriptorRead.ktr.selector)
          .Normal_Alignment false false .Memory_Type_Unknown false with ⟨e,err,fail⟩ | ⟨ops,hc,okw⟩
      · refine (op.memoryFault d (Regs.linear s next s.RFLAGS) (.refl _)
          ⟨(afterFetches {afterFetches s l with Next_IP := next} 1).oracle,[],[]⟩
          (by intro p hp; cases hp) err ?_).path
        intro z v
        rw [form z v]
        apply congrArg some
        unfold Instructions.STR_MEMw
        spec_bind_with (run z v)
        spec_bind_with (liftM_run_of_ok rel _)
        spec_run_until [Check_STR => Six.checkSTR lock (Selector.mode (here z v l).hw) (vm z v l)
            (here z v l).hw.cpl (here z v l).hw.machine.cr4,
          Instructions.Operations.STR => value z v]
        refine (fail _ (UserAccess.variantNext (UserAccess.variantAfter v l) next)).trans ?_
        obtain ⟨_,_,_,_,rfl⟩ := v
        rfl
      · refine (op.memory d (Regs.linear s next s.RFLAGS) (.refl _)
          ⟨(UserAccess.afterStore {afterFetches s l with Next_IP := next} ops).oracle,["store"],ops⟩ hc
          (.straight rfl can) ?_).path
        intro z v
        rw [form z v]
        apply congrArg some
        unfold Instructions.STR_MEMw
        spec_bind_with (run z v)
        spec_bind_with (liftM_run_of_ok rel _)
        spec_run_until [Check_STR => Six.checkSTR lock (Selector.mode (here z v l).hw) (vm z v l)
            (here z v l).hw.cpl (here z v l).hw.machine.cr4,
          Instructions.Operations.STR => value z v]
        refine (okw _ (UserAccess.variantNext (UserAccess.variantAfter v l) next)).trans ?_
        obtain ⟨_,_,_,_,rfl⟩ := v
        rfl
    · refine op.locked d l ?_
      intro z v
      rw [form z v]
      apply congrArg some
      unfold Instructions.STR_MEMw
      spec_bind_with (run z v)
      spec_bind_with (liftM_run_of_ok rel _)
      exact specM_bind_run_error _ _ (Six.checkSTRLocked lock)

end Kernel.Proofs.Direct.UserInstr
