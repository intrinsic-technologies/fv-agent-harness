import Kernel.Proofs.UserInstrFarReturnsIretAccept
import Kernel.Proofs.UserInstrFarReturnsIretDone
import Kernel.Proofs.UserInstrFarReturnsIretEntry

namespace Kernel.Proofs.Direct.UserInstr.Iret
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Statement
open scoped X86.Machine.Hardware X86.Runtime.Syntax
open Branch GroupFive UserAccess
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {i : Fin 16} {s z : BusCpu}

theorem flagsOf (v : Prefix.Variant i s z) : z.RFLAGS = s.RFLAGS := by
  obtain ⟨_,_,_,_,rfl⟩ := v
  rfl

theorem csOf (v : Prefix.Variant i s z) : z.CS = s.CS := by
  obtain ⟨_,_,_,_,rfl⟩ := v
  rfl

theorem vmOf (v : Prefix.Variant i s z) : z.VMX_Operation_Mode = s.VMX_Operation_Mode := by
  obtain ⟨_,_,_,_,rfl⟩ := v
  rfl

theorem failAt (bb : Before) (v : Prefix.Variant i s z) :
    afterFetches (unblock (bb.start z)) 1 =
      unblock ((bb.stay s).apply ((bb.fault 464).apply z)) :=
  congrArg unblock (bb.missed v 464)

theorem stillAt (bb : Before) (v : Prefix.Variant i s z) :
    unblock (bb.start z) = unblock ((bb.stay s).apply ((untouchedOf bb).apply z)) :=
  congrArg unblock (stillOf bb v)

theorem shiftAt (bb : Before) (r : Bool) (v : Prefix.Variant i s z) :
    Selector.shift r (unblock (bb.start z)) =
      unblock (((descBefore bb r).stay s).apply ((untouchedOf (descBefore bb r)).apply z)) := by
  have h := stillOf (descBefore bb r) v
  rw [← descStart bb r z] at h
  cases r <;> exact congrArg unblock h

theorem gpFault (k : BitVec 32) : UserAccess.DataFault (Selector.fault k) :=
  ⟨⟨GP_Exception,0,k⟩,rfl,.inl rfl⟩

variable [inst : Bindings] {c : Instruction_Context} {ip : Addr} {n j : Nat} {keep : Bool}

theorem srcAt (d : DecoderState inst i s) (gap : WordAt s.external.ram 0x1200018 0x00cf13000000ffff)
    (bb : Before) (v : Prefix.Variant i s z) : Selector.Source inst i (unblock (bb.start z)) :=
  unblock.source (((show Selector.Source inst i s from ⟨d.hardware,d.ldtr,gap⟩).variant v).transfer
    rfl rfl)

theorem stackAt (d : DecoderState inst i s) (bb : Before) (v : Prefix.Variant i s z) :
    (unblock (bb.start z)).SS.is_stack = some true :=
  (congrArg Segment.is_stack (stackView (bb.variant v)).1).trans d.ready.fields.stack

theorem tailReplay (op : Opcode i s false c ip 0xcf n j keep) (d : DecoderState inst i s)
    (extra : OperandState s) (gap : WordAt s.external.ram 0x1200018 0x00cf13000000ffff)
    (b3 : Before) {w : Nat} (width : w = 16 ∨ w = 32 ∨ w = 64) (rip flags a : Addr)
    (run : ∀ z, Prefix.Variant i s z → (decoder false ip c).run (afterFetches z n) =
      some ((Iret_Protected_Or_IA32e_Mode (w : Int) 0x2b rip flags a).run (unblock (b3.start z))))
    (load : ∀ z, Prefix.Variant i s z →
      (Load_Segment_Descriptor 0x2b (unblock (b3.start z)).CS false).run (unblock (b3.start z)) =
        (.ok RunNmi.ucs,DescriptorRead.afterLinear (unblock (b3.start z)))) :
    FullReplay i s := by
  have width' : (w : Int) = 16 ∨ (w : Int) = 32 ∨ (w : Int) = 64 := by omega
  have o := ordered d
  have code : s.SS.is_code.isSome := by rw [extra.stackCode]; rfl
  have data : s.SS.is_64bit_mode_data_segment.isSome := by rw [extra.flatStack]; rfl
  have stack : s.SS.is_stack = some true := d.ready.fields.stack
  let bt := descBefore b3 true
  have a4 := unblock.access (bt.access d)
  rcases UserAccess.pop a4.hardware a4.holes a4.backed stack code data a (n := w) (stride := w)
      width width with ⟨e,err,fail⟩ | ⟨rv,ok1⟩
  · have err' := err
    obtain ⟨rf,rfl,-⟩ := err'
    refine Opcode.unblockFault op d (bt.stay s) (.refl _) (bt.fault 464) (fun _ h => by cases h)
      err ?_
    intro z v
    have vt := unblock.variant (bt.variant v)
    have f : (Pop_Stack (unblock (bt.start z)).SS a w w).run (unblock (bt.start z)) =
        (.error (.raised (.Exception_Info rf)),afterFetches (unblock (bt.start z)) 1) := by
      rw [(stackView vt).1]
      exact fail _ vt
    have hwt := (srcAt (z := z) d gap bt v).hw
    have tail := pair_error o hwt (stackAt (z := z) d bt v)
      (show UserState.Hardware inst i (afterFetches (unblock (bt.start z)) 1) from
        hwt.transfer rfl (Frame.refl _))
      (stackAt (z := z) d bt v) rfl a width' rip rf (tailRead_fail1 width' f)
    refine (run z v).trans (congrArg some ?_)
    exact (acceptPair (srcAt (z := z) d gap b3 v).hw width' (load z v) tail).trans
      (congrArg (Prod.mk _) (failAt bt v))
  have tp1 (z : BusCpu) (v : Prefix.Variant i s z) :
      (Pop_Stack (unblock (bt.start z)).SS a w w).run (unblock (bt.start z)) =
        (.ok (rv,a + BitVec.ofNat 64 (w/8)),unblock ((FarReturns.popBefore bt).start z)) := by
    have vt := unblock.variant (bt.variant v)
    rw [(stackView vt).1]
    exact ok1 _ vt
  let b4 := FarReturns.popBefore bt
  have a5 := unblock.access (b4.access d)
  rcases UserAccess.pop a5.hardware a5.holes a5.backed stack code data
      (a + BitVec.ofNat 64 (w/8)) (n := 16) (stride := w) (.inl rfl) width with
    ⟨e,err,fail⟩ | ⟨sv,ok2⟩
  · have err' := err
    obtain ⟨rf,rfl,-⟩ := err'
    refine Opcode.unblockFault op d (b4.stay s) (.refl _) (b4.fault 464) (fun _ h => by cases h)
      err ?_
    intro z v
    have vt := unblock.variant (bt.variant v)
    have v4 := unblock.variant (b4.variant v)
    have f : (Pop_Stack (unblock (bt.start z)).SS (a + BitVec.ofNat 64 (w/8)) 16 w).run
        (unblock (b4.start z)) =
        (.error (.raised (.Exception_Info rf)),afterFetches (unblock (b4.start z)) 1) := by
      rw [(stackView vt).1]
      exact fail _ v4
    have hwt := (srcAt (z := z) d gap bt v).hw
    have tail := pair_error o hwt (stackAt (z := z) d bt v)
      (show UserState.Hardware inst i (afterFetches (unblock (b4.start z)) 1) from
        (srcAt (z := z) d gap b4 v).hw.transfer rfl (Frame.refl _)) (stackAt (z := z) d b4 v) rfl a width' rip rf
      (tailRead_fail2 width' (tp1 z v) f)
    refine (run z v).trans (congrArg some ?_)
    exact (acceptPair (srcAt (z := z) d gap b3 v).hw width' (load z v) tail).trans
      (congrArg (Prod.mk _) (failAt b4 v))
  let b5 := FarReturns.popBefore b4
  let after := a + BitVec.ofNat 64 (w/8) + BitVec.ofNat 64 (w/8)
  have tailOk (z : BusCpu) (v : Prefix.Variant i s z) :
      (Emulate_Buffered_Stack_Return_Target_Pair .IRET_Stack (w : Int)
        (unblock (b3.start z)).SS a RunNmi.ucs rip).run
        (DescriptorRead.afterLinear (unblock (b3.start z))) =
        (.ok (rv,sv,after),unblock (b5.start z)) := by
    have vt := unblock.variant (bt.variant v)
    have v4 := unblock.variant (b4.variant v)
    have tp2 : (Pop_Stack (unblock (bt.start z)).SS (a + BitVec.ofNat 64 (w/8)) 16 w).run
        (unblock (b4.start z)) = (.ok (sv,after),unblock (b5.start z)) := by
      rw [(stackView vt).1]
      exact ok2 _ v4
    exact pair_ok o (srcAt (z := z) d gap bt v).hw (stackAt (z := z) d bt v) a width' rip
      (tailRead_ok width' (tp1 z v) tp2)
  rcases Selector.stack_cases (inst := inst) i sv with ⟨bb,k,bad⟩ | good
  · refine Opcode.unblockFault op d ((descBefore b5 bb).stay s) (.refl _)
      (untouchedOf (descBefore b5 bb)) (fun _ h => by cases h) (gpFault k) ?_
    intro z v
    have ld := stackFault (bad _ (srcAt (z := z) d gap b5 v) (stackAt (z := z) d b5 v) flags)
    refine (run z v).trans (congrArg some ?_)
    exact (acceptStack (srcAt (z := z) d gap b3 v).hw width' (load z v) (tailOk z v) ld).trans
      (congrArg (Prod.mk _) (shiftAt b5 bb v))
  let b6 := descBefore b5 true
  have ld (z : BusCpu) (v : Prefix.Variant i s z) :
      (Iret_Load_Stack_Segment sv 3 flags).run (unblock (b5.start z)) =
        (.ok (Selector.stackCache (unblock (b6.start z)).SS),unblock (b6.start z)) :=
    RunNmi.iretStack (good _ (srcAt (z := z) d gap b5 v) (stackAt (z := z) d b5 v) flags)
  cases can : UserAccess.canonical48 rip with
  | false =>
    refine Opcode.unblockFault op d (b6.stay s) (.refl _) (untouchedOf b6)
      (fun _ h => by cases h) (gpFault 0) ?_
    intro z v
    refine (run z v).trans (congrArg some ?_)
    exact (acceptTarget (srcAt (z := z) d gap b3 v).hw width' (load z v) (tailOk z v) (ld z v)
      (srcAt (z := z) d gap b6 v).hw.machine.cr4 can).trans (congrArg (Prod.mk _) (stillAt b6 v))
  | true =>
    let U : Regs := ⟨userFlags s.RFLAGS flags (w : Int),b6.endIP,rip,true,
      ((Operand.reg 4 : Operand 64).write s (zext (w := (w : Int)) rv)).GPR⟩
    have target : Canonical rip := by unfold Canonical; rw [UserAccess.position,can]
    refine Opcode.iretDone op d extra U (userFlags_safe _ _ _) (untouchedOf b6)
      (fun _ h => by cases h) rfl target ?_
    intro z v
    refine (run z v).trans (congrArg some ?_)
    have iopl : (unblock (b6.start z)).RFLAGS.extractLsb' 12 2 = 0 := by
      rw [show (unblock (b6.start z)).RFLAGS = s.RFLAGS from flagsOf (z := z) v]
      exact d.ready.fields.iopl
    refine (acceptDone (srcAt (z := z) d gap b3 v).hw width' (load z v) (tailOk z v)
      (srcAt (z := z) d gap b6 v).hw (ld z v) iopl can).trans ?_
    rw [stillAt b6 v]
    rfl

theorem selectorReplay (op : Opcode i s false c ip 0xcf n j keep) (d : DecoderState inst i s)
    (extra : OperandState s) (gap : WordAt s.external.ram 0x1200018 0x00cf13000000ffff)
    (b3 : Before) {w : Nat} (width : w = 16 ∨ w = 32 ∨ w = 64) (sel : BitVec 16)
    (rip flags a : Addr)
    (run : ∀ z, Prefix.Variant i s z → (decoder false ip c).run (afterFetches z n) =
      some ((Iret_Protected_Or_IA32e_Mode (w : Int) sel rip flags a).run (unblock (b3.start z)))) :
    FullReplay i s := by
  have width' : (w : Int) = 16 ∨ (w : Int) = 32 ∨ (w : Int) = 64 := by omega
  by_cases hsel : sel = 0x2b
  · subst hsel
    have val : Selector.value 0x2b = 0x00affb000000ffff := by decide +kernel
    have codeVal : DescriptorRead.loaded s.CS 0x2b (Selector.value 0x2b) = RunNmi.ucs := by
      rw [val]
      exact codeAt_loaded d.ready.ready 0x2b
    rcases Selector.descriptor_cases (inst := inst) i 0x2b s.CS with
      ⟨null,_⟩ | ⟨_,bad,_⟩ | ⟨_,_,good⟩
    · have nn : Is_Null_Segment_Selector (0x2b : BitVec 16) = .ok false := rfl
      rw [nn] at null
      cases null
    · exact absurd (by unfold Selector.Allowed; exact ⟨rfl,by decide⟩) bad
    · refine tailReplay op d extra gap b3 width rip flags a run ?_
      intro z v
      have l := good _ (srcAt (z := z) d gap b3 v)
      rw [codeVal] at l
      rw [show (unblock (b3.start z)).CS = s.CS from csOf (z := z) v]
      exact l
  · obtain ⟨e,bb,err,h⟩ := codeReject i width' sel hsel rip flags a
    refine Opcode.unblockFault op d ((descBefore b3 bb).stay s) (.refl _)
      (untouchedOf (descBefore b3 bb)) (fun _ h => by cases h) err ?_
    intro z v
    exact (run z v).trans (congrArg some ((h _ (srcAt (z := z) d gap b3 v)).trans
      (congrArg (Prod.mk _) (shiftAt b3 bb v))))

theorem headerReplay (op : Opcode i s false c ip 0xcf n j keep) (d : DecoderState inst i s)
    (extra : OperandState s) (gap : WordAt s.external.ram 0x1200018 0x00cf13000000ffff)
    (b : Before) {w : Nat} (width : w = 16 ∨ w = 32 ∨ w = 64)
    (run : ∀ z, Prefix.Variant i s z → (decoder false ip c).run (afterFetches z n) =
      some ((Instructions.Operations.IRET (w : Int)).run (b.start z)))
    (nt : s.RFLAGS.extractLsb' 14 1 = 0) : FullReplay i s := by
  have width' : (w : Int) = 16 ∨ (w : Int) = 32 ∨ (w : Int) = 64 := by omega
  have o := ordered d
  have code : s.SS.is_code.isSome := by rw [extra.stackCode]; rfl
  have data : s.SS.is_64bit_mode_data_segment.isSome := by rw [extra.flatStack]; rfl
  have stack : s.SS.is_stack = some true := d.ready.fields.stack
  have hwB (z : BusCpu) (v : Prefix.Variant i s z) : UserState.Hardware inst i (b.start z) :=
    (show Selector.Source inst i (b.start z) from
      ((show Selector.Source inst i s from ⟨d.hardware,d.ldtr,gap⟩).variant v).transfer
      rfl rfl).hw
  have vmB (z : BusCpu) (v : Prefix.Variant i s z) :
      (b.start z).VMX_Operation_Mode = .Outside_VMX_Operation := (vmOf (z := z) v).trans d.vm
  have ntB (z : BusCpu) (v : Prefix.Variant i s z) : (b.start z).RFLAGS.extractLsb' 14 1 = 0 := by
    rw [show (b.start z).RFLAGS = s.RFLAGS from flagsOf (z := z) v]
    exact nt
  let b1 := FarReturns.popBefore b
  let b2 := FarReturns.popBefore b1
  let b3 := FarReturns.popBefore b2
  let r1 := stackPtr s + BitVec.ofNat 64 (w/8)
  let r2 := r1 + BitVec.ofNat 64 (w/8)
  have a0 := unblock.access (b.access d)
  rcases UserAccess.pop a0.hardware a0.holes a0.backed stack code data (stackPtr s)
      (n := w) (stride := w) width width with ⟨e,err,fail⟩ | ⟨rv,ok1⟩
  · refine Opcode.unblockFault op d (b.stay s) (.refl _) (b.fault 464) (fun _ h => by cases h)
      err ?_
    intro z v
    have vb := unblock.variant (b.variant v)
    obtain ⟨ss,sp,_,_⟩ := stackView vb
    have f : (Pop_Stack (unblock (b.start z)).SS (stackPtr (unblock (b.start z))) w w).run
        (unblock (b.start z)) = (.error e,afterFetches (unblock (b.start z)) 1) := by
      rw [ss,sp]
      exact fail _ vb
    obtain ⟨o2,o3,heq⟩ := header_eq o (srcAt (z := z) d gap b v).hw (stackAt (z := z) d b v)
      (stackPtr (unblock (b.start z))) width'
    refine (run z v).trans (congrArg some ?_)
    exact (preludeFault (hwB z v) (vmB z v) width' (ntB z v)
      (iretPop_error width' (heq _ _ (transfer_fail1 width' f)))).trans
      (congrArg (Prod.mk _) (failAt b v))
  have p1 (z : BusCpu) (v : Prefix.Variant i s z) :
      (Pop_Stack (unblock (b.start z)).SS (stackPtr (unblock (b.start z))) w w).run
        (unblock (b.start z)) = (.ok (rv,r1),unblock (b1.start z)) := by
    have vb := unblock.variant (b.variant v)
    obtain ⟨ss,sp,_,_⟩ := stackView vb
    rw [ss,sp]
    exact ok1 _ vb
  have a1 := unblock.access (b1.access d)
  rcases UserAccess.pop a1.hardware a1.holes a1.backed stack code data r1
      (n := 16) (stride := w) (.inl rfl) width with ⟨e,err,fail⟩ | ⟨sv,ok2⟩
  · refine Opcode.unblockFault op d (b1.stay s) (.refl _) (b1.fault 464) (fun _ h => by cases h)
      err ?_
    intro z v
    have vb := unblock.variant (b.variant v)
    have f : (Pop_Stack (unblock (b.start z)).SS r1 16 w).run (unblock (b1.start z)) =
        (.error e,afterFetches (unblock (b1.start z)) 1) := by
      rw [(stackView vb).1]
      exact fail _ (unblock.variant (b1.variant v))
    obtain ⟨o2,o3,heq⟩ := header_eq o (srcAt (z := z) d gap b v).hw (stackAt (z := z) d b v)
      (stackPtr (unblock (b.start z))) width'
    refine (run z v).trans (congrArg some ?_)
    exact (preludeFault (hwB z v) (vmB z v) width' (ntB z v)
      (iretPop_error width' (heq _ _ (transfer_fail2 width' (p1 z v) f)))).trans
      (congrArg (Prod.mk _) (failAt b1 v))
  have p2 (z : BusCpu) (v : Prefix.Variant i s z) :
      (Pop_Stack (unblock (b.start z)).SS r1 16 w).run (unblock (b1.start z)) =
        (.ok (sv,r2),unblock (b2.start z)) := by
    have vb := unblock.variant (b.variant v)
    rw [(stackView vb).1]
    exact ok2 _ (unblock.variant (b1.variant v))
  have a2 := unblock.access (b2.access d)
  rcases UserAccess.pop a2.hardware a2.holes a2.backed stack code data r2
      (n := w) (stride := w) width width with ⟨e,err,fail⟩ | ⟨fv,ok3⟩
  · have err' := err
    obtain ⟨rf,rfl,-⟩ := err'
    refine Opcode.unblockFault op d (b2.stay s) (.refl _) (b2.fault 464) (fun _ h => by cases h)
      err ?_
    intro z v
    have vb := unblock.variant (b.variant v)
    have v2 := unblock.variant (b2.variant v)
    have f : (Pop_Stack (unblock (b.start z)).SS r2 w w).run (unblock (b2.start z)) =
        (.error (.raised (.Exception_Info rf)),afterFetches (unblock (b2.start z)) 1) := by
      rw [(stackView vb).1]
      exact fail _ v2
    have hw3 : UserState.Hardware inst i (afterFetches (unblock (b2.start z)) 1) :=
      (srcAt (z := z) d gap b2 v).hw.transfer rfl (Frame.refl _)
    have ldtr3 : (afterFetches (unblock (b2.start z)) 1).LDTR = mkNullSeg false :=
      (srcAt (z := z) d gap b2 v).ldtr
    have hseg : (unblock (b.start z)).SS = (afterFetches (unblock (b2.start z)) 1).SS :=
      (stackView vb).1.trans (stackView v2).1.symm
    obtain ⟨o2,o3,heq⟩ := header_eq o (srcAt (z := z) d gap b v).hw (stackAt (z := z) d b v)
      (stackPtr (unblock (b.start z))) width'
    refine (run z v).trans (congrArg some ?_)
    exact (preludeFault (hwB z v) (vmB z v) width' (ntB z v)
      (iretPop_error width' (heq _ _ (transfer_fail3 o hw3 ldtr3 (stackAt (z := z) d b2 v) hseg width'
        (p1 z v) (p2 z v) f)))).trans
      (congrArg (Prod.mk _) (failAt b2 v))
  let after := r2 + BitVec.ofNat 64 (w/8)
  refine selectorReplay op d extra gap b3 width sv (zext (w := (w : Int)) rv)
    (Runtime.assignSlice s.RFLAGS 0 (w : Int) fv) after ?_
  intro z v
  have vb := unblock.variant (b.variant v)
  have p3 : (Pop_Stack (unblock (b.start z)).SS r2 w w).run (unblock (b2.start z)) =
      (.ok (fv,after),unblock (b3.start z)) := by
    rw [(stackView vb).1]
    exact ok3 _ (unblock.variant (b2.variant v))
  obtain ⟨o2,o3,heq⟩ := header_eq o (srcAt (z := z) d gap b v).hw (stackAt (z := z) d b v)
    (stackPtr (unblock (b.start z))) width'
  have entered := preludeRead (hwB z v) (vmB z v) width' (ntB z v) (srcAt (z := z) d gap b3 v).hw.machine
    (iretPop_ok width' (heq _ _ (transfer_ok width' (p1 z v) (p2 z v) p3)))
  rw [show (unblock (b3.start z)).RFLAGS = s.RFLAGS from flagsOf (z := z) v] at entered
  exact (run z v).trans (congrArg some entered)

theorem iretReplay (op : Opcode i s false c ip 0xcf n j keep) (d : DecoderState inst i s)
    (extra : OperandState s) (gap : WordAt s.external.ram 0x1200018 0x00cf13000000ffff)
    (b : Before) {w : Nat} (width : w = 16 ∨ w = 32 ∨ w = 64)
    (run : ∀ z, Prefix.Variant i s z → (decoder false ip c).run (afterFetches z n) =
      some ((Instructions.Operations.IRET (w : Int)).run (b.start z))) : FullReplay i s := by
  have width' : (w : Int) = 16 ∨ (w : Int) = 32 ∨ (w : Int) = 64 := by omega
  rcases (show ∀ x : BitVec 1, x = 0 ∨ x = 1 by decide) (s.RFLAGS.extractLsb' 14 1) with nt | nt
  · exact headerReplay op d extra gap b width run nt
  · refine Opcode.unblockFault op d (b.stay s) (.refl _) (untouchedOf b) (fun _ h => by cases h)
      (gpFault 0) ?_
    intro z v
    have hw := (show Selector.Source inst i (b.start z) from
      ((show Selector.Source inst i s from ⟨d.hardware,d.ldtr,gap⟩).variant v).transfer
      rfl rfl).hw
    have ntz : (b.start z).RFLAGS.extractLsb' 14 1 = 1 := by
      rw [show (b.start z).RFLAGS = s.RFLAGS from flagsOf (z := z) v]
      exact nt
    refine (run z v).trans (congrArg some ?_)
    exact (preludeNT hw ((vmOf (z := z) v).trans d.vm) width' ntz).trans
      (congrArg (Prod.mk _) (stillAt b v))

theorem iretCF (op : Opcode i s false c ip 0xcf n j keep) (d : DecoderState inst i s)
    (extra : OperandState s) (gap : WordAt s.external.ram 0x1200018 0x00cf13000000ffff) :
    PathReplay i s := by
  obtain ⟨w,width,run⟩ := decodeCF op d
  cases lock : c.lock_prefix_present with
  | true =>
    refine locked (k := j) op d fun z v => (run z v).trans ?_
    rw [lock]
    rfl
  | false =>
    refine (iretReplay op d extra gap (Before.fetched s j (BitVec.add ip 1#64)) width ?_).path
    intro z v
    refine (run z v).trans (congrArg some ?_)
    rw [lock,← Before.fetch_start v]
    rfl

end Kernel.Proofs.Direct.UserInstr.Iret

namespace Kernel.Proofs.Direct.UserInstr
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.PageTable
open scoped X86.Machine.Hardware
set_option autoImplicit false

theorem Opcode.farReturns [inst : Bindings] {s : BusCpu} {i : Fin 16}
    {c : Instruction_Context} {ip : Addr} {x : BitVec 8} {n j : Nat} {keep : Bool}
    (op : Opcode i s false c ip x n j keep)
    (d : DecoderState inst i s) (extra : OperandState s)
    (gdt : WordAt s.external.ram 0x1200018 0x00cf13000000ffff)
    (_ports : PortBitmap s.external.ram) (_mx : FxState.ValidMXCSR s.MXCSR)
    (hit : x ∈ [0xca,0xcb,0xcf]) : PathReplay i s := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with rfl | rfl | rfl
  · exact Opcode.farReturnsRet op d extra gdt (by simp)
  · exact Opcode.farReturnsRet op d extra gdt (by simp)
  · exact Iret.iretCF op d extra gdt

end Kernel.Proofs.Direct.UserInstr
