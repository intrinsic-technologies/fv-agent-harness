import Kernel.Proofs.PrepNmiUserInstrFarChecks
import Kernel.Proofs.PrepNmiUserInstrFarPointer
import Kernel.Proofs.PrepNmiUserInstrPush
import X86Proofs.Instructions.Endbr64.Form

namespace Kernel.Proofs.Direct.UserInstr.GroupFive
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Statement
open scoped X86.Machine.Hardware X86.Runtime.Syntax
open Branch
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.maxSteps 500
set_option pp.structureInstances false

section Kinds
variable {s t : BusCpu} {seg : Segment} {sel : Segment_Selector} {w : Nat}

private theorem farDescriptorOfOption {α : Type} {e : Except (Runtime.Error Empty) α} {v : α}
    (h : e.toOption = some v) : e = .ok v := by
  cases e
  · contradiction
  · exact congrArg Except.ok (Option.some.inj h)

theorem codeAt_kind (sel : Segment_Selector) :
    Get_Segment_Type (codeAt sel) = .ok .Non_Conforming_Code_Segment := by
  refine (typeByDescriptor (t := RunNmi.ucs) rfl).trans (farDescriptorOfOption ?_)
  decide +kernel

theorem codeAt_valid (sel : Segment_Selector) :
    Is_Valid_Code_Segment (codeAt sel) 3 = .ok true := by
  refine (validByDescriptor (t := RunNmi.ucs) rfl).trans (farDescriptorOfOption ?_)
  decide +kernel

theorem codeAt_nonconforming (sel : Segment_Selector) :
    Is_Non_Conforming_Code_Segment (codeAt sel) = .ok true := by
  rw [Is_Non_Conforming_Code_Segment,codeAt_code]
  simp only [codeAt,RunNmi.ucs,mkBootSeg,Segment_Descriptor.Conforming.partial,
    readSlice_ofValue]
  rfl

private def bareCode (v : Addr) : Segment :=
  mkBootSeg 0 v 0 true false true false

theorem kernel_kind (seg : Segment) (sel : Segment_Selector) :
    Get_Segment_Type (DescriptorRead.loaded seg sel 0x00af9b000000ffff) =
      .ok .Non_Conforming_Code_Segment := by
  refine (typeByDescriptor (t := bareCode 0x00af9b000000ffff) rfl).trans (farDescriptorOfOption ?_)
  decide +kernel

theorem kernel_invalid (seg : Segment) (sel : Segment_Selector) :
    Is_Valid_Code_Segment (DescriptorRead.loaded seg sel 0x00af9b000000ffff) 3 =
      .ok false := by
  refine (validByDescriptor (t := bareCode 0x00af9b000000ffff) rfl).trans (farDescriptorOfOption ?_)
  decide +kernel

theorem kernel_privilege (s : BusCpu) (seg : Segment) (sel : Segment_Selector) :
    (Segment_Descriptor.DPL.partial (DescriptorRead.loaded seg sel 0x00af9b000000ffff).descriptor :
      Walk.Action (BitVec 2)).run s = (.ok 0,s) := by
  simp only [Segment_Descriptor.DPL.partial,DescriptorRead.loaded,readSlice_ofValue]
  rfl

theorem busy_kind (seg : Segment) (sel : Segment_Selector) :
    Get_Segment_Type (DescriptorRead.loaded seg sel 0x01008b2020002068) =
      .ok .System_TSS_Busy := by
  refine (typeByDescriptor (t := bareCode 0x01008b2020002068) rfl).trans (farDescriptorOfOption ?_)
  decide +kernel

theorem busy_task (seg : Segment) (sel : Segment_Selector) :
    Is_Task_Segment (DescriptorRead.loaded seg sel 0x01008b2020002068) = .ok true := by
  rw [Is_Task_Segment,busy_kind]
  rfl

theorem ordinary_code {cs : Segment} (kind : Get_Segment_Type cs = .ok .Non_Conforming_Code_Segment) :
    Is_Task_Segment cs = .ok false := by
  rw [Is_Task_Segment,kind]
  rfl

theorem width_check (s : BusCpu) (width : w = 16 ∨ w = 32 ∨ w = 64) :
    (Runtime.assert ((w : Int) == 16 || (w : Int) == 32 || (w : Int) == 64) :
      Walk.Action Unit).run s = (.ok (),s) := by
  rcases width with rfl|rfl|rfl <;> rfl

theorem wide_offset (s : BusCpu) (off : BitVec w) (width : w = 16 ∨ w = 32 ∨ w = 64) :
    (Std.Bits.Zero_Extend (source_size := (w : Int)) off 64 : Walk.Action Addr).run s =
      (.ok (off.setWidth 64),s) := by
  rcases width with rfl|rfl|rfl <;>
    simp [x86_runtime,pure,ExceptT.pure,ExceptT.run,ExceptT.mk,StateT.pure]

def farJumped (t : BusCpu) (dest : Addr) : BusCpu :=
  {t with CS := RunNmi.ucs, RIP := dest, Branch_Taken := true}

theorem branchFar [inst : Bindings] (m : Walk.Machine inst t) (usr : t.CPL = 3)
    (dest : Addr) :
    (Branch_Far RunNmi.ucs dest).run t = (.ok (),farJumped t dest) := by
  refine (RunNmi.branch _ _ _ (Walk.supported m.cr0).toProtectedModePaging m.lma).trans ?_
  have eq : Runtime.Unsigned (Segment_Selector.RPL RunNmi.ucs.selector) = t.CPL := usr.symm
  rw [eq]
  rfl

end Kinds

section Effects
open Kernel.Spec.World
def reloadCS (t : BusCpu) : BusCpu := {t with CS := RunNmi.ucs}

namespace reloadCS
variable {s t : BusCpu} {i : Fin 16} {e : MemEffect} {u : Regs} {keep : Bool}

theorem post (p : Post i (ramCpu s) t) : Post i (ramCpu s) (reloadCS t) :=
  ⟨p.system,p.masked,p.control,p.frame,p.reads,p.writes,p.uart,p.stores⟩

theorem debug (s : BusCpu) : RetainDebug s (reloadCS s) :=
  ⟨id,id,fun h => h.transfer rfl,fun _ => id,id,id,id,id,
    fun h => h.transfer rfl rfl rfl rfl,fun _ => id,id,id⟩

theorem continued (a : Continued s t) (user : t.CPL = 3) : Continued s (reloadCS t) := by
  have uf := a.user user
  have ne : t.CPL ≠ 0 := by rw [user]; decide
  exact ⟨a.mxcsrMask,a.active,a.aet,a.event,a.segments.transfer rfl rfl rfl rfl,
    fun _ => ⟨uf.ss,uf.stack,uf.descriptor,uf.high,uf.iopl,uf.vm,uf.sti,uf.concurrent⟩,
    fun bad => (ne bad).elim,a.debug.trans (debug t) id⟩

theorem success (h : FullReady s) (cs : s.CS.selector = 0x2b)
    (lma : s.IA32_EFER.LMA = 1) (safe : SafeFlags s.RFLAGS u.flags)
    (confined : UserAccess.Confined i e.stores) (taken : u.branch = true)
    (target : Canonical u.rip) :
    FullExit i s (.ok ()) (reloadCS (e.result u keep s)) := by
  have ctrl := e.controls u keep s
  have ne : s.CPL ≠ 0 := by rw [h.ready.user]; decide
  exact ⟨⟨.ok (post (e.post u keep h safe confined))
    (in64BitMode_of_flatCode64 RunNmi.ucs_flat lma) (fun bad => (ne bad).elim)
    (fun _ => ⟨cs.symm,RunNmi.ucs_flat,rfl,rfl,rfl⟩)
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,ctrl.backed,id⟩,
    fun _ _ => ⟨rfl,rfl⟩⟩,
    fun _ => continued (e.continued u keep h safe) h.ready.user,
    fun _ _ => ResumeOK.taken taken target⟩

theorem replay (e : MemEffect) (u : Regs) (keep : Bool)
    (confined : UserAccess.Confined i e.stores)
    (s : BusCpu) (st : UInt8) (m : Ram) (es : List (String × String)) :
    ReplayWith es (reloadCS (e.result u keep s))
      (reloadCS (e.result u keep (perturb s st m es))) s.external.ram m := by
  have p := e.replay u keep confined s st m es
  exact ⟨p.trace,rfl,p.uart,p.stores,p.bytes⟩

theorem completed (e : MemEffect) (u : Regs) (keep : Bool) (s : BusCpu) :
    finishDecoded keep (reloadCS (u.apply (e.apply s))) =
      reloadCS (e.result u keep s) := by
  cases keep <;> rfl

end reloadCS

variable [inst : Bindings] {s : BusCpu} {i : Fin 16} {keep : Bool} {c : Instruction_Context}
  {ip : Addr} {x : BitVec 8} {n j : Nat}

theorem reloadFar (op : Opcode i s false c ip x n j keep) (d : DecoderState inst i s)
    (extra : OperandState s) (u : Regs) (safe : SafeFlags s.RFLAGS u.flags) (e : MemEffect)
    (confined : UserAccess.Confined i e.stores) (taken : u.branch = true)
    (target : Canonical u.rip)
    (run : ∀ z, Prefix.Variant i s z → (decoder false ip c).run (afterFetches z n) =
      some (.ok (),reloadCS (u.apply (e.apply z)))) :
    FullReplay i s := by
  have execute (z : BusCpu) (v : Prefix.Variant i s z) :
      Fetch_And_Execute.run z = some (.ok (),reloadCS (e.result u keep z)) := by
    rw [op.ok v (run z v),reloadCS.completed]
  refine ⟨.ok (),_,execute s (.self i s),
    reloadCS.success d.ready extra.cs d.mode.lma safe confined taken target,?_⟩
  intro st m es eq _
  have v : Prefix.Variant i s (perturb s st m es) := ⟨st,m,es,eq,rfl⟩
  exact ⟨_,execute _ v,reloadCS.replay e u keep confined s st m es,
    reloadCS.success (d.ready.variant v) extra.cs d.mode.lma safe confined taken target⟩

end Effects

section Reject
variable {s t : BusCpu} {i : Fin 16} {sel : Segment_Selector} {cs : Segment}
  {w : Nat} {off : BitVec w}

inductive Rejected : Segment → Prop
  | empty (cs : Segment) (kind : Get_Segment_Type cs = .ok .System_Reserved_Zero)
      (valid : Is_Valid_Code_Segment cs 3 = .ok false) : Rejected cs
  | data (cs : Segment) (kind : Get_Segment_Type cs = .ok .Data_Segment)
      (valid : Is_Valid_Code_Segment cs 3 = .ok false) : Rejected cs
  | kernel (seg : Segment) (sel : Segment_Selector) :
      Rejected (DescriptorRead.loaded seg sel 0x00af9b000000ffff)
  | busy (seg : Segment) (sel : Segment_Selector) :
      Rejected (DescriptorRead.loaded seg sel 0x01008b2020002068)

theorem classTarget (h : FarClass cs) :
    Rejected cs ∨ ∃ u, UserSelector u ∧ cs = codeAt u := by
  cases h with
  | empty a ty ok => exact .inl (.empty _ ty ok)
  | data a ty ok => exact .inl (.data _ ty ok)
  | kernel seg k => exact .inl (.kernel seg k)
  | busy seg k => exact .inl (.busy seg k)
  | user u v => exact .inr ⟨u,v,rfl⟩

theorem emptyNotTask (kind : Get_Segment_Type cs = .ok .System_Reserved_Zero) :
    Is_Task_Segment cs = .ok false := by rw [Is_Task_Segment,kind]; rfl

theorem dataNotTask (kind : Get_Segment_Type cs = .ok .Data_Segment) :
    Is_Task_Segment cs = .ok false := by rw [Is_Task_Segment,kind]; rfl

variable [inst : Bindings]

theorem farLookupFault (hw : UserState.Hardware inst i s)
    (width : w = 16 ∨ w = 32 ∨ w = 64) (isCall : Bool) (off : BitVec w)
    (load : (Load_Segment_Descriptor sel s.CS false).run s = (.error (Selector.gp sel),s)) :
    (farOp isCall w off sel).run s = (.error (Selector.gp sel),s) := by
  cases isCall
  · change (X86.Instructions.Operations.JMP_FAR w off sel).run s = _
    unfold X86.Instructions.Operations.JMP_FAR
    spec_bind_with (width_check s width)
    spec_bind_with (Selector.mode hw)
    spec_bind_with (get_run s)
    exact specM_bind_run_error _ _ load
  · change (X86.Instructions.Operations.CALL_FAR w off sel).run s = _
    unfold X86.Instructions.Operations.CALL_FAR
    spec_bind_with (width_check s width)
    spec_bind_with (Selector.mode hw)
    spec_bind_with (rsp_run s)
    spec_bind_with (get_run s)
    exact specM_bind_run_error _ _ load

theorem jumpRejected (hw : UserState.Hardware inst i s) (ht : UserState.Hardware inst i t)
    (width : w = 16 ∨ w = 32 ∨ w = 64) (off : BitVec w)
    (load : (Load_Segment_Descriptor sel s.CS false).run s = (.ok cs,t))
    (reject : Rejected cs) :
    (farOp false w off sel).run s = (.error (Selector.gp cs.selector),t) := by
  change (X86.Instructions.Operations.JMP_FAR w off sel).run s = _
  unfold X86.Instructions.Operations.JMP_FAR
  spec_bind_with (width_check s width)
  spec_bind_with (Selector.mode hw)
  spec_bind_with (get_run s)
  spec_bind_with load
  cases reject with
  | busy seg k =>
    spec_bind_with (liftM_run_of_ok (busy_kind seg k) t)
    spec_bind_with (liftM_run_of_ok (busy_task seg k) t)
    spec_bind_with (get_run t)
    exact Selector.handleTask ht.machine.lma (busy_task seg k) .Task_Switch_Jmp t.Next_IP
  | empty a kind valid =>
    spec_bind_with (liftM_run_of_ok kind t)
    spec_bind_with (liftM_run_of_ok (emptyNotTask kind) t)
    spec_bind_with (Selector.user_get ht.cpl)
    spec_bind_with (liftM_run_of_ok valid t)
    rfl
  | data a kind valid =>
    spec_bind_with (liftM_run_of_ok kind t)
    spec_bind_with (liftM_run_of_ok (dataNotTask kind) t)
    spec_bind_with (Selector.user_get ht.cpl)
    spec_bind_with (liftM_run_of_ok valid t)
    rfl
  | kernel seg k =>
    spec_bind_with (liftM_run_of_ok (kernel_kind seg k) t)
    spec_bind_with (liftM_run_of_ok (ordinary_code (kernel_kind seg k)) t)
    spec_bind_with (Selector.user_get ht.cpl)
    spec_bind_with (liftM_run_of_ok (kernel_invalid seg k) t)
    rfl

theorem callRejected (hw : UserState.Hardware inst i s) (ht : UserState.Hardware inst i t)
    (width : w = 16 ∨ w = 32 ∨ w = 64) (off : BitVec w)
    (load : (Load_Segment_Descriptor sel s.CS false).run s = (.ok cs,t))
    (reject : Rejected cs) :
    (farOp true w off sel).run s = (.error (Selector.gp cs.selector),t) := by
  change (X86.Instructions.Operations.CALL_FAR w off sel).run s = _
  unfold X86.Instructions.Operations.CALL_FAR
  spec_bind_with (width_check s width)
  spec_bind_with (Selector.mode hw)
  spec_bind_with (rsp_run s)
  spec_bind_with (get_run s)
  spec_bind_with load
  spec_bind_with (wide_offset t off width)
  cases reject with
  | busy seg k =>
    spec_bind_with (liftM_run_of_ok (busy_task seg k) t)
    spec_bind_with (get_run t)
    exact Selector.handleTask ht.machine.lma (busy_task seg k) .Task_Switch_Call t.Next_IP
  | empty a kind valid =>
    spec_bind_with (liftM_run_of_ok (emptyNotTask kind) t)
    spec_bind_with (liftM_run_of_ok kind t)
    rfl
  | data a kind valid =>
    spec_bind_with (liftM_run_of_ok (dataNotTask kind) t)
    spec_bind_with (liftM_run_of_ok kind t)
    rfl
  | kernel seg k =>
    spec_bind_with (liftM_run_of_ok (ordinary_code (kernel_kind seg k)) t)
    spec_bind_with (liftM_run_of_ok (kernel_kind seg k) t)
    spec_bind_with (Selector.user_get ht.cpl)
    spec_bind_with (kernel_privilege t seg k)
    spec_bind_with (Selector.user_get ht.cpl)
    erw [Selector.rpl_le k]
    rfl

end Reject

section Jump
variable {s t : BusCpu} {i : Fin 16} {sel u : Segment_Selector}
  {w : Nat} {r : Result Unit}

theorem codeAt_rpl (u : Segment_Selector) :
    (true and decide (Runtime.Unsigned (3#2) <
      Runtime.Unsigned (Segment_Selector.RPL (codeAt u).selector))) = false := by
  have h : decide (Runtime.Unsigned (3#2) <
      Runtime.Unsigned (Segment_Selector.RPL (codeAt u).selector)) = false :=
    Selector.rpl_le u
  rw [h]
  rfl

theorem assignedUser (h : UserSelector u) :
    {codeAt u with selector := Segment_Selector.setRPL (codeAt u).selector (Runtime.BitSlice.get (3 : Int) 0 2)} = RunNmi.ucs := h.fix

theorem jumpAccepted [inst : Bindings] (hw : UserState.Hardware inst i s)
    (ht : UserState.Hardware inst i t) (width : w = 16 ∨ w = 32 ∨ w = 64)
    (off : BitVec w) (ok : UserSelector u)
    (load : (Load_Segment_Descriptor sel s.CS false).run s = (.ok (codeAt u),t))
    (check : (Check_New_RIP (codeAt u) (off.setWidth 64)).run t = (r,t)) :
    (farOp false w off sel).run s =
      (r,match r with | .error _ => t | .ok () => farJumped t (off.setWidth 64)) := by
  change (X86.Instructions.Operations.JMP_FAR w off sel).run s = _
  unfold X86.Instructions.Operations.JMP_FAR
  spec_bind_with (width_check s width)
  spec_bind_with (Selector.mode hw)
  spec_bind_with (get_run s)
  spec_bind_with load
  spec_bind_with (liftM_run_of_ok (codeAt_kind u) t)
  spec_bind_with (liftM_run_of_ok (ordinary_code (codeAt_kind u)) t)
  spec_bind_with (Selector.user_get ht.cpl)
  spec_bind_with (liftM_run_of_ok (codeAt_valid u) t)
  spec_bind_with (liftM_run_of_ok (codeAt_nonconforming u) t)
  spec_bind_with (codeAt_privilege t u)
  erw [codeAt_rpl u]
  spec_bind_with (codeAt_checks ht u)
  spec_bind_with (wide_offset t off width)
  cases r with
  | error e => exact specM_bind_run_error _ _ check
  | ok x =>
    cases x
    have limits : 0 ≤ t.CPL ∧ t.CPL ≤ 3 := by rw [ht.cpl]; decide
    have cet : Prelude.CR4.ControlFlowEnforcementDisabled t.CR4 := by
      rw [ht.machine.cr4]; exact ⟨rfl⟩
    spec_bind_with check
    spec_bind_with (get_run t)
    spec_bind_with (isShadowStackEnabled_run_of_cet t limits cet)
    spec_bind_with (codeAt_accessed t u)
    spec_bind_with (Selector.user_get ht.cpl)
    erw [assignedUser ok]
    spec_bind_with (in64BitMode_of_flatCode64 ht.flat ht.machine.lma)
    spec_bind_with (RunNmi.ucs_mode t ht.machine.lma)
    spec_bind_with (branchFar ht.machine ht.cpl (off.setWidth 64))
    spec_bind_with (get_run _)
    spec_bind_with (isEndBranchEnabled_run_of_cet (farJumped t (off.setWidth 64))
      limits (by change t.CR4.extractLsb' 23 1 = 0; rw [ht.machine.cr4]; rfl))
    rfl

end Jump

section Replay
open UserAccess
variable {s z : BusCpu} {i : Fin 16} {c : Instruction_Context} {ip : Addr}
  {n j k w : Nat} {keep : Bool} {mr : BitVec 8}

def descBefore (b : Before) (read : Bool) : Before :=
  if read then ⟨b.endIP,oracleSkip b.oracle 336,"load" :: b.events⟩ else b

def untouchedOf (b : Before) : MemEffect := ⟨b.oracle,b.events,[]⟩

def aimedOf (b : Before) (s : BusCpu) (dest : Addr) : Regs :=
  ⟨s.RFLAGS,b.endIP,dest,true,s.GPR⟩

theorem descStart (b : Before) (read : Bool) (z : BusCpu) :
    Selector.shift read (b.start z) = (descBefore b read).start z := by
  cases read <;> rfl

theorem stillOf (b : Before) (v : Prefix.Variant i s z) :
    b.start z = (b.stay s).apply ((untouchedOf b).apply z) := by
  obtain ⟨_,_,_,_,rfl⟩ := v
  rfl

theorem aimedStart (b : Before) (v : Prefix.Variant i s z) (dest : Addr) :
    farJumped (b.start z) dest = reloadCS ((aimedOf b s dest).apply ((untouchedOf b).apply z)) := by
  rw [stillOf b v]
  rfl

theorem selectorError (sel : Segment_Selector) : DataFault (Selector.gp sel) :=
  ⟨⟨GP_Exception,0,Selector.errorCode sel⟩,rfl,.inl rfl⟩

variable [inst : Bindings]

theorem farChecked (op : Opcode i s false c ip 0xff n j keep)
    (d : DecoderState inst i s)
    (gap : WordAt s.external.ram 0x1200018 0x00cf13000000ffff)
    (b : Before) (isCall : Bool) (off : BitVec w) (sel : Segment_Selector)
    (width : w = 16 ∨ w = 32 ∨ w = 64)
    (run : ∀ z, Prefix.Variant i s z → (decoder false ip c).run (afterFetches z n) =
      some ((farOp isCall w off sel).run (b.start z)))
    (cont : ∀ (t : Before) (u : Segment_Selector), UserSelector u →
      (∀ z, Prefix.Variant i s z →
        (Load_Segment_Descriptor sel (b.start z).CS false).run (b.start z) =
          (.ok (codeAt u),t.start z)) → PathReplay i s) : PathReplay i s := by
  have src : Selector.Source inst i s := ⟨d.hardware,d.ldtr,gap⟩
  have access (z) (v : Prefix.Variant i s z) : Selector.Source inst i (b.start z) :=
    (src.variant v).transfer rfl rfl
  rcases lookupCode (inst := inst) i d.ready.ready sel with fault | ⟨cs,read,cls,load⟩
  · apply FullReplay.path
    refine op.memoryFault d (b.stay s) (.refl _) (untouchedOf b) (fun _ h => by cases h)
      (selectorError sel) ?_
    intro z v
    have fail := fault _ (access z v)
    have eq : (b.start z).CS = s.CS := (stackView v).2.2.1
    rw [← eq] at fail
    refine (run z v).trans (congrArg some ?_)
    rw [farLookupFault (access z v).hw width isCall off fail,stillOf b v]
  have loaded (z) (v : Prefix.Variant i s z) :
      (Load_Segment_Descriptor sel (b.start z).CS false).run (b.start z) =
        (.ok cs,(descBefore b read).start z) := by
    have eq : (b.start z).CS = s.CS := (stackView v).2.2.1
    rw [eq,load _ (access z v),descStart]
  rcases classTarget cls with rejected | ⟨u,ok,rfl⟩
  · let t := descBefore b read
    apply FullReplay.path
    refine op.memoryFault d (t.stay s) (.refl _) (untouchedOf t) (fun _ h => by cases h)
      (selectorError cs.selector) ?_
    intro z v
    have hw := (access z v).hw
    have ht := variantHardware (t.access d).hardware (t.variant v)
    refine (run z v).trans (congrArg some ?_)
    refine Eq.trans ?_ (congrArg (Prod.mk _) (stillOf t v))
    cases isCall
    · exact jumpRejected hw ht width off (loaded z v) rejected
    · exact callRejected hw ht width off (loaded z v) rejected
  · exact cont _ u ok loaded

theorem farJumpRM (op : Opcode i s false c ip 0xff n j keep)
    (d : DecoderState inst i s) (extra : OperandState s)
    (gap : WordAt s.external.ram 0x1200018 0x00cf13000000ffff)
    (byte : ModRM i s ip j k mr) (md : mr.extractLsb' 6 2 ≠ 3)
    (sel : mr.extractLsb' 3 3 = 5) : PathReplay i s := by
  refine farPointer op d extra byte md false sel ?_
  intro b size off ptr width run
  refine farChecked op d gap b false off ptr width run ?_
  intro t u ok load
  have hw (z) (v : Prefix.Variant i s z) := variantHardware (b.access d).hardware (b.variant v)
  have ht (z) (v : Prefix.Variant i s z) := variantHardware (t.access d).hardware (t.variant v)
  apply FullReplay.path
  cases can : canonical48 (off.setWidth 64) with
  | false =>
    refine op.memoryFault d (t.stay s) (.refl _) (untouchedOf t) (fun _ h => by cases h) gpFault ?_
    intro z v
    have check : (Check_New_RIP (codeAt u) (off.setWidth 64)).run (t.start z) =
        (.error gp,t.start z) := by rw [check_target (ht z v).machine (codeAt_flat u),can]; rfl
    refine (run z v).trans (congrArg some ?_)
    exact (jumpAccepted (hw z v) (ht z v) width off ok (load z v) check).trans
      (congrArg (Prod.mk _) (stillOf t v))
  | true =>
    have target : Canonical (off.setWidth 64) := by unfold Canonical; rw [position,can]
    refine reloadFar op d extra (aimedOf t s (off.setWidth 64)) (.refl _) (untouchedOf t)
      (fun _ h => by cases h) rfl target ?_
    intro z v
    have check : (Check_New_RIP (codeAt u) (off.setWidth 64)).run (t.start z) =
        (.ok (),t.start z) := by rw [check_target (ht z v).machine (codeAt_flat u),can]; rfl
    refine (run z v).trans (congrArg some ?_)
    exact (jumpAccepted (hw z v) (ht z v) width off ok (load z v) check).trans
      (congrArg (Prod.mk _) (aimedStart t v _))

end Replay

end Kernel.Proofs.Direct.UserInstr.GroupFive
