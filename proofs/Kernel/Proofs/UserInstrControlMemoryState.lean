import Kernel.Proofs.UserInstrControlMemoryMask
import X86Proofs.Step.Decode.Legacy1OpcodeAE
import X86Proofs.Instructions.Stmxcsr.Operation
import X86Proofs.Instructions.Fence.Form

namespace Kernel.Proofs.Direct.UserInstr.FxMove
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000
set_option pp.structureInstances false
set_option backward.isDefEq.lazyWhnfCore false

variable [inst : Bindings] {i : Fin 16} {s z : BusCpu} {ip : Addr} {c : Instruction_Context}
  {n j k : Nat} {x b : BitVec 8} {keep : Bool}

omit inst in
theorem csStmxcsr (t : BusCpu) :
    (Instructions.Operations.STMXCSR : Fx.Action (Runtime.Bits 32)).run t =
      (.ok (Runtime.setSlice t.MXCSR 16 16 0),t) := by
  unfold Instructions.Operations.STMXCSR
  simp only [x86_runtime,MXCSR_Type.setRESERVED]
  try rfl

omit inst in
theorem csFenceL (t : BusCpu) :
    (Instructions.Operations.LFENCE : Fx.Action Unit).run t =
      (.ok (),{t with traceEventsRev := ("isa.memory","lfence") :: t.traceEventsRev}) := by
  simp [Instructions.Operations.LFENCE]
  try rfl

omit inst in
theorem csFenceM (t : BusCpu) :
    (Instructions.Operations.MFENCE : Fx.Action Unit).run t =
      (.ok (),{t with traceEventsRev := ("isa.memory","mfence") :: t.traceEventsRev}) := by
  simp [Instructions.Operations.MFENCE]
  try rfl

omit inst in
theorem csFenceS (t : BusCpu) :
    (Instructions.Operations.SFENCE : Fx.Action Unit).run t =
      (.ok (),{t with traceEventsRev := ("isa.memory","sfence") :: t.traceEventsRev}) := by
  simp [Instructions.Operations.SFENCE]
  try rfl

section forms
variable {op : Opcode i s true c ip x n j keep}

theorem Advanced.csStep {α : Type} {target : Addr} {a : Fx.Action α} {f : α → Fx.Action Unit}
    (value : α)
    (run : ∀ z, Prefix.Variant i s z →
      a.run {afterFetches z k with Next_IP := target} =
        (.ok value,{afterFetches z k with Next_IP := target}))
    (cont : Advanced op k target (f value)) : Advanced op k target (a >>= f) := by
  intro decode
  apply cont
  intro z v
  exact (decode z v).trans (congrArg some (specM_bind_run _ _ (run z v)))

theorem Advanced.csFence (d : DecoderState inst i s) {target : Addr} (canon : Canonical target)
    (msg : String) {act : Fx.Action Unit}
    (run : ∀ t : BusCpu, act.run t =
      (.ok (),{t with traceEventsRev := ("isa.memory",msg) :: t.traceEventsRev})) :
    Advanced op k target act := by
  intro decode
  let t : BusCpu := {afterFetches s k with Next_IP := target}
  refine Fx.success_replay op d t ⟨t.oracle,[msg],[]⟩ (.refl _) id (by intro _ hx; cases hx)
    canon ?_
  intro z v
  rw [decode z v,run]
  obtain ⟨_,_,_,_,rfl⟩ := v
  rfl

end forms

theorem csLdmxcsr (op : Opcode i s true c ip x n j keep) (d : DecoderState inst i s)
    (extra : OperandState s) (m : BitVec 2) (rm : BitVec 3) (hm : m ≠ 3) :
    Selected op k (Instructions.LDMXCSR_MEMd (BitVec.add ip 2#64) c m rm) := by
  unfold Instructions.LDMXCSR_MEMd
  refine Selected.address d hm (fun _ _ _ _ _ _ canon which => ?_)
  refine Selected.relative d extra which (fun _ _ hs => ?_)
  repeat apply Selected.branch d
  apply Selected.cr4 d
  apply Selected.cr0 d
  intro decode
  exact Fx.Selected.read (op := op) (N := 32) decode d hs (by unfold UserAccess.Width; decide)
    canon fun v => (Fx.Sets.next _).thenUniform fun _ => Fx.Uniform.ldmxcsr v

theorem csStmxcsrForm (op : Opcode i s true c ip x n j keep) (d : DecoderState inst i s)
    (extra : OperandState s) (m : BitVec 2) (rm : BitVec 3) (hm : m ≠ 3) :
    Selected op k (Instructions.STMXCSR_MEMd (BitVec.add ip 2#64) c m rm) := by
  unfold Instructions.STMXCSR_MEMd
  refine Selected.address d hm (fun _ _ _ _ _ _ canon which => ?_)
  refine Selected.relative d extra which (fun _ _ hs => ?_)
  repeat apply Selected.branch d
  apply Selected.cr4 d
  apply Selected.cr0 d
  apply Selected.next
  refine Advanced.csStep (Runtime.setSlice s.MXCSR 16 16 0) (fun z v => ?_) ?_
  · rw [csStmxcsr]
    obtain ⟨_,_,_,_,rfl⟩ := v
    rfl
  exact Advanced.store d hs canon (size := 32) (by unfold UserAccess.Width; decide) _ _ _

theorem csLfence (op : Opcode i s true c ip x n j keep) (d : DecoderState inst i s) :
    Selected op k (Instructions.LFENCE (BitVec.add ip 2#64) c) := by
  unfold Instructions.LFENCE
  repeat apply Selected.branch d
  apply Selected.next
  exact Advanced.csFence d (Canonical.next (op.low d) (k := 2) (by decide)) "lfence" csFenceL

theorem csMfence (op : Opcode i s true c ip x n j keep) (d : DecoderState inst i s) :
    Selected op k (Instructions.MFENCE (BitVec.add ip 2#64) c) := by
  unfold Instructions.MFENCE
  repeat apply Selected.branch d
  apply Selected.next
  exact Advanced.csFence d (Canonical.next (op.low d) (k := 2) (by decide)) "mfence" csFenceM

theorem csSfence (op : Opcode i s true c ip x n j keep) (d : DecoderState inst i s) :
    Selected op k (Instructions.SFENCE (BitVec.add ip 2#64) c) := by
  unfold Instructions.SFENCE
  repeat apply Selected.branch d
  apply Selected.next
  exact Advanced.csFence d (Canonical.next (op.low d) (k := 2) (by decide)) "sfence" csFenceS

section flush
open Kernel.Proofs.Direct.UserAccess

theorem csFeatureClflush (d : DecoderState inst i s) (k : Nat) :
    ∃ f : Bool, ∀ z, Prefix.Variant i s z →
      CPUID_CLFLUSH.run (afterFetches z k) = (.ok f,afterFetches z k) := by
  obtain ⟨f,r⟩ := d.hardware.machine.env.features s CPUID_CLFLUSH_Encoding
  refine ⟨f,fun z v => ?_⟩
  unfold CPUID_CLFLUSH
  exact readCPUIDFeature_run (reportsCPUFeature_of_sameControls (v.same k) r)

theorem csFlush (hp : ∃ e a, Kernel.Spec.Statement.EnvValid Kernel.Spec.Layout.c6iMetalLayout e ∧ inst = bindAt e a) (addr : Addr)
    (t : BusCpu) : (Cache.Flush_By_Address addr true : Fx.Action Unit).run t = (.ok (),t) := by
  obtain ⟨e,a,_,rfl⟩ := hp
  rfl

theorem csClflushRun {t : BusCpu} {seg : Segment} {off a : Addr}
    (hp : ∃ e a, Kernel.Spec.Statement.EnvValid Kernel.Spec.Layout.c6iMetalLayout e ∧ inst = bindAt e a)
    (h : UserState.Hardware inst i t) (holes : Holes t.external.ram)
    (backed : UserRun.SlotBacked t.external.ram i) (hs : SegmentOK seg off a) :
    (∃ e, DataFault e ∧ ∀ z, Prefix.Variant i t z →
      (Instructions.Operations.CLFLUSH seg off : Fx.Action Unit).run z = (.error e,afterFetches z 1)) ∨
    (∀ z, Prefix.Variant i t z →
      (Instructions.Operations.CLFLUSH seg off : Fx.Action Unit).run z = (.ok (),afterFetches z 1)) := by
  have w : Width 8 := by unfold Width; decide
  have pos : 0 < (logical t seg off 8).num_bytes := by
    change (0 : Int) < (↑(8/8 : Nat) : Int)
    decide
  have setup : ∀ z, Prefix.Variant i t z →
      (Instructions.Operations.CLFLUSH seg off : Fx.Action Unit).run z =
        (Translate_Logical_To_Linear (logical t seg off 8) .Normal_Alignment
          (afterFetches z 1).CS false >>= fun ln =>
          Translate_Linear_To_Physical.interpreted ln .Memory_Read >>= fun _ =>
          Cache.Flush_By_Address ln.linear_address true).run (afterFetches z 1) := by
    intro z v
    unfold Instructions.Operations.CLFLUSH
    refine (specM_bind_run _ _ (create z seg off w)).trans ?_
    rw [variantLogical v]
    exact specM_bind_run _ _ (show (get : Walk.Action BusCpu).run (afterFetches z 1) =
      (.ok (afterFetches z 1),afterFetches z 1) from rfl)
  have lin (z : BusCpu) (v : Prefix.Variant i t z) := by
    have hw := variantHardware h v
    have ht : Walk.Machine inst (afterFetches z 1) := hw.machine.transfer rfl
    exact linear ht hw.flat (logical t seg off 8) a hs pos .Normal_Alignment false
  rcases linearCases (logical t seg off 8) a .Normal_Alignment with ⟨e,fault,eq⟩ | eq
  · refine .inl ⟨e,fault,fun z v => ?_⟩
    rw [setup z v]
    have l := lin z v
    rw [eq] at l
    exact specM_bind_run_error _ _ l
  let l := linearize (logical t seg off 8) a
  have hu : User l := by
    refine ⟨?_,rfl⟩
    unfold Is_User_Mode_Access
    rw [show l.translation_cpl = 3 from h.cpl]
    rfl
  have tabs : Tables t.external.ram i := ⟨h.focus.tree,h.focus.boot,h.focus.devices,holes,backed⟩
  have go : ∀ z, Prefix.Variant i t z →
      (Instructions.Operations.CLFLUSH seg off : Fx.Action Unit).run z =
        (Translate_Linear_To_Physical.interpreted l .Memory_Read >>= fun _ =>
          Cache.Flush_By_Address l.linear_address true).run (afterFetches z 1) := by
    intro z v
    rw [setup z v]
    have ll := lin z v
    rw [eq] at ll
    exact specM_bind_run _ _ ll
  rcases tabs.access (n := 8/8) hu .Memory_Read rfl w.bounds.1 w.bounds.2.1 h.cpl with
      ⟨addr,reason,fail⟩ | ⟨p,_,_,run⟩
  · refine .inl ⟨_,pfFault addr .Memory_Read reason,fun z v => ?_⟩
    rw [go z v]
    exact specM_bind_run_error _ _ (fail _ (variantAttempt h v 1))
  · refine .inr fun z v => ?_
    rw [go z v,specM_bind_run _ _ (run _ (variantAttempt h v 1)),csFlush hp]

end flush

theorem csClflushForm (op : Opcode i s true c ip x n j keep) (d : DecoderState inst i s)
    (extra : OperandState s) (m : BitVec 2) (rm : BitVec 3) (hm : m ≠ 3) :
    Selected op k (Instructions.CLFLUSH_MEMmprefetch (BitVec.add ip 2#64) c m rm) := by
  unfold Instructions.CLFLUSH_MEMmprefetch
  refine Selected.address d hm (fun _ _ next _ _ l canon which => ?_)
  refine Selected.relative d extra which (fun _ _ hs => ?_)
  obtain ⟨f,cp⟩ := csFeatureClflush d l
  apply Selected.step f cp
  repeat apply Selected.branch d
  apply Selected.next
  intro decode
  have acc : UserAccess.AccessState inst i s := ⟨d.hardware,d.memory.holes,d.memory.slots i⟩
  have h := (acc.after l).next next
  let t : BusCpu := {afterFetches s l with Next_IP := next}
  rcases csClflushRun d.platform h.hardware h.holes h.backed hs with ⟨e,err,fail⟩ | ok
  · refine Fx.fault_replay op d.ready (afterFetches t 1) (Fx.noData (afterFetches t 1)) false
      (.refl _) id (Fx.noData_confined _ _) (dataStop err) fun z v => ?_
    rw [decode z v,fail _ (UserAccess.variantNext (UserAccess.variantAfter v l) next)]
    obtain ⟨_,_,_,_,rfl⟩ := v
    rfl
  · refine Fx.success_replay op d (afterFetches t 1) (Fx.noData (afterFetches t 1)) (.refl _) id
      (Fx.noData_confined _ _) canon fun z v => ?_
    rw [decode z v,ok _ (UserAccess.variantNext (UserAccess.variantAfter v l) next)]
    obtain ⟨_,_,_,_,rfl⟩ := v
    rfl

end Kernel.Proofs.Direct.UserInstr.FxMove
