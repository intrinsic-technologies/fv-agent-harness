import Kernel.Proofs.PrepRamEncoded
import Kernel.Proofs.PrepNmiControl
import Kernel.Proofs.ByteMoves
import Kernel.Proofs.PrepNmiBase

namespace Kernel.Proofs.Direct.PrepJoin.Seg
open X86 X86.Machine X86.Helpers X86Proofs Kernel.Spec Kernel.Spec.Layout
open Kernel.Spec.Platform Kernel.Spec.Statement
open scoped X86.Machine.Hardware Kernel.Proofs.Direct.PrepRam X86.Runtime.Syntax
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1600000

theorem source (v : BitVec 16) : Instructions.Operations.MOV_to_SEG 16 v = .ok v := by
  change Except.ok (v.extractLsb' 0 16) = _
  rw [BitVec.extractLsb'_eq_self]

section
variable {σ : Type} {s t : X86.State σ} [PhysicalMemory σ] [inst : Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ]

theorem dispatch (ip : Addr) (ctx : Instruction_Context) (rex : ctx.rex2_prefix_present = false)
    (fetch : (Mem_Fetch ip 8).run s = (.ok 0x8e,t)) (mode : In64BitMode t) :
    (Decode_Legacy_0 ip ctx).run s = some ((Decode_Legacy_0_Opcode_8E ip ctx).run t) := by
  unfold Decode_Legacy_0
  rw [ite_eq_right (fun h => Bool.false_ne_true (rex.symm.trans h))]
  rw [partialSpecM_liftTotal_bind_run _ _ fetch,partialSpecM_liftTotal_bind_run _ _ mode]
  rfl

omit events in
theorem select (ip : Addr) (ctx : Instruction_Context) (m : BitVec 8)
    (reg : m.extractLsb' 6 2 = 3) (mode : In64BitMode t) (features : DecoderFeatures t)
    (fetch : (Mem_Fetch (BitVec.add ip 1#64) 8).run s = (.ok m,t)) :
    (Decode_Legacy_0_Opcode_8E ip ctx).run s =
      (Instructions.MOV_SEG_GPR16 (BitVec.add ip 2#64) ctx
        (m.extractLsb' 3 3) (m.extractLsb' 0 3)).run t := by
  have pick : Select_Legacy_0_Opcode_8E ctx true m = .ok 1 := by
    simp [Select_Legacy_0_Opcode_8E,x86_runtime,pure,Except.pure,reg,HAnd.hAnd,AndOp.and,strictAnd]
  unfold Decode_Legacy_0_Opcode_8E
  decode_modrm_form s t ip fetch mode features pick

def bytes (r : BitVec 3) : List UInt8 := [0x8e,modrmRegs r 0]

theorem decode [MemoryModel σ] (h : IRQ.Armed s) (r : BitVec 3)
    (code : BytesAt s s.RIP (bytes r)) (low : s.RIP.toNat + 2 ≤ memoryLimit σ) :
    (Decode_Legacy_0 s.RIP (legacyContext s.DS)).run (afterFetches (beforeFetch s) 1) =
      some ((Instructions.MOV_SEG_GPR16 (BitVec.add s.RIP 2#64) (legacyContext s.DS) r 0).run
        (afterFetches (beforeFetch s) 3)) := by
  let m := modrmRegs r 0
  let c := legacyContext s.DS
  have exec := IRQ.Library.X86Proofs.decodeLegacy0_run_of_modrm_at s h
    (bytes r) 0 0x8e m code low rfl rfl (by decide) c _ _
    (fun a u hf hm => dispatch _ c rfl hf hm)
    (fun a u hf hm fd => select _ c m.toBitVec (modrmMod_modrmRegs r 0) hm fd hf)
  rw [show BitVec.add s.RIP (BitVec.ofNat 64 0) = s.RIP from BitVec.add_zero _] at exec
  change (Decode_Legacy_0 s.RIP c).run (afterFetches (beforeFetch s) 1) =
    some ((Instructions.MOV_SEG_GPR16 (BitVec.add s.RIP 2#64) c
      (modrmReg (modrmRegs r 0)) (modrmRm (modrmRegs r 0))).run
        (afterFetches (beforeFetch s) 3)) at exec
  rwa [modrmReg_modrmRegs,modrmRm_modrmRegs] at exec

def fetched (s : X86.State σ) : X86.State σ :=
  {afterFetches (beforeFetch s) 3 with Next_IP := BitVec.add s.RIP 2#64}

omit events in
theorem form (mode : In64BitMode s) (ip : Addr) (ds : Segment) (r : BitVec 3)
    (index : Is_Valid_Segment_Index r true = .ok true) (v : BitVec 16)
    (ax : s.GPR[0].setWidth 16 = v) :
    (Instructions.MOV_SEG_GPR16 ip (legacyContext ds) r 0).run s =
      (Write_Segment r v).run {s with Next_IP := ip} := by
  have read : (Read_GPR 0 16).run s = (.ok v,s) :=
    (readGPR16_run s 0 mode).trans (congrArg (fun x => (Except.ok x,s)) ax)
  unfold Instructions.MOV_SEG_GPR16
  spec_run [Read_GPR => read, Is_Valid_Segment_Index => index,
    Instructions.Operations.MOV_to_SEG => source v]

theorem issue [MemoryModel σ] (h : IRQ.Armed s) (r : BitVec 3)
    (code : BytesAt s s.RIP (bytes r)) (low : s.RIP.toNat + 2 ≤ memoryLimit σ)
    (index : Is_Valid_Segment_Index r true = .ok true)
    (v : BitVec 16) (ax : s.GPR[0].setWidth 16 = v)
    (write : (Write_Segment r v).run (fetched s) = (.ok (),t))
    (mode : In64BitMode t) (clear : t.Repeat_String_Operation = false) :
    X86.Machine.step s translation events = some (.next (finishStep t)) := by
  have m : In64BitMode (afterFetches (beforeFetch s) 3) :=
    in64BitMode_of_flatCode64 h.cpu.cs h.cpu.efer.lma
  have run := decode h r code low
  rw [form m _ _ _ index v ax] at run
  have final := run.trans (congrArg some write)
  apply eq_of_finishDecoded (fun u : X86.State σ => some (StepResult.next (finishStep u))) clear
  exact IRQ.Library.X86Proofs.step_none_legacy0 s t h 0x8e [modrmRegs r 0]
    (legacyOpcode_of_check _ ⟨by decide,by decide⟩) code low final mode

structure Role (seg : Segment) (is64 : Bool) : Prop where
  stack : seg.is_stack = some false
  code : seg.is_code = some false
  wide : seg.is_64bit_mode_data_segment = some is64

omit events in
theorem loadNull (mode : Current_Mode.run s = (.ok .IA32e_Mode,s))
    {seg : Segment} {wide : Bool}
    (role : Role seg wide) :
    (Load_Data_Segment 0 seg s.RFLAGS false).run s = (.ok (mkNullSeg wide),s) := by
  have stack : (Runtime.readInitialized seg.is_stack : Runtime.SpecM X86.Exception (X86.State σ) Bool).run s =
      (.ok false,s) := by rw [role.stack]; rfl
  have code : (Runtime.readInitialized seg.is_code : Runtime.SpecM X86.Exception (X86.State σ) Bool).run s =
      (.ok false,s) := by rw [role.code]; rfl
  have null : Null_Segment seg = .ok (mkNullSeg wide) := by
    change Except.ok (nullDataSegment seg) = _
    unfold nullDataSegment
    rw [role.stack,role.code,role.wide]
    rfl
  unfold Load_Data_Segment
  spec_bind_with stack
  spec_bind_with code
  spec_bind_rfl
  spec_bind_with mode
  spec_bind_with (liftM_run_of_ok (show Is_Null_Segment_Selector 0 = .ok true from rfl) s)
  spec_bind_with (liftM_run_of_ok null s)
  rfl

inductive DataReg | ds | es | fs | gs

namespace DataReg

def index : DataReg → BitVec 3
  | .ds => 3 | .es => 0 | .fs => 4 | .gs => 5

def pc : DataReg → Addr
  | .ds => 0x2001e2 | .es => 0x2001e4 | .fs => 0x2001e6 | .gs => 0x2001e8

def ready (d : DataReg) (s : X86.State σ) : Prop :=
  match d with
  | .ds => Role s.DS false
  | .es => Role s.ES false
  | .fs => Role s.FS true
  | .gs => Role s.GS true

def setNull (d : DataReg) (s : X86.State σ) : X86.State σ :=
  match d with
  | .ds => {s with DS := mkNullSeg false}
  | .es => {s with ES := mkNullSeg false}
  | .fs => {s with FS := mkNullSeg true}
  | .gs => {s with GS := mkNullSeg true}

omit events in
theorem write (d : DataReg) (mode : Current_Mode.run s = (.ok .IA32e_Mode,s))
    (role : d.ready s) :
    (Write_Segment d.index 0).run s = (.ok (),d.setNull s) := by
  cases d <;> unfold Write_Segment <;> simp only [ready] at role <;>
    (spec_run [Load_Data_Segment => loadNull mode role, X86.DS.assign => rfl, X86.ES.assign => rfl,
      X86.FS.assign => rfl, X86.GS.assign => rfl])

def result (d : DataReg) (s : X86.State σ) := finishStep (d.setNull (fetched s))

theorem step [MemoryModel σ] (d : DataReg) (h : IRQ.Armed s)
    (code : BytesAt s s.RIP (bytes d.index)) (low : s.RIP.toNat + 2 ≤ memoryLimit σ)
    (ax : s.GPR[0].setWidth 16 = 0) (role : d.ready s) :
    X86.Machine.step s translation events = some (.next (d.result s)) := by
  have cr0 := MemoryModel.fetchReady_cr0 (MemoryModel.modelReady_fetchReady h.model)
  have mode := currentMode_run (fetched s) cr0 h.cpu.efer.lma
  have ready' : d.ready (fetched s) := by cases d <;> exact role
  refine issue h d.index code low ?_ 0 ax (d.write mode ready') ?_ ?_
  · cases d <;> rfl
  · cases d <;> exact in64BitMode_of_flatCode64 h.cpu.cs h.cpu.efer.lma
  · cases d <;> exact h.ready.repeatClear

end DataReg
end

theorem DataReg.encoded (d : DataReg) : Encoded d.pc (bytes d.index) := by cases d <;> decide +kernel

variable [inst : Bindings] {s : RamState}

omit inst in
theorem stack_encoded : Encoded 0x2001de (bytes 2) := by decide +kernel

def readDescriptor (s : RamState) : RamState :=
  {s with
    oracle := oracleSkip s.oracle 336
    traceEventsRev := ("isa.memory","load") :: s.traceEventsRev}

def block (s : RamState) : RamState :=
  {readDescriptor s with
    SS := DescriptorRead.kss
    Event_Blocked := {s.Event_Blocked with MOVSS_BLOCKING := true}}

theorem writeStack (ring : s.CPL = 0) (free : s.Event_Blocked.MOVSS_BLOCKING = false)
    (load : (Load_Stack_Segment 0x10 s.SS 0 s.RFLAGS true).run s =
      (.ok DescriptorRead.kss,readDescriptor s)) :
    (Write_Segment 2 0x10).run s = (.ok (),block s) := by
  unfold Write_Segment
  iterate 3 spec_bind_with (get_run s)
  rw [ring]
  spec_bind_with load
  spec_bind_rfl
  spec_bind_rfl
  change (Except.ok (),{readDescriptor s with
    SS := DescriptorRead.kss
    Event_Blocked := {s.Event_Blocked with MOVSS_BLOCKING := !s.Event_Blocked.MOVSS_BLOCKING}}) = _
  rw [free]
  rfl

def stackResult (s : RamState) := finishStep (block (fetched s))

theorem stack_step (h : IRQ.Armed s) (code : BytesAt s s.RIP (bytes 2))
    (ip : s.RIP = 0x2001de) (ax : s.GPR[0].setWidth 16 = 0x10)
    (load : (Load_Stack_Segment 0x10 s.SS 0 s.RFLAGS true).run (fetched s) =
      (.ok DescriptorRead.kss,readDescriptor (fetched s))) :
    X86.Machine.step s = some (.next (stackResult s)) := by
  have core : PrepRam.Core inst s := h.model
  exact issue h 2 code (by rw [ip,PrepRam.limit]; decide) rfl 0x10 ax
    (writeStack (s := fetched s) core.priv h.ready.movss load)
    (in64BitMode_of_flatCode64 h.cpu.cs h.cpu.efer.lma) h.ready.repeatClear

variable [Kernel.Proofs.NetworkConfig]

theorem movSS (h : IRQ.Armed s) (im : Immutable s.external)
    (ctx : PrepNmi.Context true s) (ip : s.RIP = 0x2001de)
    (ax : s.GPR[0].setWidth 16 = 0x10) :
    X86.Machine.step s = some (.next (stackResult s)) := by
  have core : PrepRam.Core inst s := h.model
  have hc : PrepRam.Core inst (fetched s) := core.transfer_eq rfl rfl
  have hd : PrepNmi.Tables true (fetched s) := ctx.tables.transfer_eq rfl rfl
  exact stack_step h (PrepRam.encodedAt im (by rw [ip]; exact stack_encoded)) ip ax
    (PrepNmi.loadStack hc hd ctx.ss s.RFLAGS)

theorem DataReg.retire (d : DataReg) (h : IRQ.Armed s) (im : Immutable s.external)
    (ip : s.RIP = d.pc) (ax : s.GPR[0].setWidth 16 = 0) (role : d.ready s) :
    X86.Machine.step s = some (.next (d.result s)) := by
  refine d.step h (PrepRam.encodedAt im (by rw [ip]; exact d.encoded)) ?_ ax role
  rw [ip,PrepRam.limit]
  cases d <;> decide

end Kernel.Proofs.Direct.PrepJoin.Seg
