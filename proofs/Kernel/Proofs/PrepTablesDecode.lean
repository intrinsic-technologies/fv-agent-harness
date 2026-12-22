import Kernel.Proofs.ClockRead
import Kernel.Proofs.PrepRam

namespace Kernel.Proofs.Direct.PrepTables

open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Statement
open scoped X86.Machine.Hardware Kernel.Proofs.Direct.PrepRam

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

inductive Op where
  | lgdt | ltr | lldt | lidt

def Op.pc : Op → Addr
  | .lgdt => 0x2001f1
  | .ltr => 0x200251
  | .lldt => 0x200257
  | .lidt => 0x2002df

def Op.opcode : Op → UInt8
  | .lgdt | .lidt => 1
  | .ltr | .lldt => 0

def Op.modrm : Op → UInt8
  | .lgdt => 0x15
  | .ltr => 0xd8
  | .lldt => 0xd0
  | .lidt => 0x1d

def Op.disp : Op → List UInt8
  | .lgdt => [0x90,0xc0,0,0]
  | .lidt => [0xb2,0xbf,0,0]
  | .ltr | .lldt => []

def Op.bytes (op : Op) := 0x0f :: op.opcode :: op.modrm :: op.disp

theorem Op.encoded (op : Op) : Encoded op.pc op.bytes := by
  cases op <;> decide +kernel

abbrev Cpu := X86.State Ram
abbrev Action (α : Type) := X86.Runtime.SpecM X86.Exception Cpu α

variable [inst : Bindings] {s t : Cpu}

noncomputable def Op.decode (op : Op) (ip : Addr) (ds : Segment) : Action Unit :=
  match op with
  | .lgdt | .lidt => Decode_Legacy_1_Opcode_01 ip (legacyContext ds)
  | .ltr | .lldt => Decode_Legacy_1_Opcode_00 ip (legacyContext ds)

noncomputable def Op.execute (op : Op) (ds : Segment) : Action Unit :=
  match op with
  | .lgdt => Instructions.LGDT_MEMs64 0x2001f4 (legacyContext ds) 0 5
  | .ltr => Instructions.LTR_GPR16 0x200254 (legacyContext ds) 0
  | .lldt => Instructions.LLDT_GPR16 0x20025a (legacyContext ds) 0
  | .lidt => Instructions.LIDT_MEMs64 0x2002e2 (legacyContext ds) 0 5

theorem Op.dispatch (op : Op) (ip : Addr) (ds : Segment)
    (f : (Mem_Fetch ip 8).run s = (.ok op.opcode.toBitVec,t)) (md : In64BitMode t) :
    (Decode_Legacy_1 ip (legacyContext ds)).run s = some ((op.decode ip ds).run t) := by
  unfold Decode_Legacy_1
  have rex2 : (legacyContext ds).rex2_prefix_present = false := rfl
  rw [ite_eq_right (fun h => Bool.false_ne_true (rex2.symm.trans h))]
  rw [partialSpecM_liftTotal_bind_run _ _ f,partialSpecM_liftTotal_bind_run _ _ md]
  cases op <;> rfl

theorem Op.select (op : Op) (ds : Segment)
    (f : (Mem_Fetch (BitVec.add op.pc 2#64) 8).run s = (.ok op.modrm.toBitVec,t))
    (md : In64BitMode t) :
    (op.decode (BitVec.add op.pc 1#64) ds).run s = (op.execute ds).run t := by
  cases op
  all_goals
    simp only [Op.decode]
    first | unfold Decode_Legacy_1_Opcode_01 | unfold Decode_Legacy_1_Opcode_00
    spec_bind_rfl
    spec_bind_with f
    spec_bind_with md
    spec_bind_rfl!
    spec_bind_rfl
    exact specM_bind_pure_unit_run _ t

def fetched (s : Cpu) (n : Nat) : Cpu := afterFetches (beforeFetch s) n

theorem Op.step (op : Op) (h : IRQ.Armed s) (pc : s.RIP = op.pc)
    (bytes : BytesAt s s.RIP op.bytes) (low : s.RIP.toNat + op.bytes.length ≤ memoryLimit Ram)
    (run : (op.execute s.DS).run (fetched s 4) = (.ok (),t))
    (md : In64BitMode t) :
    X86.Machine.step s = some (.next (finishStep (finishDecoded false t))) := by
  have hf := MemoryModel.modelReady_fetchReady (s := s) h.model
  have code : BytesAt (beforeFetch s) (beforeFetch s).RIP op.bytes := bytes
  have f1 : (Mem_Fetch (BitVec.add s.RIP 1#64) 8).run (fetched s 2) =
      (.ok op.opcode.toBitVec,fetched s 3) :=
    memFetch_run_of_bytesAt (beforeFetch s) 2 hf code low 1 (by cases op <;> decide) (by decide)
  have f2 : (Mem_Fetch (BitVec.add s.RIP 2#64) 8).run (fetched s 3) =
      (.ok op.modrm.toBitVec,fetched s 4) :=
    memFetch_run_of_bytesAt (beforeFetch s) 3 hf code low 2 (by cases op <;> decide) (by decide)
  have m : ∀ n, In64BitMode (fetched s n) :=
    fun _ => in64BitMode_of_flatCode64 h.cpu.cs h.cpu.efer.lma
  have d := op.dispatch _ s.DS f1 (m 3)
  rw [pc] at f2
  have sel := op.select s.DS f2 (m 4)
  rw [← pc] at sel
  have dec := d.trans (congrArg some (sel.trans run))
  exact IRQ.Library.X86Proofs.step_none_legacy1 s t h op.opcode (op.modrm :: op.disp)
    (by cases op <;> decide) bytes low dec md

end Kernel.Proofs.Direct.PrepTables
