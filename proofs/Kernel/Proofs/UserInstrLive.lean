import Kernel.Proofs.UserInstrPrivilege
import Kernel.Proofs.UserInstrFlags
import Kernel.Proofs.UserInstrReserved
import Kernel.Proofs.UserAccessStable
import Kernel.Proofs.UserAccessLow
import Kernel.Proofs.Instruction
import Kernel.Proofs.UserRunFinish
import Kernel.Proofs.UserRunMemory

namespace Kernel.Proofs.Direct.UserInstr
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Layout
open Kernel.Spec.Execution Kernel.Spec.Statement
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

structure DecoderState (inst : Bindings) (i : Fin 16) (s : BusCpu) : Prop where
  ready : FullReady s
  hardware : UserState.Hardware inst i s
  memory : UserRun.UserMemory s.external.ram
  syscall : SysTransition.Installed s
  xcr : s.XCR0 = 1
  vm : s.VMX_Operation_Mode = .Outside_VMX_Operation
  ldtr : s.LDTR = mkNullSeg false
  platform : ∃ e a, EnvValid c6iMetalLayout e ∧ inst = bindAt e a

variable {i : Fin 16} {s : BusCpu} {a : PlatformState} {e : PlatformEnv}

theorem DecoderState.ofSlot (slot : UserState.OnSlot i a) (env : EnvValid c6iMetalLayout e)
    (memory : UserRun.UserMemory a.cpu.external)
    (ready : FullReady (UserRun.fetchInput (input e a))) :
    DecoderState (bindAt e a) i (UserRun.fetchInput (input e a)) := by
  have hw := slot.hardware env
  have m := hw.machine
  have d := hw.tables
  have f := m.toFirmware
  refine ⟨ready,⟨hw.root,⟨⟨f.cr0,f.pat,f.deft,f.fixed,f.base,f.mask⟩,
    m.env,m.cr4,m.nxe,m.lme,m.lma,m.cr3⟩,hw.focus,⟨d.gdtr,d.idtr,d.tr,d.ldtr,d.installed⟩,
    hw.flat,hw.cpl,hw.debug⟩,memory,⟨?_,slot.system.star,slot.system.lstar,slot.system.fmask⟩,
    slot.system.xcr0,slot.user.vmx,slot.system.ldtr,⟨e,a,env,rfl⟩⟩
  change a.cpu.IA32_EFER.SCE = 1
  rw [slot.system.efer] <;> rfl

variable [inst : Bindings]

theorem DecoderState.time (d : DecoderState inst i s) : ∃ tick, ReadsTime inst tick := by
  obtain ⟨e,a,_,eq⟩ := d.platform
  exact ⟨a.tsc,eq.symm ▸ (show ReadsTime (bindAt e a) a.tsc from rfl)⟩

theorem DecoderState.mode (d : DecoderState inst i s) : Prefix.Mode s := by
  refine ⟨d.hardware.flat,d.hardware.machine.lma,?_⟩
  rw [d.hardware.machine.cr0]
  exact ⟨rfl,rfl⟩

theorem DecoderState.code (d : DecoderState inst i s) : CodeOK s s := by
  have h := d.ready.ready.codeOK 0
  rwa [afterFetches_zero] at h

theorem DecoderState.bytes (d : DecoderState inst i s) : Prefix.Bytes i s :=
  UserAccess.fetch8 d.hardware d.code d.memory.holes (d.memory.slots i)

theorem DecoderState.delivery (d : DecoderState inst i s) : UserFault.Ready inst i s :=
  UserFault.Ready.ofHardware d.hardware d.memory.installed d.memory.trap d.ready.ready.active d.vm
    d.ready.ready.stack d.ready.ready.descriptor d.ready.ready.csStack d.ready.ready.code.code
    d.ready.ready.code.data

def firstPrimary : List (BitVec 8) :=
  reservedPrimary ++ omittedPrimary ++ [0xf5,0xf8,0xf9,0xfc,0xfd] ++ [0xf4,0xfa,0xfb]

def firstEscape : List (BitVec 8) :=
  reservedEscape ++ omittedEscape ++ guardedEscape ++ [0x05,0x06]

variable {c : Instruction_Context} {ip : Addr} {x : BitVec 8} {n j : Nat} {keep : Bool}

theorem Opcode.low {esc : Bool} (op : Opcode i s esc c ip x n j keep)
    (d : DecoderState inst i s) : ip.toNat < 2^46 :=
  UserAccess.fetch8_low d.hardware d.code d.memory.holes (d.memory.slots i)
    n ip x (congrArg Prod.fst (op.read s (.self i s)))

theorem Opcode.clearNonString {esc : Bool} (op : Opcode i s esc c ip x n j keep)
    (d : DecoderState inst i s) (clear : scanPreservesRepeat x c = false) : keep = false := by
  cases eq : keep with
  | false => rfl
  | true =>
    obtain ⟨b,⟨k,seen⟩,yes⟩ := op.origin eq
    have same := UserAccess.fetch8_stable d.hardware d.code d.memory.holes (d.memory.slots i)
      k n ip b x seen (congrArg Prod.fst (op.read s (.self i s)))
    rw [same,clear] at yes
    contradiction

theorem Opcode.primary (op : Opcode i s false c ip x n j keep)
    (d : DecoderState inst i s) (low : ip.toNat < 2^46) (member : x ∈ firstPrimary) : PathReplay i s := by
  have hw := d.hardware.machine
  simp only [firstPrimary,List.mem_append] at member
  rcases member with ((res | gap) | flag) | priv
  · exact (op.reserved0 d.ready d.mode res).path
  · exact (op.omitted0 d.ready d.mode hw.env gap).path
  · exact (op.flags d.ready d.mode hw.env low flag).path
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at priv
    rcases priv with rfl | rfl | rfl
    · exact (op.hlt d.ready d.mode hw.env d.vm).path
    · exact op.cli d.ready d.mode hw
    · exact op.sti d.ready d.mode hw

theorem Opcode.escape (op : Opcode i s true c ip x n j keep)
    (d : DecoderState inst i s) (member : x ∈ firstEscape) : PathReplay i s := by
  have hw := d.hardware.machine
  simp only [firstEscape,List.mem_append] at member
  rcases member with ((res | gap) | guard) | priv
  · exact (op.reserved1 d.ready d.mode res).path
  · exact (op.omitted1 d.ready d.mode hw.env d.bytes gap).path
  · exact (op.guarded d.ready d.mode hw.env d.bytes guard).path
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at priv
    rcases priv with rfl | rfl
    · exact (op.syscall d.ready hw d.syscall).path
    · exact (op.clts d.ready d.mode hw).path

theorem DecoderState.reduce (d : DecoderState inst i s) :
    PathReplay i s ∨ ∃ esc c ip x n j keep,
      Opcode i s esc c ip x n j keep ∧ x ∉ (if esc then firstEscape else firstPrimary) := by
  have first := dispatch d.ready d.mode d.hardware.machine.env d.xcr d.bytes
  rcases selectOpcode d.ready d.bytes first with done | ⟨esc,c,ip,x,n,j,keep,op⟩
  · exact .inl done.path
  by_cases mem : x ∈ (if esc then firstEscape else firstPrimary)
  · left
    cases esc
    · exact op.primary d (op.low d) mem
    · exact op.escape d mem
  · exact .inr ⟨esc,c,ip,x,n,j,keep,op,mem⟩

end Kernel.Proofs.Direct.UserInstr
