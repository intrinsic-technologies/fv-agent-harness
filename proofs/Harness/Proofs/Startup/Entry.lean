import Kernel.Spec.Machine.Virtual
import X86Proofs.Program.ReadWrite.Stack
import Kernel.Spec.World
import X86Proofs.Instructions.Cld.Generated.Flags.Triple
import X86Proofs.Instructions.MovLoad.Triple
import X86Proofs.Instructions.Lea.Triple
import X86Proofs.Instructions.And.Generated.Imm8.Triple
import X86Proofs.Instructions.Call.Triple
import X86Proofs.Instructions.Movsxd.Generated.RR32.Triple
import X86Proofs.Instructions.Mov.Triple

set_option autoImplicit false
namespace JobChannel.Startup
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs

def clear : List UInt8 := [0xfc]
def load : List UInt8 := [0x48,0x8b,0x3c,0x24]
def vector : List UInt8 := [0x48,0x8d,0x74,0x24,0x08]
def round : List UInt8 := [0x48,0x83,0xe4,0xf0]
def call : List UInt8 := [0xe8,0x0d,0,0,0]
def status : List UInt8 := [0x48,0x63,0xf8]
def number : List UInt8 := [0xb8,25,0,0,0]
def trap : List UInt8 := [0x0f,0x05,0x0f,0x0b]
def bytes := clear ++ load ++ vector ++ round ++ call ++ status ++ number ++ trap

abbrev argcMode : AddrMode := .sib 4 none 0 .none
abbrev argvMode : AddrMode := .sib 4 none 0 (.d8 8)
def align (sp : BitVec 64) := sp &&& 0xfffffffffffffff0

private theorem rex : RexWPrefix (0x48 : UInt8).toBitVec := by
  unfold RexWPrefix
  decide

private theorem validArgc : argcMode.Valid := by unfold argcMode AddrMode.Valid; decide
private theorem validArgv : argvMode.Valid := by unfold argvMode AddrMode.Valid; decide

variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]

def stepTo (s t : X86.State σ) : Prop :=
  X86.Machine.step s translation events = some (.next t)

theorem entry_clears_df (s : X86.State σ) (ready : ReadyToStep s)
    (code : CodeIn (codeRange entry clear) s) (pc : s.RIP = entry) :
    ∃ t, stepTo s t ∧ ReadyToStep t ∧ t.RIP = entry + 1#64 ∧ dfBit t.RFLAGS = 0 ∧
      stackPtr t = stackPtr s ∧ t.external = s.external := by
  obtain ⟨t,h,r,e⟩ := cld_effect_step entry s ready code pc
  have keep := cld_effect_exact entry s ready code pc t h
  exact ⟨t,h,r,e.rip,e.writes,e.agrees.agree (.reg 4) (by simp) rfl,keep⟩

theorem exit_setup (s : X86.State σ) (ready : ReadyToStep s) (pc : s.RIP = returnPc)
    (code : CodeIn (codeRange returnPc status) s)
    (next : CodeIn (codeRange (entry+22) number) s) :
    ∃ t u, stepTo s t ∧ stepTo t u ∧ ReadyToStep u ∧ u.RIP = exitPc ∧
      (Operand.reg 0 : Operand 64).read u = 25 ∧
      (Operand.reg 7 : Operand 64).read u = ((Operand.reg 0 : Operand 32).read s).signExtend 64 ∧
      u.external = s.external := by
  obtain ⟨t,h,r,e⟩ := movsxd_r64_r32_effect_step returnPc 0x48 rex 0xf8 rfl s ready code pc
  have eq : t.external = s.external :=
    movsxd_r64_r32_effect_exact returnPc 0x48 rex 0xf8 rfl s ready code pc t h
  have tpc : t.RIP = entry+22#64 := e.rip
  have loaded := CodeIn.of_external_eq eq next
  obtain ⟨u,hu,ru,eu⟩ :=
    mov_r32_imm32_effect_step (entry+22) 0xb8 (by decide) 25 t r loaded tpc
  have eq' : u.external = t.external :=
    mov_r32_imm32_effect_exact (entry+22) 0xb8 (by decide) 25 t r loaded tpc u hu
  have keep : (Operand.reg 7 : Operand 64).read u = (Operand.reg 7 : Operand 64).read t :=
    eu.agrees.agree (.reg 7) (by change _ ∉ [Component.reg 0,.rip]; decide) rfl
  exact ⟨t,u,h,hu,ru,eu.rip,eu.writes,Eq.trans keep e.writes,eq'.trans eq⟩

variable [DataModel σ] [StackModel σ]

theorem call_main (s : X86.State σ) (ready : ReadyToStep s) (pre : DataPushPre (entry+14) s)
    (code : CodeIn (codeRange (entry+14) call) s) (target : mainPc.toNat < memoryLimit σ) :
    ∃ t, stepTo s t ∧ ReadyToStep t ∧ t.RIP = mainPc ∧ stackPtr t = pushAddr s ∧
      (Operand.mem (pushAddr s) : Operand 64).read t = returnPc ∧
      (Operand.reg 7 : Operand 64).read t = (Operand.reg 7 : Operand 64).read s ∧
      (Operand.reg 6 : Operand 64).read t = (Operand.reg 6 : Operand 64).read s ∧
      dfBit t.RFLAGS = dfBit s.RFLAGS := by
  obtain ⟨t,h,r,e⟩ := call_rel32_effect_step_data (σ := σ) (entry+14) 13 target s ready code pre
  exact ⟨t,h,r,e.rip,e.writes.1,e.writes.2,e.agrees.agree (.reg 7) (by simp [callEffect, pushEffect, Effect.components]) rfl,
    e.agrees.agree (.reg 6) (by simp [callEffect, pushEffect, Effect.components]) rfl,
    e.agrees.agree .df (by simp [callEffect, pushEffect, Effect.components]) rfl⟩

omit [DataModel σ] [StackModel σ] in
private theorem loaded {s : X86.State σ} (ok : CodeIn (codeRange entry bytes) s)
    (off : Nat) (chunk : List UInt8) (eq : (bytes.drop off).take chunk.length = chunk) :
    CodeIn (codeRange (entry + BitVec.ofNat 64 off) chunk) s :=
  CodeIn.mono (codeRange_mem_of_drop off eq) ok

omit [Bindings] translation events [MemoryModel σ] [DataModel σ] [StackModel σ] in
private theorem argc_address (s : X86.State σ) (ip : BitVec 64) :
    argcMode.addr s ip = stackPtr s := by
  change stackPtr s + 0#64 = _
  simp

theorem enter_main_store (s : X86.State σ) (ready : ReadyToStep s) (pc : s.RIP = entry)
    (code : CodeIn (codeRange entry bytes) s)
    (readable : DataReadable s (stackPtr s) 8)
    (writable : DataWritable s (align (stackPtr s) - 8) 8)
    (target : mainPc.toNat < memoryLimit σ) :
    ∃ a b c d t, stepTo s a ∧ stepTo a b ∧ stepTo b c ∧ stepTo c d ∧ stepTo d t ∧
      ReadyToStep t ∧ t.RIP = mainPc ∧ dfBit t.RFLAGS = 0 ∧
      stackPtr t = align (stackPtr s) - 8 ∧
      (Operand.mem (stackPtr t) : Operand 64).read t = returnPc ∧
      (Operand.reg 7 : Operand 64).read t = (Operand.mem (stackPtr s) : Operand 64).read s ∧
      (Operand.reg 6 : Operand 64).read t = stackPtr s + 8 ∧
      t.external = memStore s.external (align (stackPtr s) - 8) returnPc := by
  obtain ⟨a,sa,ra,pa,dfa,spa,ma⟩ := entry_clears_df s ready (loaded code 0 clear rfl) pc
  have ca := CodeIn.of_external_eq ma (loaded code 1 load rfl)
  have pre : DataLoadPre (entry+1) (fun t => argcMode.addr t (entry+5)) 8 a :=
    ⟨pa,by rw [argc_address,spa]; exact readable.of_external_eq ma⟩
  obtain ⟨b,sb,rb,eb⟩ :=
    mov_r64_m64_effect_step_data (entry+1) 0x48 rex 7 argcMode validArgc rfl rfl a ra ca pre
  have mb : b.external = a.external :=
    mov_r64_m64_effect_exact_data (entry+1) 0x48 rex 7 argcMode validArgc rfl rfl a ra ca pre b sb
  have dfb : dfBit b.RFLAGS = dfBit a.RFLAGS :=
    eb.agrees.agree .df (by change _ ∉ [Component.reg 7,.rip]; decide) rfl
  have spb : stackPtr b = stackPtr a :=
    eb.agrees.agree (.reg 4) (by change _ ∉ [Component.reg 7,.rip]; decide) rfl
  have argc : (Operand.reg 7 : Operand 64).read b =
      (Operand.mem (argcMode.addr a (entry+5)) : Operand 64).read a := eb.writes
  rw [argc_address, spa] at argc
  have cb := CodeIn.of_external_eq (mb.trans ma) (loaded code 5 vector rfl)
  obtain ⟨c,sc,rc,ec⟩ :=
    lea_r64_effect_step (entry+5) 0x48 rex 6 argvMode validArgv rfl rfl b rb cb eb.rip
  have mc : c.external = b.external :=
    lea_r64_effect_exact (entry+5) 0x48 rex 6 argvMode validArgv rfl rfl b rb cb eb.rip c sc
  have dfc : dfBit c.RFLAGS = dfBit b.RFLAGS := ec.agrees.agree .df (by simp) rfl
  have spc : stackPtr c = stackPtr b := ec.agrees.agree (.reg 4) (by simp; decide) rfl
  have argc' : (Operand.reg 7 : Operand 64).read c = (Operand.reg 7 : Operand 64).read b :=
    ec.agrees.agree (.reg 7) (by simp; decide) rfl
  have argv : (Operand.reg 6 : Operand 64).read c = stackPtr b + 8 := ec.writes
  have cc := CodeIn.of_external_eq (mc.trans (mb.trans ma)) (loaded code 10 round rfl)
  obtain ⟨d,sd,rd,ed⟩ :=
    and_r64_imm8_effect_step (entry+10) 0x48 0xe4 0xf0 rex rfl rfl c rc cc ec.rip
  have md : d.external = c.external :=
    and_r64_imm8_effect_exact (entry+10) 0x48 0xe4 0xf0 rex rfl rfl c rc cc ec.rip d sd
  have dfd : dfBit d.RFLAGS = dfBit c.RFLAGS :=
    ed.agrees.agree .df (by change _ ∉ [Component.reg 4,.flags,.rip]; decide) rfl
  have spd : stackPtr d = align (stackPtr c) := ed.writes
  have argc'' : (Operand.reg 7 : Operand 64).read d = (Operand.reg 7 : Operand 64).read c :=
    ed.agrees.agree (.reg 7) (by change _ ∉ [Component.reg 4,.flags,.rip]; decide) rfl
  have argv' : (Operand.reg 6 : Operand 64).read d = (Operand.reg 6 : Operand 64).read c :=
    ed.agrees.agree (.reg 6) (by change _ ∉ [Component.reg 4,.flags,.rip]; decide) rfl
  have same := md.trans (mc.trans (mb.trans ma))
  have cd := CodeIn.of_external_eq same (loaded code 14 call rfl)
  have addr : pushAddr d = align (stackPtr s) - 8 := by rw [pushAddr,spd,spc,spb,spa]
  have store : DataWritable d (pushAddr d) 8 := by rw [addr]; exact writable.of_external_eq same
  obtain ⟨t,st,rt,pt,spt,ret,arg1,arg2,dft⟩ := call_main d rd ⟨ed.rip,store⟩ cd target
  have save := call_rel32_effect_exact_data (entry+14) 13 target d rd cd ⟨ed.rip,store⟩ t st
  rw [callEffect,pushEffect_applyWrites_external] at save
  refine ⟨a,b,c,d,t,sa,sb,sc,sd,st,rt,pt,?_,spt.trans addr,?_,?_,?_,?_⟩
  · rw [dft,dfd,dfc,dfb,dfa]
  · rwa [spt]
  · rw [arg1,argc'',argc',argc]
    simp only [Operand.read,ma]
  · rw [arg2,argv',argv,spb,spa]
  · rw [addr,same] at save
    exact save

end JobChannel.Startup

namespace JobChannel.Startup
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs Kernel.Spec.Elf

def EntryImage (img : ByteArray) : Prop :=
  ValidUserElf img ∧ baU64LE img 24 = entry.toNat ∧
  baU32LE img (ph img) = 1 ∧ baU32LE img (ph img + 4) = 5 ∧
  base img = entry.toNat ∧ 32 < fileSize img ∧
  (∀ i : Fin (baU16LE img 56), i.val > 0 →
    let atPh := ph img + i.val*56
    baU32LE img atPh = 1 → entry.toNat + 32 < baU64LE img (atPh+16)) ∧
  (∀ i : Fin bytes.length, baByte img (offset img + i.val) = bytes[i.val])

def valid (img : ByteArray) : Decidable (ValidUserElf img) := by
  unfold ValidUserElf
  infer_instance

instance (img : ByteArray) : Decidable (EntryImage img) := by
  letI := valid img
  unfold EntryImage
  infer_instance

def Mapped {σ : Type} [PhysicalMemory σ] [MemoryLayout σ]
    (img : ByteArray) (s : X86.State σ) : Prop :=
  ∀ n, n < fileSize img →
    let addr := BitVec.ofNat 64 (base img) + BitVec.ofNat 64 n
    addr.toNat < memoryLimit σ ∧
      MemoryLayout.CodeByte s.external addr (baByte img (offset img + n))

theorem entry_code {σ : Type} [PhysicalMemory σ] [MemoryLayout σ]
    {img : ByteArray} {s : X86.State σ} (ok : EntryImage img) (mapped : Mapped img s) :
    CodeIn (codeRange entry bytes) s ∧ mainPc.toNat < memoryLimit σ := by
  obtain ⟨_,_,_,_,atBase,coverage,_,content⟩ := ok
  constructor
  · intro x hx
    obtain ⟨i,rfl⟩ := (mem_codeRange_iff ..).mp hx
    have small : i.val < 31 := i.isLt
    have m := mapped i.val (by omega)
    rw [atBase,content i] at m
    exact m
  · have m := mapped 32 coverage
    rw [atBase] at m
    exact m.1

end JobChannel.Startup
