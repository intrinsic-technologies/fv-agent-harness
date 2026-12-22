import Harness.Proofs.Startup.Dispatch
import X86Proofs.Instructions.Sub.Generated.RR.Triple
import X86Proofs.Instructions.Shr.Generated.R.Triple
import X86Proofs.Instructions.Imul.Generated.RRImm32.Triple
import X86Proofs.Instructions.Cmp.Generated.Imm8.Triple

set_option autoImplicit false
namespace JobChannel.Gate.Wrapper
open X86 X86.Machine X86.UserProcess X86.Helpers X86Proofs Startup

abbrev Word := BitVec 64
abbrev Index := BitVec 5

def proc (b : BitVec 32) (i : Fin 16) : Word := b.setWidth 64 + BitVec.ofNat 64 (912*i.val)
def mult (a : Word) : Word :=
  (BitVec.ofInt 32 ((a.setWidth 32).toInt * (0xb823ee09#32).toInt)).setWidth 64

private theorem scaled : ∀ i : Fin 16, mult (BitVec.ofNat 64 (912*i.val) >>> 4) =
    BitVec.ofNat 64 i.val := by decide

theorem slot_index (b : BitVec 32) (i : Fin 16) :
    mult ((proc b i - b.setWidth 64) >>> 4) = BitVec.ofNat 64 i.val := by
  rw [proc,BitVec.add_comm,BitVec.add_sub_cancel]
  exact scaled i

def rdiOffset (o : BitVec 32) : AddrMode := .base 7 (.d32 o)
def getField (r : BitVec 3) (o : BitVec 32) : Bytes :=
  0x48 :: 0x8b :: (rdiOffset o).modrm r :: (rdiOffset o).tail

def setup (b : BitVec 32) : Bytes :=
  [0xb8] ++ immBytes 32 b ++ [0x48,0x89,0xf9, 0x48,0x29,0xc1, 0x48,0xc1,0xe9,4,
    0x69,0xc1,9,0xee,0x23,0xb8] ++ getField 2 0x248 ++
    [0x48,0x89,0xfb] ++ getField 1 0x258 ++ [0x48,0x89,0xc7]

def number : Bytes :=
  getField 6 0x270 ++ [0x48,0xc7,0xc0,0xda,0xff,0xff,0xff,0x48,0x83,0xfe,36,0x77,68]

def enosys : Word := 0xffffffffffffffda

variable {σ : Type} [PhysicalMemory σ]
def wordAt (s : X86.State σ) (a : Word) : Word := (Operand.mem a : Operand 64).read s

private theorem rex : RexWPrefix (0x48 : UInt8).toBitVec := by unfold RexWPrefix; decide

theorem slice [MemoryLayout σ] {s : X86.State σ} {p : Word} {bytes : Bytes}
    (code : CodeIn (codeRange p bytes) s) (off : Nat) (piece : Bytes)
    (eq : (bytes.drop off).take piece.length = piece) :
    CodeIn (codeRange (p + BitVec.ofNat 64 off) piece) s :=
  CodeIn.mono (codeRange_mem_of_drop off eq) code

theorem first [MemoryLayout σ] {s : X86.State σ} {p : Word} {bytes : Bytes}
    (code : CodeIn (codeRange p bytes) s) (piece : Bytes)
    (eq : bytes.take piece.length = piece) : CodeIn (codeRange p piece) s := by
  simpa using slice code 0 piece eq

structure Edit (s t : X86.State σ) (next : Word) (dst : Index) (v : Word) : Prop where
  pc : t.RIP = next
  val : gpr t dst = v
  other : ∀ j, j ≠ dst → gpr t j = gpr s j
  mem : t.external = s.external

theorem Edit.reg {s t : X86.State σ} {p : Word} {d : Index} {v : Word} (e : Edit s t p d v)
    (j : Index) : gpr t j = if j = d then v else gpr s j := by
  split
  · subst j; exact e.val
  · exact e.other _ ‹_›

variable [Bindings] [translation : Translate_Linear_To_Physical.Semantics σ]
    [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ]

def Changes (s : X86.State σ) (next : Word) (dst : Index) (v : Word) : Prop :=
  ∃ t, CheckedStep s t ∧ ReadyToStep t ∧ Edit s t next dst v

local notation "reg64(" n ")" => (gprNumber 0 0 n)

theorem move (p : Word) (m : UInt8) (mode : modrmMod m = 3)
    (s : X86.State σ) (h : ReadyToStep s) (code : CodeIn (codeRange p [0x48,0x89,m]) s)
    (pc : s.RIP = p) :
    Changes s (p+3) reg64(modrmRm m) (gpr s reg64(modrmReg m)) := by
  obtain ⟨t,ht,rt,et⟩ := mov_r64_r64_effect_step p 0x48 m rex mode s h code pc
  have mt := mov_r64_r64_effect_exact p 0x48 m rex mode s h code pc t ht
  refine ⟨t,plain ht h (.mov_r64_r64 p 0x48 m rex mode code pc) mt,
    rt,et.rip,et.writes,?_,mt⟩
  intro i ne
  exact et.agrees.agree (.reg i) (by
    change _ ∉ [Component.reg reg64(modrmRm m),.rip]
    simp; exact ne) rfl

private theorem absolute (p : Word) (b : BitVec 32) (s : X86.State σ) (h : ReadyToStep s)
    (code : CodeIn (codeRange p (0xb8 :: immBytes 32 b)) s) (pc : s.RIP = p) :
    Changes s (p+5) 0 (b.setWidth 64) := by
  obtain ⟨t,ht,rt,et⟩ := mov_r32_imm32_effect_step p 0xb8 (by decide) b s h code pc
  have mt := mov_r32_imm32_effect_exact p 0xb8 (by decide) b s h code pc t ht
  refine ⟨t,plain ht h (.mov_r32_imm32 p 0xb8 (by decide) b code pc) mt,
    rt,et.rip,et.writes,?_,mt⟩
  intro i ne
  exact et.agrees.agree (.reg i) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

private theorem subtract (p : Word) (s : X86.State σ) (h : ReadyToStep s)
    (code : CodeIn (codeRange p [0x48,0x29,0xc1]) s) (pc : s.RIP = p) :
    Changes s (p+3) 1 (gpr s 1 - gpr s 0) := by
  obtain ⟨t,ht,rt,et⟩ := sub_r64_r64_effect_step p 0x48 0xc1 rex rfl s h code pc
  have mt := sub_r64_r64_effect_exact p 0x48 0xc1 rex rfl s h code pc t ht
  refine ⟨t,plain ht h (.sub_r64_r64 p 0x48 0xc1 rex rfl code pc) mt,
    rt,et.rip,et.writes,?_,mt⟩
  intro i ne
  exact et.agrees.agree (.reg i) (by change _ ∉ [Component.reg 1,.flags,.rip]; simp; exact ne) rfl

private theorem shift (p : Word) (s : X86.State σ) (h : ReadyToStep s)
    (code : CodeIn (codeRange p [0x48,0xc1,0xe9,4]) s) (pc : s.RIP = p) :
    Changes s (p+4) 1 (gpr s 1 >>> 4) := by
  obtain ⟨t,ht,rt,et⟩ := shr_r64_imm8_effect_step p 0x48 0xe9 4 rex rfl rfl s h code pc
  have mt := shr_r64_imm8_effect_exact p 0x48 0xe9 4 rex rfl rfl s h code pc t ht
  refine ⟨t,plain ht h (.shr_r64_imm8 p 0x48 0xe9 4 rex rfl rfl code pc) mt,
    rt,et.rip,et.writes,?_,mt⟩
  intro i ne
  exact et.agrees.agree (.reg i) (by change _ ∉ [Component.reg 1,.flags,.rip]; simp; exact ne) rfl

private theorem multiply (p : Word) (s : X86.State σ) (h : ReadyToStep s)
    (code : CodeIn (codeRange p [0x69,0xc1,9,0xee,0x23,0xb8]) s) (pc : s.RIP = p) :
    Changes s (p+6) 0 (mult (gpr s 1)) := by
  obtain ⟨t,ht,rt,et⟩ := imul_r32_r32_imm32_effect_step p 0xc1 rfl 0xb823ee09 s h code pc
  have mt := imul_r32_r32_imm32_effect_exact p 0xc1 rfl 0xb823ee09 s h code pc t ht
  refine ⟨t,plain ht h (.imul_r32_r32_imm32 p 0xc1 rfl 0xb823ee09 code pc) mt,
    rt,et.rip,et.writes,?_,mt⟩
  intro i ne
  exact et.agrees.agree (.reg i) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

theorem field (p : Word) (r : BitVec 3) (o : BitVec 32)
    (s : X86.State σ) (h : ReadyToStep s) (code : CodeIn (codeRange p (getField r o)) s)
    (pc : s.RIP = p) (read : DataReadable s (gpr s 7 + o.signExtend 64) 8) :
    Changes s (p+7) reg64(r) (wordAt s (gpr s 7 + o.signExtend 64)) := by
  have valid : (rdiOffset o).Valid := by simp [rdiOffset,AddrMode.Valid]; decide
  have pre : DataLoadPre p (fun t => (rdiOffset o).addr t
      (p+BitVec.ofNat 64 (movLoadLen (rdiOffset o)))) 8 s := ⟨pc,read⟩
  obtain ⟨t,ht,rt,et⟩ := mov_r64_m64_effect_step_data p 0x48 rex r (rdiOffset o) valid rfl rfl
    s h code pre
  have mt := mov_r64_m64_effect_exact_data p 0x48 rex r (rdiOffset o) valid rfl rfl s h code pre t ht
  refine ⟨t,plain ht h (.mov_r64_m64 p 0x48 rex r (rdiOffset o) valid rfl rfl code pre) mt,
    rt,et.rip,et.writes,?_,mt⟩
  intro i ne
  exact et.agrees.agree (.reg i) (by change _ ∉ [Component.reg reg64(r),.rip]; simp; exact ne) rfl

structure Prepared (p : Word) (i : Fin 16) (s t : X86.State σ) : Prop where
  pc : t.RIP = p+41#64
  slot : gpr t 7 = BitVec.ofNat 64 i.val
  number : gpr t 6 = gpr s 6
  fd : gpr t 2 = wordAt s (gpr s 7 + 0x248)
  size : gpr t 1 = wordAt s (gpr s 7 + 0x258)
  owner : gpr t 3 = gpr s 7
  keep : ∀ j, j ≠ 0 → j ≠ 1 → j ≠ 2 → j ≠ 3 → j ≠ 7 → gpr t j = gpr s j
  mem : t.external = s.external

set_option maxHeartbeats 1500000 in
theorem prepare (p : Word) (b : BitVec 32) (i : Fin 16)
    (s : X86.State σ) (h : ReadyToStep s) (pc : s.RIP = p)
    (code : CodeIn (codeRange p (setup b)) s) (ptr : gpr s 7 = proc b i)
    (fd : DataReadable s (gpr s 7 + 0x248) 8) (size : DataReadable s (gpr s 7 + 0x258) 8) :
    ∃ t, CheckedSteps s t 9 ∧ ReadyToStep t ∧ Prepared p i s t := by
  obtain ⟨a,ha,ra,ea⟩ := absolute p b s h (first code _ rfl) pc
  obtain ⟨z,hz,rz,ez⟩ := move (p+5) 0xf9 rfl a ra
    (CodeIn.of_external_eq ea.mem (slice code 5 _ rfl)) ea.pc
  change Edit a z (p+5+3) 1 (gpr a 7) at ez
  have mz := ez.mem.trans ea.mem
  obtain ⟨c,hc,rc,ec⟩ := subtract (p+8) z rz
    (CodeIn.of_external_eq mz (slice code 8 _ rfl)) (by rw [ez.pc,BitVec.add_assoc]; rfl)
  have mc := ec.mem.trans mz
  obtain ⟨d,hd,rd,ed⟩ := shift (p+11) c rc
    (CodeIn.of_external_eq mc (slice code 11 _ rfl)) (by rw [ec.pc,BitVec.add_assoc]; rfl)
  have md := ed.mem.trans mc
  obtain ⟨e,he,re,ee⟩ := multiply (p+15) d rd
    (CodeIn.of_external_eq md (slice code 15 _ rfl)) (by rw [ed.pc,BitVec.add_assoc]; rfl)
  have me := ee.mem.trans md
  have index : gpr e 0 = BitVec.ofNat 64 i.val := by
    rw [ee.val,ed.val,ec.val,ez.val,ea.other 7 (by decide),ptr,
        ez.other 0 (by decide),ea.val,slot_index]
  have pe : gpr e 7 = gpr s 7 := by
    simp [ee.reg,ed.reg,ec.reg,ez.reg,ea.reg]
  have fd' : DataReadable e (gpr e 7 + 0x248) 8 := by rw [pe]; exact fd.of_external_eq me
  obtain ⟨f,hf,rf,ef⟩ := field (p+21) 2 0x248 e re
    (CodeIn.of_external_eq me (slice code 21 _ rfl)) (by rw [ee.pc,BitVec.add_assoc]; rfl) fd'
  change Edit e f (p+21+7) 2 (wordAt e (gpr e 7 + 0x248)) at ef
  have mf := ef.mem.trans me
  obtain ⟨g,hg,rg,eg⟩ := move (p+28) 0xfb rfl f rf
    (CodeIn.of_external_eq mf (slice code 28 _ rfl)) (by rw [ef.pc,BitVec.add_assoc]; rfl)
  change Edit f g (p+28+3) 3 (gpr f 7) at eg
  have mg := eg.mem.trans mf
  have pg : gpr g 7 = gpr s 7 :=
    (eg.other 7 (by decide)).trans ((ef.other 7 (by decide)).trans pe)
  have size' : DataReadable g (gpr g 7 + 0x258) 8 := by rw [pg]; exact size.of_external_eq mg
  obtain ⟨u,hu,ru,eu⟩ := field (p+31) 1 0x258 g rg
    (CodeIn.of_external_eq mg (slice code 31 _ rfl)) (by rw [eg.pc,BitVec.add_assoc]; rfl) size'
  change Edit g u (p+31+7) 1 (wordAt g (gpr g 7 + 0x258)) at eu
  have mu := eu.mem.trans mg
  obtain ⟨t,ht,rt,et⟩ := move (p+38) 0xc7 rfl u ru
    (CodeIn.of_external_eq mu (slice code 38 _ rfl)) (by rw [eu.pc,BitVec.add_assoc]; rfl)
  change Edit u t (p+38+3) 7 (gpr u 0) at et
  refine ⟨t,.cons ha (.cons hz (.cons hc (.cons hd (.cons he (.cons hf (.cons hg
      (.cons hu (.cons ht (.nil t))))))))),rt,?_,?_,?_,?_,?_,?_,?_,et.mem.trans mu⟩
  · rw [et.pc,BitVec.add_assoc]; rfl
  · rw [et.val,eu.other 0 (by decide),eg.other 0 (by decide),ef.other 0 (by decide),index]
  · simp [et.reg,eu.reg,eg.reg,ef.reg,ee.reg,ed.reg,ec.reg,ez.reg,ea.reg]
  · rw [et.other 2 (by decide),eu.other 2 (by decide),eg.other 2 (by decide),ef.val,pe]
    simp only [wordAt,Operand.read,me]
  · rw [et.other 1 (by decide),eu.val,pg]
    simp only [wordAt,Operand.read,mg]
  · rw [et.other 3 (by decide),eu.other 3 (by decide),eg.val,ef.other 7 (by decide),pe]
  · intro j x y z' u' v
    simp only [et.other j v,eu.other j y,eg.other j u',ef.other j z',ee.other j x,
      ed.other j y,ec.other j y,ez.other j y,ea.other j x]

omit [Bindings] in
private theorem above (x : Word) :
    (!(decide (x.toNat < 36) || (x-36 == 0))) = decide (37 ≤ x.toNat) := by
  apply Bool.eq_iff_iff.mpr
  have eq : x-36 = 0 ↔ x.toNat = 36 := by
    constructor
    · intro h
      have t := BitVec.sub_add_cancel x 36
      rw [h] at t
      rw [← t]
      rfl
    · intro h
      have t : x = 36 := BitVec.eq_of_toNat_eq h
      rw [t]; decide
  rw [Bool.not_eq_true',Bool.or_eq_false_iff,decide_eq_false_iff_not,beq_eq_false_iff_ne,
    decide_eq_true_eq]
  change (¬x.toNat < 36) ∧ (¬ x-36 = 0) ↔ _
  rw [eq]
  omega

structure Numbered (p : Word) (s t : X86.State σ) : Prop where
  pc : t.RIP = (if 37 ≤ (wordAt s (gpr s 7 + 0x270)).toNat then p+88#64 else p+20#64)
  number : gpr t 6 = wordAt s (gpr s 7 + 0x270)
  error : gpr t 0 = enosys
  keep : ∀ j, j ≠ 0 → j ≠ 6 → gpr t j = gpr s j
  mem : t.external = s.external

theorem check_number (p : Word) (s : X86.State σ) (h : ReadyToStep s) (pc : s.RIP = p)
    (code : CodeIn (codeRange p number) s)
    (read : DataReadable s (gpr s 7 + 0x270) 8) (dest : (p+88).toNat < memoryLimit σ) :
    ∃ t, CheckedSteps s t 4 ∧ ReadyToStep t ∧ Numbered p s t := by
  obtain ⟨a,ha,ra,ea⟩ := field p 6 0x270 s h (first code _ rfl) pc read
  change Edit s a (p+7) 6 (wordAt s (gpr s 7 + 0x270)) at ea
  have second : CodeIn (codeRange (p+7) [0x48,0xc7,0xc0,0xda,0xff,0xff,0xff]) a :=
    CodeIn.of_external_eq ea.mem (slice code 7 _ rfl)
  obtain ⟨b,hb,rb,eb⟩ := mov_r64_imm32_effect_step (p+7) 0x48 0xc0 rex rfl rfl
    0xffffffda a ra second ea.pc
  have mb : b.external = a.external :=
    mov_r64_imm32_effect_exact (p+7) 0x48 0xc0 rex rfl rfl 0xffffffda a ra second ea.pc b hb
  have vb : gpr b 0 = enosys := eb.writes
  have kb : ∀ j, j ≠ 0 → gpr b j = gpr a j := by
    intro j ne
    exact eb.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl
  have pb : b.RIP = p+14#64 := by rw [eb.rip]; change p+7+7 = p+14#64; rw [BitVec.add_assoc]; rfl
  have third : CodeIn (codeRange (p+14) [0x48,0x83,0xfe,36]) b :=
    CodeIn.of_external_eq (mb.trans ea.mem) (slice code 14 _ rfl)
  obtain ⟨c,hc,rc,ec⟩ := cmp_r64_imm8_effect_step (p+14) 0x48 0xfe 36 rex rfl rfl b rb third pb
  have mc : c.external = b.external :=
    cmp_r64_imm8_effect_exact (p+14) 0x48 0xfe 36 rex rfl rfl b rb third pb c hc
  have kc : ∀ j, gpr c j = gpr b j := fun j => ec.agrees.agree (.reg j) (by simp) rfl
  have cond : condHolds 7 (StatusFlags.ofRFLAGS c.RFLAGS) =
      decide (37 ≤ (wordAt s (gpr s 7 + 0x270)).toNat) := by
    have cf : (StatusFlags.ofRFLAGS c.RFLAGS).CF = decide ((gpr b 6).toNat < 36) := ec.flags.1
    have zf : (StatusFlags.ofRFLAGS c.RFLAGS).ZF = (gpr b 6 - 36 == 0) := ec.flags.2.2.2.1
    change (!((StatusFlags.ofRFLAGS c.RFLAGS).CF || (StatusFlags.ofRFLAGS c.RFLAGS).ZF)) = _
    rw [cf,zf,above,kb 6 (by decide),ea.val]
  have pc' : c.RIP = p+18#64 := by
    rw [ec.rip]; change p+14+4 = p+18#64; rw [BitVec.add_assoc]; rfl
  have bound : condHolds 7 (StatusFlags.ofRFLAGS c.RFLAGS) = true →
      (branchTarget (p+18) 2 ((68#8).signExtend 64)).toNat < memoryLimit σ := by
    intro _
    simp only [branchTarget,BitVec.add_assoc]
    exact dest
  have mem := mc.trans (mb.trans ea.mem)
  have fourth : CodeIn (codeRange (p+18) [0x77,68]) c :=
    CodeIn.of_external_eq mem (slice code 18 _ rfl)
  obtain ⟨t,ht,rt,et⟩ := jcc_rel8_effect_step (p+18) 7 68 c rc fourth ⟨pc',bound⟩
  have mt : t.external = c.external :=
    jcc_rel8_effect_exact (p+18) 7 68 c rc fourth ⟨pc',bound⟩ t ht
  have kt : ∀ j, gpr t j = gpr c j := fun j => et.agrees.agree (.reg j) (by simp [jccEffect]) rfl
  have secondStep := plain hb ra (.mov_r64_imm32 (p+7) 0x48 0xc0 rex rfl rfl 0xffffffda second ea.pc) mb
  have thirdStep := plain hc rb (.cmp_r64_imm8 (p+14) 0x48 0xfe 36 rex rfl rfl third pb) mc
  have lastStep := plain ht rc (.jcc_rel8 (p+18) 7 68 fourth ⟨pc',bound⟩) mt
  refine ⟨t,.cons ha (.cons secondStep (.cons thirdStep (.cons lastStep (.nil t)))),
    rt,?_,?_,?_,?_,mt.trans mem⟩
  · rw [et.rip]
    simp only [jccEffect,branchEffect,cond,decide_eq_true_eq,branchTarget,BitVec.add_assoc]
    rfl
  · rw [kt,kc,kb 6 (by decide),ea.val]
  · rw [kt,kc,vb]
  · intro j u v
    rw [kt,kc,kb j u,ea.other j v]

end JobChannel.Gate.Wrapper
