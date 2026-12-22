import Harness.Proofs.ServiceLaunchWords
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Launch.Machine
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
  {s t u origin : X86.State σ}

open Kernel.Spec.Elf

section
omit [Bindings]

def loopAt (body exit n i : Nat) := if i = n then exit else body

theorem branchAt (body exit n i : Nat) (hi : i ≤ n) (hn : n < 2^64) :
    (if !(BitVec.ofNat 64 i == BitVec.ofNat 64 n) then body else exit) =
      loopAt body exit n i := by
  have eq : (BitVec.ofNat 64 i == BitVec.ofNat 64 n) = decide (i = n) := by
    rw [Bool.eq_iff_iff,beq_iff_eq,← BitVec.toNat_inj,decide_eq_true_eq,
      BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hn,Nat.mod_eq_of_lt (by omega)]
  rw [eq]
  simp [loopAt]

theorem indexed (x : Word) (i base : Nat) :
    x + (BitVec.ofNat 64 i <<< 0) + BitVec.ofNat 64 base = bump x (base+i) := by
  rw [BitVec.shiftLeft_zero,BitVec.add_assoc,bump,BitVec.ofNat_add,BitVec.add_comm
    (BitVec.ofNat 64 i)]

end

def flag32 (b : Bool) : BitVec 32 := if b then 1 else 0
section
omit [Bindings]

theorem byteZero (b : UInt8) : (b.toBitVec == 0) = (b == 0) := by
  rw [Bool.eq_iff_iff,beq_iff_eq,beq_iff_eq,← UInt8.toBitVec_inj]; rfl

theorem versionByte (b : UInt8) : (b.toBitVec == 1) = (b == 1) := by
  rw [Bool.eq_iff_iff,beq_iff_eq,beq_iff_eq,← UInt8.toBitVec_inj]; rfl

theorem versionFlag (b : Bool) :
    (mergeGPR 8 (if b then 1 else 0) (0#64)).setWidth 32 = flag32 b := by
  cases b <;> rfl

theorem selectPad (b : UInt8) (ok : Bool) :
    (if !(b.toBitVec == 0) then (0 : BitVec 32) else flag32 ok) =
    flag32 (if b == 0 then ok else false) := by
  rw [byteZero]
  cases b == 0 <;> rfl
end

variable [DataModel σ] {p : ByteArray}

theorem headerPath (h : StartupCursor origin s 0x18e5)
    (page : Source s (gpr s 6) p) :
    ∃ t, StartupCursor origin t 0x18f9 ∧ Keep s t [0,1,2,7] ∧
      gpr t 2 = gpr s 7 ∧ gpr t 1 = 1 ∧ gpr t 7 = 0 ∧
      dword t 0 = flag32 (baByte p 0 == 1) := by
  obtain ⟨a,ha,ga⟩ := at18e5 h
  have src := page.same (ha.mem.trans h.mem.symm)
  have addr : gpr a 6 + 0 = bump (gpr s 6) 0 := by rw [ga]; rfl
  obtain ⟨b,hb,gb⟩ := at18e8 ha (by rw [addr]; exact src.read 0 (by decide))
  rw [addr,src.value _ (by decide)] at gb
  obtain ⟨c,hc,gc⟩ := at18ea hb
  obtain ⟨d,hd,gd,fd⟩ := at18ec hc
  obtain ⟨e,he,ge⟩ := at18ef hd
  obtain ⟨f,hf,gf⟩ := at18f2 he
  obtain ⟨t,ht,gt⟩ := at18f7 hf
  have v : octet c 1 = (baByte p 0).toBitVec := by
    simp +decide only [octet,gc,gb,setReg,↓reduceIte,narrow]
  rw [fd,v,versionByte] at ge
  refine ⟨t,ht,?_,by rw [gt,gf,ge,gd,gc,gb,ga]; rfl,by rw [gt,gf]; rfl,
    by rw [gt,BitVec.xor_self]; rfl,?_⟩
  · intro j hj
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hj
    rw [gt,gf,ge,gd,gc,gb,ga]
    simp only [setReg,hj.1,hj.2.1,hj.2.2.1,hj.2.2.2,ite_false]
  · simp +decide only [dword,gt,gf,ge,gd,gc,setReg,↓reduceIte,BitVec.xor_self]
    exact versionFlag _

end JobChannel.HTTPS.Agent.ServiceElf.Launch.Machine
