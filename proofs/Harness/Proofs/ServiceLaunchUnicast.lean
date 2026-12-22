import Harness.Proofs.ServiceLaunchCopy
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

variable {p : ByteArray} {x : Word} {b : UInt8}
omit [Bindings] translation events [MemoryModel σ] in
theorem byteLoad (m : σ) (value : PhysicalMemory.read m x = some b) :
    memLoad m x 8 = b.toBitVec := by
  change (0#8 ||| BitVec.ofNat 8 (memByte m (x + 0)).toNat <<< (0:Nat)) = _
  rw [show x + 0 = x by simp,memByte,value]
  simp only [Option.getD_some, BitVec.shiftLeft_zero,BitVec.zero_or]
  exact BitVec.eq_of_toNat_eq (Nat.mod_eq_of_lt b.toNat_lt)

omit [Bindings] in
theorem macBit (v : UInt8) : (v.toBitVec &&& 1 == 0) = (v &&& 1 == 0) := by
  rw [← byteZero,UInt8.toBitVec_and]; rfl

variable [DataModel σ]

theorem macTest (h : StartupCursor origin s 0x1956)
    (ok : dword s 0 = flag32 (networkPage p))
    (dst : gpr s 2 = dstAddr) (acc : octet s 1 = (orBytes p 1056 6).toBitVec)
    (read : DataReadable s dstAddr 1)
    (mac : Contains s.external dstAddr 6 (fun i => baByte p (1056+i))) :
    ∃ t, StartupCursor origin t (if accepted p then 0x196f else 0x1a08) ∧ gpr t = gpr s := by
  obtain ⟨a,ha,ga,fa⟩ := at1956 h
  obtain ⟨b,hb,gb⟩ := at1958 ha
  rw [fa,ok] at hb
  unfold accepted macOK
  cases version : networkPage p with
  | false =>
    rw [version] at hb
    exact ⟨b,hb,gb.trans ga⟩
  | true =>
    rw [version] at hb
    obtain ⟨c,hc,gc,fc⟩ := at195e hb
    obtain ⟨d,hd,gd⟩ := at1960 hc
    have value : octet b 1 = (orBytes p 1056 6).toBitVec := by
      rw [octet,gb,ga]; exact acc
    rw [fc,value,byteZero] at hd
    have equal := gd.trans (gc.trans (gb.trans ga))
    unfold bne
    cases nonzero : orBytes p 1056 6 == 0 with
    | true => rw [nonzero] at hd; exact ⟨d,hd,equal⟩
    | false =>
      rw [nonzero] at hd
      have ptr : gpr d 2 + 0 = dstAddr := by rw [equal,dst]; rfl
      have mem := hd.mem.trans h.mem.symm
      obtain ⟨e,he,ge,fe⟩ := at1966 hd (by rw [ptr]; exact read.of_external_eq mem)
      obtain ⟨t,ht,gt⟩ := at1969 he
      have first : PhysicalMemory.read s.external dstAddr = some (baByte p 1056) := mac 0 (by decide)
      rw [fe,ptr,mem,byteLoad _ first,macBit] at ht
      cases bit : baByte p 1056 &&& 1 == 0 <;> rw [bit] at ht <;>
        exact ⟨t,ht,gt.trans (ge.trans equal)⟩

end JobChannel.HTTPS.Agent.ServiceElf.Launch.Machine
