import Kernel.Proofs.BusMemoryWords
import Kernel.Proofs.UcWalkSlots

namespace Kernel.Proofs.Direct.UcWalk

open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
open X86.Machine.Bindings.PhysicalAccess

def Range (a : Addr) (len : Nat) : Prop :=
  ((0xa8000000 ≤ a.toNat ∧ a.toNat + len ≤ 0xa8002000) ∨
   (0xea600000 ≤ a.toNat ∧ a.toNat + len ≤ 0xea601000)) ∧
  a.toNat % 4096 + len ≤ 4096

variable {a : Addr} {len n : Nat}

theorem Range.mapped (h : Range a len) (hp : 0 < len) : Mapped a := by
  unfold Range at h
  unfold Mapped
  omega

theorem Range.low (h : Range a len) : a.toNat + len ≤ 2^32 := by
  unfold Range at h
  omega

noncomputable def physical (l : Address_Translation) : Address_Translation :=
  singleTranslation l (result l l.linear_address)

theorem physical_byte (l : Address_Translation) (i : Nat) :
    physicalByteAddress (physical l) i = BitVec.add l.linear_address (BitVec.ofNat 64 i) := rfl

theorem physical_check (l : Address_Translation) (n : Nat) (hn : n % 8 = 0) (s : BusCpu) :
    (checkTranslation (exception := Empty) (physical l) n).run s = (.ok (),s) := by
  unfold checkTranslation
  rw [specM_bind_run _ _ (byteCount_run_nat n hn s)]
  rfl

variable [inst : Bindings] {s : BusCpu} {l : Address_Translation}

theorem physical_read (hm : Walk.Machine inst s) (hcpl : l.translation_cpl = 0)
    (n : Nat) (hn : n % 8 = 0)
    (present : ∀ i, i < n / 8 →
      (peek s.external.ram (BitVec.add l.linear_address (BitVec.ofNat 64 i))).isSome) :
    (Physical_Mem_Read (physical l) n).run s =
      (.ok (memLoad s.external l.linear_address n),
        {s with traceEventsRev := ("isa.memory", "load") :: s.traceEventsRev}) := by
  have hc : X86.Runtime.inRange (physical l).translation_cpl 0 3 = true := by
    change X86.Runtime.inRange l.translation_cpl 0 3 = true
    rw [hcpl]
    rfl
  have hread := readBytes_run_nat (exception := Empty) n hn (physicalByteAddress (physical l))
    (fun i => memByte s.external (BitVec.add l.linear_address (BitVec.ofNat 64 i))) s (hm.env.smrr s)
    (fun i hi => by
      have hb : (PhysicalMemory.read s.external (BitVec.add l.linear_address (BitVec.ofNat 64 i))).isSome := by
        rw [bus_present]
        exact present i hi
      obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hb
      rw [physical_byte, memByte, hb] <;> rfl)
  unfold Physical_Mem_Read
  simp only [x86_runtime, pure_bind, hc]
  apply specM_liftNoSourceException_run
  change (do
    checkTranslation (physical l) n
    let value ← readBytes n (physicalByteAddress (physical l))
    X86.Runtime.traceEvent "isa.memory" "load"
    pure value).run s = _
  rw [specM_bind_run _ _ (physical_check l n hn s), specM_bind_run _ _ hread,
    specM_bind_run _ _ (traceEvent_run s _ _)]
  rfl

theorem physical_write (hm : Walk.Machine inst s) (hcpl : l.translation_cpl = 0)
    (v : BitVec n) (hn : n % 8 = 0)
    (present : ∀ i, i < n / 8 →
      (peek s.external.ram (BitVec.add l.linear_address (BitVec.ofNat 64 i))).isSome) :
    (Physical_Mem_Write (physical l) n v).run s =
      (.ok (), {s with
        external := memStore s.external l.linear_address v
        traceEventsRev := ("isa.memory", "store") :: s.traceEventsRev}) := by
  have hc : X86.Runtime.inRange (physical l).translation_cpl 0 3 = true := by
    change X86.Runtime.inRange l.translation_cpl 0 3 = true
    rw [hcpl]
    rfl
  have hwrite := writeBytes_run (exception := Empty) n hn (physicalByteAddress (physical l)) v s
    (hm.env.smrr s) (fun i hi => by rw [physical_byte, bus_present]; exact present i hi)
  unfold Physical_Mem_Write
  simp only [x86_runtime, pure_bind, hc]
  apply specM_liftNoSourceException_run
  change (do
    checkTranslation (physical l) n
    writeBytes n (physicalByteAddress (physical l)) v
    X86.Runtime.traceEvent "isa.memory" "store").run s = _
  rw [specM_bind_run _ _ (physical_check l n hn s), specM_bind_run _ _ hwrite, traceEvent_run]
  rfl

end Kernel.Proofs.Direct.UcWalk
