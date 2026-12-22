import Kernel.Proofs.UserAccessMappedPath
import Kernel.Proofs.UserAccessFetch
import Kernel.Proofs.RunNmiCanonical
import X86Proofs.Step.FetchImm

namespace Kernel.Proofs.Direct.UserAccess
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.PageTable Kernel.Spec.Elf
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000
set_option pp.structureInstances false
set_option pp.maxSteps 350

variable {i : Fin 16} {ip p : Addr} {m : Ram} {w : Bool} {x : UInt8}

private theorem byteEndpoints (hit : userByteAddress m i ip.toNat w p) :
    endpoints ip 1 = true := by
  have low : ip.toNat < 2^47 := by
    unfold userByteAddress at hit
    split at hit
    · have hi := hit.2.2.1
      unfold USER_VA_BASE userWindowSize at hi
      omega
    · have hi := hit.2.1.2
      have cap : hugeBytes i ≤ 32 * 2^30 := Nat.min_le_left _ _
      unfold hugeVaBase at hi
      omega
    · contradiction
  have c : canonical48 ip = true := Except.ok.inj
    ((position ip).symm.trans ((RunNmi.canonical48 _).mpr (.inl low)))
  unfold endpoints
  rw [BitVec.add_sub_cancel,c]
  rfl

variable [inst : Bindings] {s : BusCpu}

private theorem mappedLinear {t : BusCpu} (hw : Walk.Machine inst t)
    (flat : FlatCode64 t.CS) (l : Address_Translation)
    (seg : SegmentOK l.segment l.offset ip) (one : l.num_bytes = 1)
    (ep : endpoints ip 1 = true) :
    (Translate_Logical_To_Linear l .Normal_Alignment t.CS true).run t =
      (.ok (linearize l ip),t) := by
  rw [linear hw flat l ip seg (by omega)]
  unfold linearResult
  rw [one,show (1 : Int).toNat = 1 from rfl,ep]
  rfl

private theorem mappedStage (h : UserState.Hardware inst i s) (cs : UserInstr.CodeOK s s)
    (byte : userMappedByte s.external.ram ip.toNat x i) (n : Nat) :
    ∃ a, ∀ z, UserInstr.Prefix.Variant i s z → Stages z n ip (.ok (x.toBitVec,a)) := by
  obtain ⟨w,p,hit,read⟩ := byte
  let l := (logicalAddressFromOracle (afterFetches s n).oracle (nullDataSegment s.CS) s.CPL ip).1
  let a := linearize l ip
  refine ⟨singleTranslation a (userWB a p),?_⟩
  intro z v
  have hw := variantAttempt h v (n+1)
  have pos : 0 < a.num_bytes := by change (0 : Int) < 1; decide
  have hu : User a := by
    refine ⟨?_,rfl⟩
    unfold Is_User_Mode_Access
    rw [show a.translation_cpl = 3 from h.cpl]
    rfl
  have hp := userByteAddress_in_slot hit
  have ram : Cache.RamAddress p := by
    have := UserState.slot_high hp
    unfold Cache.RamAddress Cache.device
    omega
  have path : Mapped (afterFetches z (n+1)).external.ram (afterFetches z (n+1)).CR3
      a.linear_address p := by
    rw [hw.root]
    apply mappedPath (w := w) (h.focus.frame hw.frame).tree
    unfold userByteAddress at hit ⊢
    rw [h.focus.va_frame hw.frame]
    exact hit
  have tr := mapped hw.machine hu .Memory_Execute path ram
  have fits : (a.linear_address.toNat : Int) % 4096 + a.num_bytes ≤ 4096 := by
    change (ip.toNat : Int) % 4096 + 1 ≤ 4096
    omega
  have rp : UserState.Reads i p := .inl hp
  have byte : PhysicalMemory.read (afterFetches z (n+1)).external p = some x :=
    (bus_byte _ _ rp.off_uart).trans ((hw.frame p rp).trans read)
  refine .fetched (l := l) ?_ ?_ (Walk.single hw.machine.cr0 pos fits tr)
    (Walk.fetch _ (hw.machine.env.smrr _) (singleTranslation a (userWB a p)) byte)
  · have next : {afterFetches z n with oracle := oracleSkip (afterFetches z n).oracle 464} =
        afterFetches z (n+1) := by
      simp only [afterFetches,oracleSkip_oracleSkip,Nat.mul_succ]
    rw [← next]
    obtain ⟨_,_,_,_,rfl⟩ := v
    exact createLogicalAddress_run _ _ _ 8 (by decide)
  · have seg : SegmentOK l.segment l.offset ip :=
      nullSegment s.CS cs.code cs.data (by rw [cs.stack]; rfl) ip
    have flat : FlatCode64 z.CS := by
      obtain ⟨_,_,_,_,rfl⟩ := v
      exact h.flat
    exact mappedLinear hw.machine flat l seg rfl (byteEndpoints hit)

theorem fetch8_mapped (h : UserState.Hardware inst i s) (cs : UserInstr.CodeOK s s)
    (atIP : ip = s.RIP ∨ ip = BitVec.add s.RIP 1#64)
    (byte : userMappedByte s.external.ram ip.toNat x i) (n : Nat) :
    ((Mem_Fetch ip 8).run (afterFetches s n)).1 = .ok x.toBitVec := by
  obtain ⟨a,stage⟩ := mappedStage h cs byte n
  have ok : PrefixOK i s n ip (fun _ => x.toBitVec) (fun _ => a) 1 := by
    intro j hj z v
    obtain rfl : j = 0 := by omega
    simpa using stage z v
  have fit : (BitVec.add (BitVec.sub ip s.RIP) (BitVec.ofNat 64 (8/8))).toNat ≤ 15 := by
    rcases atIP with rfl | rfl
    · rw [show BitVec.sub s.RIP s.RIP = 0#64 from BitVec.sub_self _]
      decide
    · have sub : BitVec.sub (BitVec.add s.RIP 1#64) s.RIP = 1 :=
        (congrArg (fun a : Addr => BitVec.sub a s.RIP) (BitVec.add_comm s.RIP 1)).trans
          (BitVec.add_sub_cancel _ _)
      rw [sub]
      decide
  change ((Mem_Fetch ip ((8 : Nat) : Int)).run (afterFetches s n)).1 = _
  rw [fetchOK h (.self i s) 8 (by decide) fit ok]
  simp [immPartial,X86.Runtime.setSlice]

theorem fetch32_mapped (h : UserState.Hardware inst i s) (cs : UserInstr.CodeOK s s)
    (b1 : userMappedByte s.external.ram (BitVec.add s.RIP 1#64).toNat 31 i)
    (b2 : userMappedByte s.external.ram (BitVec.add s.RIP 2#64).toNat 0 i)
    (b3 : userMappedByte s.external.ram (BitVec.add s.RIP 3#64).toNat 0 i)
    (b4 : userMappedByte s.external.ram (BitVec.add s.RIP 4#64).toNat 0 i) (n : Nat) :
    ((Mem_Fetch (BitVec.add s.RIP 1#64) 32).run (afterFetches s n)).1 = .ok 31 := by
  obtain ⟨p1,h1⟩ := mappedStage h cs b1 n
  obtain ⟨p2,h2⟩ := mappedStage h cs b2 (n+1)
  obtain ⟨p3,h3⟩ := mappedStage h cs b3 (n+2)
  obtain ⟨p4,h4⟩ := mappedStage h cs b4 (n+3)
  let bytes : Nat → BitVec 8 := fun j => (immByte 31#32 j).toBitVec
  let pages := fun j : Nat => if j = 0 then p1 else if j = 1 then p2 else if j = 2 then p3 else p4
  have ok : PrefixOK i s n (BitVec.add s.RIP 1#64) bytes pages 4 := by
    intro j hj z v
    have add (a : Addr) : BitVec.add a 1#64 + BitVec.ofNat 64 j =
        a + (1#64 + BitVec.ofNat 64 j) := BitVec.add_assoc _ _ _
    rw [add]
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl | rfl | rfl | rfl
    · exact h1 z v
    · exact h2 z v
    · exact h3 z v
    · exact h4 z v
  have fit : (BitVec.add (BitVec.sub (BitVec.add s.RIP 1#64) s.RIP) (BitVec.ofNat 64 (32/8))).toNat ≤ 15 := by
    have sub : BitVec.sub (BitVec.add s.RIP 1#64) s.RIP = 1 :=
      (congrArg (fun a : Addr => BitVec.sub a s.RIP) (BitVec.add_comm s.RIP 1)).trans
        (BitVec.add_sub_cancel _ _)
    rw [sub]
    decide
  change ((Mem_Fetch (BitVec.add s.RIP 1#64) ((32 : Nat) : Int)).run (afterFetches s n)).1 = _
  rw [fetchOK h (.self i s) 32 (by decide) fit ok]
  change Except.ok (ε := Fault) (immPartial bytes 4 : BitVec 32) = .ok 31
  exact congrArg Except.ok (immPartial_immByte (by decide) 31#32)

end Kernel.Proofs.Direct.UserAccess
