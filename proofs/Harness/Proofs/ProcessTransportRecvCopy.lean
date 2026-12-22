import Harness.Proofs.ProcessTransportRecvLoop
import Harness.Proofs.ProcessTransportRecvCount
import Harness.Proofs.ProcessTransportCursorAccess

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.Recv
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] [Separate σ] {s t : X86.State σ}

structure ToDrain (s t : X86.State σ) : Prop where
  path : CertWalk s t
  point : At t 0xe8b
  changed : Binary.Change s t (gpr s 14).toNat
    ((gpr s 14).toNat + min (gpr s 0).toNat (gpr s 15).toNat)
  count : (gpr t 3).toNat = min (gpr s 0).toNat (gpr s 15).toNat
  head : gpr t 1 = memLoad s.external 0x10002f2b0 64
  kept : Keep s t [1,2,3,6,7]

theorem toDrain (p : At s 0xe56) (pos : gpr s 0 ≠ 0)
    (room : WritableRange s (gpr s 14) (gpr s 15).toNat)
    (low : Launch.Machine.textEnd ≤ (gpr s 14).toNat)
    (readable : RingReads s) (head : DataReadable s 0x10002f2b0 8) :
    ∃ t, ToDrain s t := by
  let n := min (gpr s 0).toNat (gpr s 15).toNat
  obtain ⟨a,pa,ka,count⟩ := selectCount p
  obtain ⟨b,pb,gb⟩ := loadHead pa.toAt (head.of_external_eq pa.mem)
  have cap : gpr a 15 = gpr s 15 := ka _ (by decide)
  have len : (gpr b 3).toNat = n := by rw [gb]; exact count
  have hd : gpr b 1 = memLoad s.external 0x10002f2b0 64 := by rw [gb,pa.mem]; rfl
  have kb : Keep s b [1,2,3,6,7] := by
    intro j free
    have ks : ∀ j : Reg, j ∉ ([1,2,3,6,7] : List Reg) → j ≠ 1 ∧ j ∉ ([3] : List Reg) :=
      by decide
    obtain ⟨ne,k⟩ := ks j free
    rw [gb,setReg,ite_eq_right ne,ka j k]
  rw [cap] at pb
  by_cases zero : gpr s 15 = 0
  · rw [ite_eq_left zero] at pb
    exact ⟨b,pa.walk.join pb.walk,pb.toAt,.still (pb.mem.trans pa.mem),len,hd,kb⟩
  rw [ite_eq_right zero] at pb
  obtain ⟨c,pc,gc⟩ := startCopy pb.toAt
  have pre := pa.join (pb.join pc)
  have delta : Binary.Change s c (gpr s 14).toNat ((gpr s 14).toNat+n) := .still pre.mem
  have small := (gpr s 0).isLt
  have v0 : 0 < (gpr s 0).toNat := by
    apply Nat.pos_of_ne_zero
    intro eq
    apply pos
    rw [← BitVec.toNat_inj]
    exact eq
  have v15 : 0 < (gpr s 15).toNat := by
    apply Nat.pos_of_ne_zero
    intro eq
    apply zero
    rw [← BitVec.toNat_inj]
    exact eq
  have sub : n ≤ (gpr s 15).toNat := Nat.min_le_right _ _
  have slice : WritableRange s (gpr s 14) n :=
    ⟨room.start,Nat.le_trans (Nat.add_le_add_left sub _) room.bound,
      fun j hj => room.bytes _ (Nat.lt_of_lt_of_le hj sub)⟩
  have atC : RingAt c (gpr s 14) n 0 := by
    refine ⟨pc.toAt,slice.move delta,low,by rw [gc]; rfl,?_,by rw [gc]; rfl,?_,
      fun j => delta.read (readable j),by unfold n; omega,
      Nat.lt_of_le_of_lt (Nat.min_le_left _ _) small⟩
    · rw [gc,← len,BitVec.ofNat_toNat,BitVec.setWidth_eq]
      rfl
    · rw [gc]
      exact kb 14 (by decide)
  obtain ⟨t,body⟩ := copyRing atC
  refine ⟨t,pre.walk.join body.path,body.here,delta.then body.changed,?_,?_,?_⟩
  · rw [body.kept 3 (by decide),gc]
    exact len
  · rw [body.kept 1 (by decide),gc]
    exact hd
  intro j free
  have subset : ∀ j : Reg, j ∉ ([1,2,3,6,7] : List Reg) →
      j ∉ ([2,7] : List Reg) ∧ j ≠ 2 ∧ j ≠ 6 := by decide
  obtain ⟨k,ne2,ne6⟩ := subset j free
  rw [body.kept j k,gc,setReg,ite_eq_right ne6,setReg,ite_eq_right ne2,kb j free]

omit [Separate σ] in
theorem ringReads (access : GlobalAccess s) : RingReads s := by
  intro i
  have n : i.toNat + 1 ≤ 65536 := i.isLt
  have range := (show NetRange Global.rcvbuf 65536 by decide).part n
  rw [bump,BitVec.ofNat_toNat] at range
  rw [BitVec.add_comm]
  exact access.read range

theorem toDrain_of_access (p : At s 0xe56) (pos : gpr s 0 ≠ 0)
    (room : WritableRange s (gpr s 14) (gpr s 15).toNat)
    (low : Launch.Machine.textEnd ≤ (gpr s 14).toNat)
    (access : GlobalAccess s) : ∃ t, ToDrain s t :=
  toDrain p pos room low (ringReads access) (access.read (by decide))

end JobChannel.HTTPS.Agent.ServiceElf.Transport.Recv
