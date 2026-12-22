import Harness.Proofs.ProcessTransportRecvByte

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

structure RingAt (s : X86.State σ) (dst : Word) (n i : Nat) : Prop where
  here : At s 0xe75
  room : WritableRange s dst n
  low : Launch.Machine.textEnd ≤ dst.toNat
  index : gpr s 2 = BitVec.ofNat 64 i
  count : gpr s 3 = BitVec.ofNat 64 n
  base : gpr s 6 = 0x10004f320
  output : gpr s 14 = dst
  reads : RingReads s
  more : i < n
  size : n < 2^64

structure Copied (s t : X86.State σ) (dst : Word) (n : Nat) : Prop where
  path : CertWalk s t
  here : At t 0xe8b
  changed : Binary.Change s t dst.toNat (dst.toNat + n)
  kept : Keep s t [2,7]

variable {dst : Word} {n i : Nat}

private theorem copyAux (fuel : Nat) (a : RingAt s dst n i) (left : i + fuel = n) :
    ∃ t, Copied s t dst n := by
  induction fuel generalizing s i with
  | zero => have := a.more; omega
  | succ fuel ih =>
    obtain ⟨b,pb,kb⟩ := ringLoad a.here a.base a.reads
    have first : Binary.Change s b dst.toNat (dst.toNat+n) := .still pb.mem
    obtain ⟨c,pc,w⟩ := ringStore pb.toAt (a.room.move first) a.low
      ((kb 2 (by decide)).trans a.index) ((kb 14 (by decide)).trans a.output) a.more
    obtain ⟨d,pd,gd⟩ := ringContinue pc
    have path : CertWalk s d := pb.walk.join ((CertWalk.one w.cert).join pd.walk)
    have bound := a.room.address a.more
    have more := a.more
    have delta : Binary.Change s d dst.toNat (dst.toNat+n) :=
      (first.then (w.change.expand (by omega) (by omega))).then (.still pd.mem)
    have kept : Keep s d [2,7] := by
      intro j free
      simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at free
      rw [gd,w.regs,setReg,ite_eq_right free.1]
      exact kb j (by simpa using free.2)
    have add : gpr c 2 + 1 = BitVec.ofNat 64 (i+1) := by
      rw [w.regs,kb 2 (by decide),a.index,BitVec.ofNat_add]
      rfl
    have count : gpr c 3 = BitVec.ofNat 64 n := by rw [w.regs,kb 3 (by decide),a.count]
    by_cases last : n = i + 1
    · have done : gpr c 3 = gpr c 2 + 1 := by rw [count,add,last]
      rw [ite_eq_left done] at pd
      exact ⟨d,path,pd.toAt,delta,kept⟩
    · have next : gpr c 3 ≠ gpr c 2 + 1 := by
        rw [count,add]
        intro eq
        have same := congrArg BitVec.toNat eq
        have small := a.size
        rw [BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt small,
          Nat.mod_eq_of_lt (by omega)] at same
        exact last same
      rw [ite_eq_right next] at pd
      have b : RingAt d dst n (i+1) := ⟨pd.toAt,a.room.move delta,a.low,by rw [gd]; exact add,
        (kept 3 (by decide)).trans a.count,(kept 6 (by decide)).trans a.base,
        (kept 14 (by decide)).trans a.output,fun j => delta.read (a.reads j),by omega,a.size⟩
      obtain ⟨t,tail⟩ := ih b (by omega)
      exact ⟨t,path.join tail.path,tail.here,delta.then tail.changed,
        fun j ok => (tail.kept j ok).trans (kept j ok)⟩

theorem copyRing (a : RingAt s dst n i) : ∃ t, Copied s t dst n :=
  copyAux (n-i) a (by have := a.more; omega)

end JobChannel.HTTPS.Agent.ServiceElf.Transport.Recv
