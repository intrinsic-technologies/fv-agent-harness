import Harness.Proofs.ServiceSecureName
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1500000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Secure
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] {s t u root : X86.State σ} {env : Environment σ}
    {i j k n : Nat} {vs : List Word} {v a : Word} {c : Region}

namespace Setup
open ToolsArgs (LibLayout libSpill writePrefix CopyInput WriteLayout)
variable [Separate σ] {ra x : Word} {bs : Bytes}

theorem prefixChange (room : WritableRange s (gpr s 7) bs.length)
    (eq : u.external = libSpill s) (done : t.external = writePrefix s bs i) (le : i ≤ bs.length) :
    Binary.Change u t (gpr s 7).toNat ((gpr s 7).toNat+i) := by
  induction i generalizing t with
  | zero => exact .still (done.trans eq.symm)
  | succ i ih =>
    let a : X86.State σ := { s with external := writePrefix s bs i }
    have lt : i < bs.length := le
    have early := ih (t := a) rfl (Nat.le_of_lt lt)
    rw [writePrefix] at done
    have last : Binary.Change a t (bump (gpr s 7) i).toNat ((bump (gpr s 7) i).toNat+1) :=
      Binary.store (s := a) done (Nat.le_trans (room.bytes i lt).low MemoryLayout.limit_le)
    have addr := room.address lt
    exact (early.expand (Nat.le_refl _) (by omega)).then (last.expand (by omega) (by omega))

theorem prefixData (room : WritableRange s (gpr s 7) bs.length) (eq : u.external = libSpill s)
    (ch : Binary.Change s u j k) (le : i ≤ bs.length) (done : t.external = writePrefix s bs i) :
    ∀ n, n < i → ∀ h : n < bs.length, PhysicalMemory.read t.external (bump (gpr s 7) n) = some bs[n] := by
  induction i generalizing t with
  | zero => intro n lt; exact (Nat.not_lt_zero n lt).elim
  | succ i ih =>
    let a : X86.State σ := { s with external := writePrefix s bs i }
    have lt : i < bs.length := le
    have early := prefixChange (t := a) room eq rfl (Nat.le_of_lt lt)
    have w := early.write (ch.write (room.bytes i lt))
    rw [writePrefix,List.getElem?_eq_getElem lt,Option.getD_some] at done
    have last : Binary.Change a t (bump (gpr s 7) i).toNat ((bump (gpr s 7) i).toNat+1) :=
      Binary.store (s := a) done (Nat.le_trans w.low MemoryLayout.limit_le)
    intro n hn h
    by_cases same : n = i
    · subst n
      rw [done]
      have read := memStore_read_self a.external _ bs[i].toBitVec
        (by decide) w.mem w.low 0 (by decide)
      rw [show bump (gpr s 7) i + BitVec.ofNat 64 0 = bump (gpr s 7) i by simp] at read
      exact read.trans (congrArg some ((show ∀ b : UInt8, storedByte b.toBitVec 0 = b by decide) _))
    rw [last.other _ (.inl (by rw [room.address h,room.address lt]; omega))]
    exact ih (t := a) (Nat.le_of_lt lt) rfl n (by omega) h

theorem copyLayout (p : Point s 0x1f 7 [ra]) (limit : ra.toNat < memoryLimit σ)
    (room : WritableRange s (gpr s 7) bs.length) (dest : gpr s 7 = stackPtr s + 8)
    (mac : gpr s 6 = accessAddr) (data : ByteSource s accessAddr bs) (len : bs.length = 6) :
    WriteLayout Ulib.memcpyCode s bs ∧ CopyInput s bs := by
  have l := lib p limit Ulib.memcpyFound
  let a : X86.State σ := { s with external := libSpill s }
  have m : a.external = libSpill s := rfl
  have high : globalEnd ≤ (stackPtr s).toNat-8 := by have := p.high; omega
  have ch := spill p m
  have small := (stackPtr s).isLt
  have pos : (gpr s 7).toNat = (stackPtr s).toNat + 8 := by
    have w := p.bank.used.1.low
    have top : memoryLimit σ + 2^32 ≤ 2^64 := MemoryLayout.limit_room
    rw [dest,BitVec.toNat_add_of_lt] <;> simp only [show (8 : Word).toNat = 8 by rfl] <;> omega
  have code : ∀ i, i ≤ bs.length → ∀ t : X86.State σ, t.external = writePrefix s bs i →
      CodeIn Ulib.memcpyCode.code t := by
    intro i le t e
    have d := prefixChange room m e le
    have joined := (ch.expand (Nat.le_refl _) (by omega)).then (d.expand (by omega) (Nat.le_refl _))
    exact slice_code (p.toFrame.next joined (Nat.le_trans (by decide) high)) Ulib.memcpyFound
  refine ⟨⟨l,code,?_,code _ (Nat.le_refl _),?_,l.target⟩,?_⟩
  · intro i lt t e
    exact (prefixChange room m e (Nat.le_of_lt lt)).write (ch.write (room.bytes i lt))
  · intro t e
    have d := prefixChange room m e (Nat.le_refl _)
    obtain ⟨w,v,r,q⟩ := l.slot a m
    have push : (pushAddr s).toNat = (stackPtr s).toNat-8 :=
      BitVec.toNat_sub_of_le (by change 8 ≤ (stackPtr s).toNat; have := p.high; omega)
    exact ⟨d.read w,(loadBelow d (by change (pushAddr s).toNat+8 ≤ _; omega)
      (Nat.le_of_lt (gpr s 7).isLt)).trans v,d.read r,
      (loadBelow d (by change (stackPtr s).toNat+8 ≤ _; omega) (Nat.le_of_lt (gpr s 7).isLt)).trans q⟩
  · intro i lt t e
    have d := prefixChange room m e (Nat.le_of_lt lt)
    have bound : accessAddr.toNat + bs.length ≤ globalEnd := by rw [len]; decide
    have x := data.move ch (Nat.le_trans bound high) (by omega)
    have y := x.move d (by omega) (Nat.le_of_lt (gpr s 7).isLt)
    rw [mac,List.getElem?_eq_getElem lt,Option.getD_some]
    refine ⟨y.read i lt,memLoad_eq_of_memByte (by decide) ?_⟩
    intro j hj
    have zero : j = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hj)
    rw [zero,show bump accessAddr i + BitVec.ofNat 64 0 = bump accessAddr i by simp,
      memByte,y.data i lt]
    exact (show ∀ b : UInt8, b = storedByte b.toBitVec 0 by decide) _

end Setup
end JobChannel.HTTPS.Agent.ServiceElf.Secure
