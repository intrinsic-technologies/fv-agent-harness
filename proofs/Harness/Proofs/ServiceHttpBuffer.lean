import Harness.Proofs.ServiceHttpSetup
import Harness.Proofs.ServiceElfBufferStr

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Http.Cpu
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Buffer (Space Appended)

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] {s t u : X86.State σ} {pre xs : Bytes}
    {i j n spill lo hi : Nat} {ra base d : Word}

def used (pre : Bytes) := BitVec.ofNat 64 pre.length

structure RequestSpace (s : X86.State σ) (base d : Word) : Prop where
  extent : base.toNat + 1416 = d.toNat
  bound : d.toNat + 28 ≤ 2^64
  pointer : DataReadable s d 8
  count : DataReadable s (d+8) 8
  cap : DataReadable s (d+16) 8
  overflow : DataReadable s (d+24) 4
  lengthSlot : DataWritable s (d+8) 8
  room : WritableRange s base 1408
  loads : ∀ i, i < 1408 → DataReadable s (bump base i) 1

theorem RequestSpace.change (q : RequestSpace s base d) (ch : Binary.Change s t lo hi) :
    RequestSpace t base d :=
  ⟨q.extent,q.bound,ch.read q.pointer,ch.read q.count,ch.read q.cap,ch.read q.overflow,
    ch.write q.lengthSlot,q.room.move ch,fun i lt => ch.read (q.loads i lt)⟩

theorem RequestSpace.offsets (q : RequestSpace s base d) :
    (d+8).toNat = d.toNat+8 ∧ (d+16).toNat = d.toNat+16 ∧ (d+24).toNat = d.toNat+24 := by
  have := q.bound
  constructor
  · rw [BitVec.toNat_add_of_lt] <;> simp only [show (8 : Word).toNat = 8 by rfl] <;> omega
  constructor
  · rw [BitVec.toNat_add_of_lt] <;> simp only [show (16 : Word).toNat = 16 by rfl] <;> omega
  · rw [BitVec.toNat_add_of_lt] <;> simp only [show (24 : Word).toNat = 24 by rfl] <;> omega

structure RequestAt (s : X86.State σ) (base d : Word) (pre : Bytes) : Prop
    extends RequestSpace s base d where
  start : memLoad s.external d 64 = base
  length : memLoad s.external (d+8) 64 = used pre
  size : memLoad s.external (d+16) 64 = 1408
  clear : memLoad s.external (d+24) 32 = 0
  fits : pre.length < 1408
  bytes : Resident s.external base pre

theorem requestInit (q : RequestSpace s base d) (e : EmptyHeader s d base) :
    RequestAt s base d [] :=
  ⟨q,e.base,e.used,e.cap,e.flag,by decide,fun i lt => by simp at lt⟩

theorem RequestAt.source (a : RequestAt s base d pre) : ByteSource s base pre :=
  ⟨fun i lt => a.loads i (Nat.lt_trans lt a.fits),a.bytes⟩

theorem RequestAt.countValue (a : RequestAt s base d pre) : (used pre).toNat = pre.length := by
  have := a.fits
  rw [used,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]

theorem loadAbove (ch : Binary.Change s t lo hi) (x : Word) (n : Nat)
    (bound : hi ≤ x.toNat) (small : x.toNat + n/8 ≤ 2^64) :
    memLoad t.external x n = memLoad s.external x n := by
  apply memLoad_congr
  intro i lt
  have bound' : i < n/8 := lt
  unfold memByte
  rw [ch.other]
  right
  rw [BitVec.toNat_add_of_lt] <;> simp only [BitVec.toNat_ofNat] <;> omega

theorem RequestAt.above (a : RequestAt s base d pre) (ch : Binary.Change s t lo hi)
    (apart : hi ≤ base.toNat) : RequestAt t base d pre := by
  obtain ⟨d8,d16,d24⟩ := a.offsets
  have limit := a.bound
  have size := a.extent
  have len := a.fits
  exact ⟨a.toRequestSpace.change ch,(ch.above (by omega) a.pointer).trans a.start,
    (ch.above (by omega) a.count).trans a.length,(ch.above (by omega) a.cap).trans a.size,
    (loadAbove ch _ _ (by omega) (by omega)).trans a.clear,a.fits,
    ch.higher a.bytes apart (by omega)⟩

theorem RequestAt.space (a : RequestAt s base d pre) (ptr : gpr s 7 = d)
    (below : (stackPtr s).toNat + 8 ≤ base.toNat)
    (fits : (pre ++ xs).length < 1408) (pos : 0 < xs.length) :
    Space s d base (used pre) 1408 xs := by
  rw [List.length_append] at fits
  refine ⟨ptr,a.pointer,a.count,a.cap,a.lengthSlot,a.start,a.length,a.size,
    by rw [a.countValue]; exact fits,pos,below,by have := a.extent; change base.toNat + 1408 ≤ _; omega,?_⟩
  have room := a.room.bound
  rw [BitVec.add_comm]
  exact a.room.slice (i := pre.length) (by omega) (by omega)

theorem RequestAt.append (a : RequestAt s base d pre)
    (space : Space s d base (used pre) 1408 xs)
    (app : Appended s t ra d base (used pre) xs spill) :
    Binary.Change s t ((stackPtr s).toNat - spill) (d.toNat + 16) ∧
      RequestAt t base d (pre ++ xs) := by
  obtain ⟨b,c,stack,copy,len⟩ := app.patch
  obtain ⟨d8,d16,d24⟩ := a.offsets
  have high := a.bound
  have end_ := a.extent
  have below := space.lower
  have enough : (used pre).toNat + xs.length < 1408 := space.fits
  have dst := space.ranges.1
  have total : (pre ++ xs).length < 1408 := by
    rw [List.length_append,← a.countValue]; exact enough
  have ch : Binary.Change s t ((stackPtr s).toNat - spill) (d.toNat + 16) :=
    ((stack.expand (Nat.le_refl _) (by omega)).then (copy.expand (by omega) (by omega))).then
      (len.expand (by omega) (by omega))
  have prior : Binary.Change s c ((stackPtr s).toNat - spill) d.toNat :=
    (stack.expand (Nat.le_refl _) (by omega)).then (copy.expand (by omega) (by omega))
  have within := d.isLt
  refine ⟨ch,a.toRequestSpace.change ch,?_,?_,(ch.above (by omega) a.cap).trans a.size,
    (loadAbove ch _ _ (by omega) (by omega)).trans a.clear,total,
    app.append space a.bytes a.countValue.symm⟩
  · rw [loadBefore len _ _ (by omega) (by omega),prior.above (Nat.le_refl _) a.pointer,a.start]
  · rw [app.len,used,used,List.length_append,BitVec.ofNat_add]

end JobChannel.HTTPS.Agent.ServiceElf.Http.Cpu
