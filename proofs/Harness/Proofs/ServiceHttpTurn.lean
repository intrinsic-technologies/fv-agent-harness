import Harness.Proofs.ServiceHttpRoom

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Http.Cpu
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Secure (Delta Point globalEnd dataStart)

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] {s t u root : X86.State σ} {key body xs : Bytes}
    {i j k m n lo hi : Nat} {ra p : Word}

structure PostDelta (s t : X86.State σ) (hi : Nat) : Prop where
  change : Binary.Change s t dataStart hi
  keep : ∀ a : Word, 0x10016067c ≤ a.toNat → a.toNat < 0x1013e7db0 →
    PhysicalMemory.read t.external a = PhysicalMemory.read s.external a

  fixed : Fixed s t

theorem PostDelta.tls (d : Delta s t hi) : PostDelta s t hi :=
  ⟨d.change,fun a left right => d.keep a (.inl ⟨left,right⟩),.tls d⟩

theorem PostDelta.join (h : PostDelta s t hi) (q : PostDelta t u hi) : PostDelta s u hi :=
  ⟨h.change.then q.change,fun a l r => (q.keep a l r).trans (h.keep a l r),h.fixed.join q.fixed⟩

theorem PostDelta.widen (d : PostDelta s t lo) (bound : lo ≤ hi) : PostDelta s t hi :=
  ⟨d.change.expand (Nat.le_refl _) bound,d.keep,d.fixed⟩

theorem PostDelta.source (d : PostDelta s t hi) (src : ByteSource s p xs)
    (left : 0x10016067c ≤ p.toNat) (right : p.toNat + xs.length ≤ 0x1013e7db0) :
    ByteSource t p xs := by
  refine ⟨fun i lt => d.change.read (src.read i lt),?_⟩
  intro i lt
  have addr : (bump p i).toNat = p.toNat + i := by
    rw [bump,BitVec.toNat_add_of_lt] <;> simp only [BitVec.toNat_ofNat] <;> omega
  rw [d.keep _ (by omega) (by omega)]
  exact src.data _ lt

theorem PostDelta.moveKey (d : PostDelta s t hi) (h : KeyAt s key) : KeyAt t key := by
  have bound := h.bound
  have limit : keyPtr.toNat + 1024 ≤ 0x1013e7db0 := by decide
  refine ⟨Eq.trans (congrArg BitVec.toNat ?_) h.size,d.change.read h.read,
    d.source h.bytes (by decide) (by omega),h.pos,h.bound⟩
  apply memLoad_congr
  intro i lt
  have small : i < 4 := lt
  unfold memByte
  have addr : (lengthPtr + BitVec.ofNat 64 i).toNat = 0x100de79ac + i := by
    rw [BitVec.toNat_add_of_lt] <;>
      simp only [show lengthPtr.toNat = 0x100de79ac by rfl,BitVec.toNat_ofNat] <;> omega
  rw [d.keep _ (by omega) (by omega)]

theorem PostDelta.moveBody (d : PostDelta s t hi) (h : BodyAt s p body) : BodyAt t p body :=
  ⟨d.source h.src (Nat.le_trans (by decide) h.low) (Nat.le_trans h.high (by decide)),
    h.low,h.high,h.positive,h.bound⟩

theorem PostFrame.read (q : PostFrame root s ra i) (path : Path s t j)
    (sp : stackPtr t = stackPtr s) (bp : gpr t 5 = gpr s 5) : PostFrame root t ra j :=
  q.change path.toAt (.still (lo := 0) (hi := 0) path.mem) (Nat.zero_le _) sp bp

theorem PostFrame.descend [Separate σ] (q : PostFrame root s ra i)
    (c : Called s t u j k m) (small : n ≤ 33) :
    Point u k n [pcAt m] ∧ Delta s u (stackPtr s).toNat ∧
      (stackPtr u).toNat + 8 = (stackPtr s).toNat ∧ stackPtr u + 8 = stackPtr s := by
  have p := q.point
  have ch : Binary.Change s t 0 0 := .still c.path.mem
  have before : Point t j (n+1) [] := by
    refine ⟨⟨c.path.mapped,c.path.wide,c.path.ready,c.path.ip,?_,trivial⟩,?_,p.acc.next ch⟩
    · rw [c.rsp]; exact (p.bank.free.fewer (by omega)).move ch
    · rw [c.rsp]; have := p.high; omega
  obtain ⟨point,d,_,dist⟩ := before.push c.push
  rw [c.rsp] at d dist
  exact ⟨point,(Delta.same c.path.mem).join d,dist,by rw [c.sp,pushAddr,BitVec.sub_add_cancel]⟩

theorem BeforeHeader.carry (q : BeforeHeader root s ra i key body) (h : At t j)
    (d : PostDelta s t (stackPtr s).toNat)
    (sp : stackPtr t = stackPtr s) (regs : ∀ r ∈ ([5,12,13,14,15] : List Reg),
      gpr t r = gpr s r) : BeforeHeader root t ra j key body := by
  have bp := regs 5 (by decide)
  have desc : descriptor t = descriptor s := by rw [descriptor,descriptor,bp]
  refine ⟨q.frame.change h d.change (by omega) sp bp,?_,q.scratch.move d.change sp,
    q.ro.move d.change (by decide),?_,d.moveKey q.keyData,(regs 13 (by decide)).trans q.access,
    (regs 14 (by decide)).trans q.output,?_⟩
  · rw [sp,desc]; exact q.buf.above d.change (Nat.le_refl _)
  · rw [regs 15 (by decide)]; exact d.moveBody q.payload
  · rw [dword,regs 12 (by decide)]; exact q.num

variable [Separate σ] [StackModel σ]

end JobChannel.HTTPS.Agent.ServiceElf.Http.Cpu
