import Harness.Proofs.ServiceHttpResponseStack

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Http.Cpu
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops
open Secure (globalEnd Point Mixed Environment dataStart)

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] {s t u root : X86.State σ} {ra : Word} {env : Environment σ}
    {i j n k lo hi : Nat} {vs : List Word} {raw : Bytes} {bs : List Bytes}

def slotAddr (s : X86.State σ) (off : Nat) := gpr s 5 + (-BitVec.ofNat 64 off)
def slot32 (s : X86.State σ) (off : Nat) := memLoad s.external (slotAddr s off) 32
def slot64 (s : X86.State σ) (off : Nat) := memLoad s.external (slotAddr s off) 64

structure FrameAt (s : X86.State σ) (i : Nat) : Prop where
  point : Point s i 20 []
  align : gpr s 5 = stackPtr s + 96
  high : (stackPtr s).toNat + 104 < 2^64
  locals : StackArea s (stackPtr s).toNat ((stackPtr s).toNat + 56)
  ro : ReadOnlyMapped s
  space : LineSpace s
  out : WritableRange s rawPtr bodyMax

theorem FrameAt.next (q : FrameAt s i) (site : At t j) (ch : Binary.Change s t lo hi)
    (cut : dataStart ≤ lo) (sp : stackPtr t = stackPtr s) (bp : gpr t 5 = gpr s 5) :
    FrameAt t j := by
  have p := q.point
  exact ⟨⟨⟨site.mapped,site.wide,site.ready,site.ip,by rw [sp]; exact p.bank.free.move ch,trivial⟩,
    by rw [sp]; exact p.high,p.acc.next ch⟩,by rw [sp,bp,q.align],by rw [sp]; exact q.high,
    by rw [sp]; exact q.locals.move ch,q.ro.move ch (Nat.le_trans (by decide) cut),
    q.space.move ch,q.out.move ch⟩

theorem FrameAt.path (q : FrameAt s i) (p : Path s t j) (sp : stackPtr t = stackPtr s)
    (bp : gpr t 5 = gpr s 5) : FrameAt t j :=
  q.next p.toAt (.still (hi := 0) p.mem) (Nat.le_refl _) sp bp

theorem FrameAt.addr (q : FrameAt s i) (off : Nat) (within : off ≤ 96) :
    (slotAddr s off).toNat + off = (stackPtr s).toNat + 96 := by
  have := q.high
  have bp : (gpr s 5).toNat = (stackPtr s).toNat + 96 := by
    rw [q.align,BitVec.toNat_add_of_lt] <;> simp only [show (96 : Word).toNat = 96 by rfl] <;> omega
  have size : (BitVec.ofNat 64 off).toNat = off := by
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  rw [slotAddr,← BitVec.sub_eq_add_neg,BitVec.toNat_sub_of_le (by change (BitVec.ofNat 64 off).toNat ≤ (gpr s 5).toNat; rw [bp,size]; omega),size,bp]
  omega

theorem FrameAt.access (q : FrameAt s i) (off n : Nat) (size : n = 4 ∨ n = 8)
    (l : 40+n ≤ off) (r : off ≤ 96) :
    DataReadable s (slotAddr s off) n ∧ DataWritable s (slotAddr s off) n := by
  have := q.addr off r
  exact q.locals _ n (.inr size) (by omega) (by omega)

theorem FrameAt.read (q : FrameAt s i) (off n : Nat) (size : n = 4 ∨ n = 8 := by decide)
    (l : 40+n ≤ off := by decide) (r : off ≤ 96 := by decide) :
    DataReadable s (slotAddr s off) n := (q.access off n size l r).1

theorem FrameAt.write (q : FrameAt s i) (off n : Nat) (size : n = 4 ∨ n = 8 := by decide)
    (l : 40+n ≤ off := by decide) (r : off ≤ 96 := by decide) :
    DataWritable s (slotAddr s off) n := (q.access off n size l r).2

theorem FrameAt.load (q : FrameAt s i) (ch : Binary.Change s t lo hi)
    (cut : hi ≤ (stackPtr s).toNat) (bp : gpr t 5 = gpr s 5)
    (off n : Nat) (r : off ≤ 96 := by decide) (small : n ≤ 64 := by decide) :
    memLoad t.external (slotAddr t off) n = memLoad s.external (slotAddr s off) n := by
  have addr := q.addr off r
  have high := q.high
  have eq : slotAddr t off = slotAddr s off := by rw [slotAddr,bp]; rfl
  rw [eq,loadAbove ch _ _ (by omega) (by omega)]

theorem FrameAt.slot (q : FrameAt s i) (ch : Binary.Change s t lo hi)
    (cut : hi ≤ (stackPtr s).toNat) (bp : gpr t 5 = gpr s 5)
    (off : Nat) (r : off ≤ 96 := by decide) :
    slot32 t off = slot32 s off ∧ slot64 t off = slot64 s off :=
  ⟨q.load ch cut bp off 32 r,q.load ch cut bp off 64 r⟩

theorem ResponseStack.height (h : ResponseStack s t ra)
    (top : globalEnd + 264 ≤ (stackPtr s).toNat) :
    (stackPtr t).toNat + 104 = (stackPtr s).toNat := by
  have dist := h.distance
  have bound := (stackPtr s).isLt
  have sp : stackPtr t = stackPtr s - (56+48) := by
    rw [← h.rsp,BitVec.add_assoc,BitVec.add_sub_cancel]
  rw [sp,BitVec.toNat_sub_of_le (by change 104 ≤ (stackPtr s).toNat; omega)]
  change (stackPtr s).toNat - 104 + 104 = _
  omega

theorem ResponseStack.frameAt (h : ResponseStack s t ra) (a : ResponseInput s ra) :
    FrameAt t 0x1beb ∧ InputDelta s t inBuf.toNat (stackPtr s).toNat := by
  have top : globalEnd + 264 ≤ (stackPtr s).toNat := a.point.high
  have eq := h.height top
  have dist := h.distance
  have ch := h.delta
  have high := (stackPtr s).isLt
  have area := a.stack.move ch
  have low : globalEnd ≤ (stackPtr s).toNat - 264 := by omega
  have cut := Nat.le_trans (by decide : floor ≤ globalEnd) low
  exact ⟨⟨⟨⟨h.here.mapped,h.here.wide,h.here.ready,h.here.ip,
      area.lower cut (by omega) (by omega),trivial⟩,by omega,a.point.acc.next ch⟩,
    h.aligned,by omega,fun x n size l r => area x n size (by omega) (by omega),
    a.literals.move ch (Nat.le_trans (by decide : 0x10002d498 ≤ globalEnd) (by omega)),
    a.parser.space.move ch,a.parser.output.move ch⟩,.stack ch (by omega) (Nat.le_refl _)⟩

end JobChannel.HTTPS.Agent.ServiceElf.Http.Cpu
