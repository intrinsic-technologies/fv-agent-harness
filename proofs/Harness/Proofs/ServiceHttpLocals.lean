import Harness.Proofs.ServiceHttpParseStep

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Http.Cpu
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops
open Secure (globalEnd Point Environment dataStart)
open ToolsArgs (Instruction CStringAt)

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] {s t u root : X86.State σ} {ra x : Word} {env : Environment σ}
    {i j n k lo hi : Nat} {xs ys raw : Bytes} {bs ds : List Bytes} {ans : Option Bytes}
    {op : Instruction σ} {v : BitVec n}

structure Local (s t : X86.State σ) (j top : Nat) : Prop where
  walk : Walk s t
  here : FrameAt t j
  sp : stackPtr t = stackPtr s
  bp : gpr t 5 = gpr s 5
  ch : Binary.Change s t globalEnd ((stackPtr s).toNat+top)

theorem Local.widen (h : Local s t j k) (n : Nat) (size : k ≤ n := by decide) :
    Local s t j n := ⟨h.walk,h.here,h.sp,h.bp,h.ch.expand (Nat.le_refl _) (by omega)⟩

theorem Local.then (h : Local s t i k) (q : Local t u j k) : Local s u j k := by
  have ch := q.ch
  rw [h.sp] at ch
  exact ⟨h.walk.join q.walk,q.here,q.sp.trans h.sp,q.bp.trans h.bp,h.ch.then ch⟩

theorem Local.path (q : FrameAt s i) (h : Path s t j) (sp : stackPtr t = stackPtr s)
    (bp : gpr t 5 = gpr s 5) : Local s t j k :=
  ⟨h.walk,q.path h sp bp,sp,bp,.still h.mem⟩

theorem Local.ahead (h : Local s t j k) (a : ReadAhead s xs) : ReadAhead t xs :=
  keepAhead a h.ch (by decide) (by decide)

theorem Local.count (h : Local s t j k) : metaCount t = metaCount s := by
  rw [metaCount,loadBefore h.ch _ _ (by decide) (by decide)]; rfl

theorem Local.string (h : Local s t j k) (a : CStringAt s x xs)
    (low : x.toNat + xs.length + 1 ≤ globalEnd) : CStringAt t x xs :=
  ⟨a.src.move h.ch (by rw [List.length_append,List.length_singleton]; exact low) (by decide),
    a.clean⟩

theorem Local.line (h : Local s t j k) (a : LineData s xs ys n) : LineData t xs ys n := by
  have room := a.room
  have low : lineBuf.toNat+8193 ≤ globalEnd := by decide
  exact ⟨h.string a.src (by omega),a.room,h.ahead a.ahead,h.count.trans a.count,a.limit⟩

theorem Local.slot (h : Local s t j k) (q : FrameAt s i) (off : Nat)
    (high : off+k ≤ 96 := by decide) :
    slot32 t off = slot32 s off ∧ slot64 t off = slot64 s off := by
  have addr := q.addr off (by omega)
  have top := q.high
  have eq : slotAddr t off = slotAddr s off := by rw [slotAddr,h.bp]; rfl
  exact ⟨by rw [slot32,eq,loadAbove h.ch _ _ (by omega)
    (by change (slotAddr s off).toNat + 4 ≤ _; omega)]; rfl,
    by rw [slot64,eq,loadAbove h.ch _ _ (by omega)
      (by change (slotAddr s off).toNat + 8 ≤ _; omega)]; rfl⟩

structure SlotPut (s t : X86.State σ) (j off : Nat) {n : Nat} (v : BitVec n) : Prop where
  run : Local s t j (96-off+n/8)
  regs : gpr t = gpr s
  store : PutBlock s t j (slotAddr s off) v
  value : memLoad t.external (slotAddr t off) n = v

theorem SlotPut.other [Separate σ] (w : SlotPut s t j k v) (q : FrameAt s i)
    (off m : Nat) (range : k ≤ 96 := by decide) (size : off ≤ 96 := by decide)
    (small : m ≤ 64 := by decide)
    (away : k + m/8 ≤ off ∨ off + n/8 ≤ k := by decide) :
    memLoad t.external (slotAddr t off) m = memLoad s.external (slotAddr s off) m := by
  have addr := q.addr off size
  have put := q.addr k range
  have high := q.high
  have eq : slotAddr t off = slotAddr s off := by rw [slotAddr,w.run.bp]; rfl
  rw [eq]
  rcases away with h|h
  · exact loadBefore w.store.change _ _ (by omega) (Nat.le_of_lt (slotAddr s k).isLt)
  · exact loadAbove w.store.change _ _ (by omega) (by omega)

theorem FrameAt.put [Separate σ] (q : FrameAt s i) (next off : Nat) (val : BitVec n)
    (pin : Slice ServiceElf.image op.off op.raw) (pre : op.pre s)
    (dst : (op.effect s).rip = pcAt next)
    (put : (op.effect s).writes = [⟨(Operand.mem (slotAddr s off) : Operand n),val⟩])
    (size : n = 32 ∨ n = 64 := by decide)
    (low : 40+n/8 ≤ off := by decide) (high : off ≤ 96 := by decide) :
    ∃ t, SlotPut s t next off val := by
  have addr := q.addr off high
  have top := q.point.top
  have w := q.write off (n/8) (by omega) low high
  obtain ⟨t,here,st⟩ := q.point.here.store (op := op) next _ val w
    (Nat.le_trans (by decide : Launch.Machine.textEnd ≤ globalEnd) (by omega)) pin pre dst put
  have sp : stackPtr t = stackPtr s := congrFun st.regs 4
  have bp : gpr t 5 = gpr s 5 := congrFun st.regs 5
  have ch := st.change.expand (a := globalEnd) (b := (stackPtr s).toNat+(96-off+n/8))
    (by omega) (by omega)
  have eq : slotAddr t off = slotAddr s off := by rw [slotAddr,bp]; rfl
  refine ⟨t,⟨walk_one st.next,q.next here ch (by decide) sp bp,sp,bp,ch⟩,st.regs,st,?_⟩
  rw [eq,readBack st (by omega) (by omega)]

end JobChannel.HTTPS.Agent.ServiceElf.Http.Cpu
