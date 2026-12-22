import Harness.Proofs.ToolsSharedStores

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

namespace JobChannel.HTTPS.Agent.ToolsShared
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open _root_.JobChannel.Harness _root_.JobChannel.Harness.Tools ToolsArgs

variable {m m' m'' : Mem} {s t a u : CPU} {x y : Word} {P Q : Nat → Prop}
  {n i j k : Nat} {b : UInt8} {xs ys raw out buf : Bytes} {c : Region}
variable {tool : Tool} {d : ObjData} {st pc : Nat} {v second value : Bool}

def AuxArea (s : CPU) (j : Nat) := 0x103ef0000 ≤ j ∧
  (j+128 < (stackPtr s).toNat ∨ ((stackPtr s).toNat ≤ j+96 ∧ j+72 < (stackPtr s).toNat))

def HelperArea (s : CPU) (j : Nat) := AuxArea s j ∨ SpanAt (slot s 56) 8 j ∨
  (0x10000c0c0 ≤ j ∧ j < 0x10001c0d0) ∨ (0x10002c0d0 ≤ j ∧ j < 0x100041000)

theorem helperSlots (p : ParserSite s tool) (c : Changed m m' (HelperArea s)) :
    Changed m m' (ObjectArea s) := by
  have := p.slot (i := 56) (by decide)
  have := p.low
  exact c.widen (by unfold HelperArea AuxArea SpanAt ObjectArea; intros; omega)

theorem Ledger.next (p : ParserSite s tool) (h : Ledger s tool 10 d m)
    {e : ObjData} (c : Changed m m' (HelperArea s)) (tail : ∃ xs, d.rest = xs ++ e.rest)
    (cur : memLoad m' (slot s 56) 64 = objCur s e.rest)
    (f : Chunk m' 0x10002c0d0 256 e.out.first)
    (g : Chunk m' 0x100040220 256 e.out.second)
    (v : Chunk m' 0x100030210 65537 e.out.value)
    (t : Chunk m' tempPtr 65537 e.temp) : Ledger s tool 10 e m' := by
  have := p.slot (i := 56) (by decide)
  have := p.low
  have all := helperSlots p c
  obtain ⟨xs,eq⟩ := tail
  have len := h.size
  rw [eq,List.length_append] at len
  refine ⟨h.writes.trans all,h.suffix p all eq,by omega,
    keepSlot p c (by decide) (by decide) ?_ h.tag,fun _ => cur,
    fun w => keepSlot p c (by decide) (by decide) ?_ (h.last w),
    fun _ => f,fun _ => g,fun _ => v,t,
    fun w => keepSlot p c (by decide) (by decide) ?_ (h.saveS w),
    fun w => keepSlot p c (by decide) (by decide) ?_ (h.saveV w),
    fun w => keepSlot p c (by decide) (by decide) ?_ (h.saveK w),
    fun w => keepSlot p c (by decide) (by decide) ?_ (h.saveF w),
    fun w => keepSlot p c (by decide) (by decide) ?_ (h.saveW w),
    fun h => False.elim (by omega)⟩ <;> unfold HelperArea AuxArea SpanAt <;> intros <;> omega

theorem Ledger.aux (p : ParserSite s tool) (h : Ledger s tool 10 d m)
    (c : Changed m m' (AuxArea s)) : Ledger s tool 10 d m' := by
  have := p.low
  have tmp : tempPtr.toNat = 0x10000c0c0 := rfl
  have fst : (0x10002c0d0 : Word).toNat = 0x10002c0d0 := rfl
  have snd : (0x100040220 : Word).toNat = 0x100040220 := rfl
  have val : (0x100030210 : Word).toNat = 0x100030210 := rfl
  exact h.next p (c.widen fun _ => Or.inl) ⟨[],rfl⟩
    (keepSlot p c (by decide) (by decide) (by unfold AuxArea; intros; omega) (h.cur (by decide)))
    ((h.first (by decide)).keep c (by decide) (by unfold AuxArea; intros; omega))
    ((h.second (by decide)).keep c (by decide) (by unfold AuxArea; intros; omega))
    ((h.val (by decide)).keep c (by decide) (by unfold AuxArea; intros; omega))
    (h.temp.keep c (by decide) (by unfold AuxArea; intros; omega))

theorem ParserSite.child (p : ParserSite s tool) (f : ObjFrame s a m pc) : Room a := by
  have := p.call
  have := p.low
  have := p.high
  unfold Room; rw [f.sp]; omega

theorem ParserSite.enter (p : ParserSite s tool) (f : ObjFrame s a m pc) :
    Changed m a.external (SpanAt (objSP s - 8) 8) := by
  have := p.call
  have := p.low
  have := p.high
  rw [f.mem]
  exact change _ _ _ (by omega)

theorem ParserSite.spill (p : ParserSite s tool) (f : ObjFrame s a m pc) :
    Changed m (libSpill a) (AuxArea s) := by
  have := p.call
  have := p.low
  have := (p.child f).push
  have := congrArg BitVec.toNat f.sp
  exact ((p.enter f).widen (by unfold SpanAt AuxArea; intros; omega)).trans
    ((ToolsShared.spill (p.child f)).widen (by unfold SpanAt AuxArea; intros; omega))

theorem Ledger.target (p : ParserSite s tool) (h : Ledger s tool 10 d m) (f : ObjFrame s a m pc) :
    (stackTop a).toNat < memoryLimit Mem := by
  have := p.call
  have := p.low
  have := p.high
  change (memLoad a.external (stackPtr a) 64).toNat < _
  rw [f.sp,f.mem,(h.mem p).self _ _ (.inr (by omega)) (by decide) (by decide)]
  have ret := f.caller
  simp only [parserReturns,List.mem_cons,List.not_mem_nil,or_false] at ret
  rcases ret with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem Ledger.stringSite (p : ParserSite s tool) (h : Ledger s tool 10 d m)
    (f : ObjFrame s a m pc) (src : gpr a 7 = slot s 56) (dst : gpr a 6 = stringAddr s value) :
    StringSite a d.rest := by
  have := p.slot (i := 56) (by decide)
  have := p.call
  have := p.low
  have := p.high
  have := p.size
  have := p.endPos
  have := p.pos h.size
  have := h.size
  have c := p.enter f
  have cur : startPtr a = objCur s d.rest := by
    rw [startPtr,src]
    exact keepSlot p c (by decide) (by decide) (by unfold SpanAt; intros; omega) (h.cur (by decide))
  refine ⟨c.live (h.mem p),p.child f,by rw [src,f.sp]; omega,by rw [src]; omega,?_,
    by rw [cur]; exact c.bytes h.input (by omega) (by unfold SpanAt; intros; omega),
    by rw [cur]; omega,by rw [cur]; omega,?_,h.target p f⟩
  · rw [dst,stringAddr,p.val]
    cases value <;> decide
  · have next : slot s 56 + 8 = slot s 48 := by rw [slot,slot,BitVec.add_assoc]; rfl
    rw [src,next,inputPtr,cur,objCur,BitVec.sub_add_cancel]
    exact keepSlot p c (by decide) (by decide) (by unfold SpanAt; intros; omega) (h.last (by decide))

theorem Ledger.pathSite (p : ParserSite s tool) (h : Ledger s tool 10 d m)
    (f : PathFrame s a m second) (shape : d.temp = xs ++ [0]) (clean : 0 ∉ xs) :
    PathSite a xs (tool.tag == 0) := by
  have sp : stackPtr a = objSP s := f.sp
  have := p.sp
  have := p.low
  have := p.high
  have := p.room.sp 1 (by decide)
  have len := h.temp.bound
  rw [shape,List.length_append,List.length_singleton] at len
  refine ⟨by rw [f.mem]; exact h.mem p,by rw [sp]; omega,by rw [sp]; omega,by rw [f.bp,sp]; omega,
    ?_,by rw [f.mem,← shape]; exact h.temp.data,by omega,clean,?_⟩
  · rw [f.dst,pathAddr,p.first,p.second]; cases second <;> decide
  · rw [f.mem,f.bp]
    change (memLoad m (slot s 60) 32 == 0) = _
    rw [h.tag]; cases tool <;> decide

end JobChannel.HTTPS.Agent.ToolsShared
