import Harness.Proofs.ToolsSharedNested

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

theorem Ledger.read (p : ParserSite s tool) (h : Ledger s tool 10 d m)
    (f : ObjFrame s a m pc) (src : gpr a 7 = slot s 56) (dst : gpr a 6 = stringAddr s value)
    (w : StringWrites a d.rest (d.rest.length - (string d.rest).rest.length)
      (string d.rest).stores m')
    (tail : d.rest.drop (d.rest.length - (string d.rest).rest.length) = (string d.rest).rest) :
    Ledger s tool 10 (afterString d value) m' := by
  have e := h.stringSite p f src dst
  have r := stringInv e w
  let n := d.rest.length - (string d.rest).rest.length
  have suffix : d.rest = d.rest.take n ++ (string d.rest).rest := by
    exact (List.take_append_drop n d.rest).symm.trans (by rw [show d.rest.drop n = _ from tail])
  have next : memLoad m' (slot s 56) 64 = objCur s (string d.rest).rest := by
    rw [← src,r.cur,inputPtr]
    have pos : startPtr a = objCur s d.rest := by
      have c := p.enter f
      have := p.call
      have := p.low
      rw [startPtr,src]
      exact keepSlot p c (by decide) (by decide) (by unfold SpanAt; intros; omega) (h.cur (by decide))
    have ev := curSuffix s (d.rest.take n) (string d.rest).rest
    rw [← suffix,List.length_take,Nat.min_eq_left (by unfold n; omega)] at ev
    rw [pos]; exact ev
  have := p.call
  have := p.low
  have := congrArg BitVec.toNat f.sp
  have := p.slot (i := 56) (by decide)
  have := congrArg BitVec.toNat src
  have := e.dst
  have temp : tempPtr.toNat = 0x10000c0c0 := rfl
  have fst : (0x10002c0d0 : Word).toNat = 0x10002c0d0 := rfl
  have snd : (0x100040220 : Word).toNat = 0x100040220 := rfl
  have val : (0x100030210 : Word).toNat = 0x100030210 := rfl
  have c : Changed m m' (fun j => AuxArea s j ∨ SpanAt (slot s 56) 8 j ∨ SpanAt (gpr a 6) 65537 j) :=
    ((p.enter f).widen (by unfold AuxArea SpanAt; intros; omega)).trans
      ((r.all e).widen (by unfold Spills StringArea AuxArea SpanAt; intros; omega))
  have effects := c.widen (Q := HelperArea s) (by unfold HelperArea AuxArea SpanAt; intros; omega)
  have first := (h.first (by decide)).keep c (by decide) (by unfold AuxArea SpanAt; intros; omega)
  have second := (h.second (by decide)).keep c (by decide) (by unfold AuxArea SpanAt; intros; omega)
  have out : Chunk m' (gpr a 6) 65537 (string d.rest).stores := ⟨r.output,r.bound⟩
  rw [dst,stringAddr,p.val] at out
  cases value
  · have pos : gpr a 6 = tempPtr := dst
    have := congrArg BitVec.toNat pos
    exact h.next p effects ⟨_,suffix⟩ next first second
      ((h.val (by decide)).keep c (by decide) (by unfold AuxArea SpanAt; intros; omega)) out
  · have pos : gpr a 6 = 0x100030210 := dst.trans p.val
    have := congrArg BitVec.toNat pos
    exact h.next p effects ⟨_,suffix⟩ next first second out
      (h.temp.keep c (by decide) (by unfold AuxArea SpanAt; intros; omega))

theorem pathArea (p : ParserSite s tool) (f : PathFrame s a m second) :
    ∀ j, PathArea a j ∨ SpanAt (gpr a 5 + (-88#64)) 8 j → AuxArea s j := by
  have sp : stackPtr a = objSP s := f.sp
  have := p.sp
  have := p.low
  have := congrArg BitVec.toNat sp
  have off : (gpr a 5 + (-88#64)).toNat = (stackPtr s).toNat - 8 - 88 := by
    rw [f.bp]; exact p.slot (i := 88) (by decide)
  unfold PathArea SpanAt AuxArea
  intros; omega

theorem Ledger.pathFail (p : ParserSite s tool) (h : Ledger s tool 10 d m)
    (f : PathFrame s a m second) (shape : d.temp = xs ++ [0]) (clean : 0 ∉ xs)
    (w : PathWrites a xs buf m') : Ledger s tool 10 d m' := by
  have e := h.pathSite p f shape clean
  have r := pathInv e w
  have ch := (e.begin.widen (Q := AuxArea s) (fun j q => pathArea p f j (.inr q))).trans
    (r.writes.widen fun j q => pathArea p f j (.inl q))
  rw [f.mem] at ch
  exact h.aux p ch

theorem Ledger.pathOK (p : ParserSite s tool) (h : Ledger s tool 10 d m)
    (f : PathFrame s a m second) (shape : d.temp = xs ++ [0]) (clean : 0 ∉ xs)
    (len : buf.length < 256) (w : PathOutput a xs buf m') :
    Ledger s tool 10 {d with out := putPath d.out second (buf ++ [0])} m' := by
  have e := h.pathSite p f shape clean
  obtain ⟨ch,src⟩ := pathResult e w len
  rw [f.mem] at ch
  have c := ch.widen (Q := fun j => AuxArea s j ∨ SpanAt (gpr a 0) 256 j)
    (fun j q => Or.imp (pathArea p f j) id q)
  have := p.low
  have := e.dst
  have temp : tempPtr.toNat = 0x10000c0c0 := rfl
  have fst : (0x10002c0d0 : Word).toNat = 0x10002c0d0 := rfl
  have snd : (0x100040220 : Word).toNat = 0x100040220 := rfl
  have val : (0x100030210 : Word).toNat = 0x100030210 := rfl
  have effects := c.widen (Q := HelperArea s) (by unfold HelperArea AuxArea SpanAt; intros; omega)
  have cur := keepSlot p c (i := 56) (by decide) (by decide)
    (by unfold AuxArea SpanAt; intros; omega) (h.cur (by decide))
  have v := (h.val (by decide)).keep c (by decide) (by unfold AuxArea SpanAt; intros; omega)
  have t := h.temp.keep c (by decide) (by unfold AuxArea SpanAt; intros; omega)
  have out : Chunk m' (gpr a 0) 256 (buf ++ [0]) :=
    ⟨src,by rw [List.length_append,List.length_singleton]; omega⟩
  rw [f.dst,pathAddr,p.first,p.second] at out
  cases second
  · have pos : gpr a 0 = 0x10002c0d0 := f.dst.trans p.first
    have := congrArg BitVec.toNat pos
    exact h.next p effects ⟨[],rfl⟩ cur out
      ((h.second (by decide)).keep c (by decide) (by unfold AuxArea SpanAt; intros; omega)) v t
  · have pos : gpr a 0 = 0x100040220 := f.dst.trans p.second
    have := congrArg BitVec.toNat pos
    exact h.next p effects ⟨[],rfl⟩ cur
      ((h.first (by decide)).keep c (by decide) (by unfold AuxArea SpanAt; intros; omega)) out v t

theorem ledger (p : ParserSite s tool) (w : ArgWrites s tool st d m) : Ledger s tool st d m := by
  induction w with
  | beginArgs size src => exact .start p size src
  | start _ ih => exact ih.putCur p
  | limit _ ih => exact ih.putLast p
  | value _ ih => exact ih.putVal p
  | second _ ih => exact ih.putSecond p
  | first _ ih => exact ih.putFirst p
  | saveSecond _ ih => exact ih.putSaveS p
  | saveValue _ ih => exact ih.putSaveV p
  | saveKey _ ih => exact ih.putSaveK p
  | saveFirst _ ih => exact ih.putSaveF p
  | saveWant _ ih => exact ih.putSaveW p
  | cursor _ eq ih => exact ih.putCursor p eq
  | compare _ f ih => exact ih.aux p (p.spill f)
  | read _ f src dst wr tail ih => exact ih.read p f src dst wr tail
  | pathError _ f shape nz wr ih => exact ih.pathFail p f shape nz wr
  | pathOK _ f shape nz len wr ih => exact ih.pathOK p f shape nz len wr

end JobChannel.HTTPS.Agent.ToolsShared
