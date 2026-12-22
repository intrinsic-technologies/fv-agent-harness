import Harness.Proofs.ProcessResultsEditTail

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

namespace JobChannel.HTTPS.Agent.ProcessResults.Edit
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open ToolsShared Harness.Spec.Headline
open _root_.JobChannel.Harness

variable {s t a b u : CPU} {src : Word} {xs bs : Bytes} {c : Region}
  {pc site ret : Nat}

structure Source (s : CPU) (src : Word) (bs : Bytes) : Prop where
  area : 0x100003000 ≤ src.toNat ∧ src.toNat + bs.length + 1 ≤ 0x100047000
  separate : 0x100030200 ≤ src.toNat ∨ src.toNat + bs.length + 1 ≤ 0x10002c200
  addr : 0x10000c010 ≤ src.toNat ∨ src.toNat + bs.length + 1 ≤ 0x10000c008
  data : Resident s.external src (bs ++ [0])
  clean : 0 ∉ bs

theorem Source.literal (tag : Message src bs) (image : Loaded s.external) :
    Source s src bs := by
  have range := tag.range
  have data := tag.source image
  exact ⟨by omega,by omega,by omega,data.src.data,data.clean⟩

theorem Source.move (input : Source s src bs) (room : ToolsShared.Room s)
    (frame : Changed s.external t.external (putFootprint s)) : Source t src bs := by
  have area := input.area
  have sep := input.separate
  have addr := input.addr
  have base : replyBufferAddr.toNat = 0x10002c200 := rfl
  have len : (0x10000c008 : Word).toNat = 0x10000c008 := rfl
  unfold ToolsShared.Room at room
  refine ⟨area,sep,addr,frame.bytes input.data ?_ ?_,input.clean⟩
  · simp only [List.length_append,List.length_singleton]; omega
  · simp only [List.length_append,List.length_singleton]
    unfold putFootprint Spills SpanAt
    intros
    omega

theorem pathClean {tool : Tool} {p : Tools.Path} (ok : Tools.UnderWork tool p) : 0 ∉ p.bytes := by
  obtain ⟨_,_,_,parts⟩ := Tools.canonical ok
  rw [Tools.Path.bytes,List.mem_append]
  intro h
  rcases h with base | tail
  · exact (show (0 : UInt8) ∉ literal "/work" by decide) base
  obtain ⟨x,hx,h⟩ := List.mem_flatMap.mp tail
  have clean := (parts x hx).2.2.1
  simp [_root_.JobChannel.Harness.text] at clean
  exact (List.mem_cons.mp h).elim (by decide) clean.1

theorem Source.path {tool : Tool} {p : Tools.Path} (ok : Tools.UnderWork tool p)
    (bytes : Resident s.external 0x10002c0d0 (p.bytes ++ [0])) :
    Source s 0x10002c0d0 p.bytes := by
  have len := ok.1
  refine ⟨by change 0x100003000 ≤ 0x10002c0d0 ∧ 0x10002c0d0 + _ + 1 ≤ _; omega,
    .inr (by change 0x10002c0d0 + _ + 1 ≤ _; omega),.inl (by decide),bytes,pathClean ok⟩

structure Part (s t : CPU) (c : Region) (pc : Nat) (xs : Bytes) : Prop where
  route : Away s t
  clear : Clear c
  here : Binary.Site c t pc
  buf : PartialReply t xs
  frame : Changed s.external t.external (putFootprint s)
  sp : stackPtr t = stackPtr s
  room : ToolsShared.Room s
  dst : gpr t 3 = 0x10000c000

theorem Part.start (buf : PartialReply s []) (room : ToolsShared.Room s)
    (p : ToolsTrace.Cursor c s t pc) (sp : stackPtr t = stackPtr s) (dst : gpr t 3 = 0x10000c000) :
    Clear c → Part s t c pc [] :=
  fun clear => ⟨away p.route clear,clear,p.toSite,buf.same p.mem,by rw [p.mem]; exact .refl,sp,room,dst⟩

theorem Part.put (h : Part s t c pc xs) (input : Source s src bs)
    (p : ToolsTrace.Cursor c t a site) (sp : stackPtr a = stackPtr t)
    (dst : gpr a 3 = gpr t 3) (arg : gpr a 7 = gpr t 3) (read : gpr a 6 = src)
    (found : c.found ToolsElf.image) (off : ProcessTools.OffGate a)
    (invoke : DataWritable a (pushAddr a) 8 → ∃ b, ToolsTrace.Pushed a b 0x1190 (pcAt ret))
    (low : (pcAt ret).toNat < memoryLimit Mem)
    (small : xs.length < 16384) (fits : xs.length + bs.length ≤ 16384) :
    ∃ u, Part s u c ret (xs ++ bs) := by
  have stack := sp.trans h.sp
  have room : ToolsShared.Room a := by rw [ToolsShared.Room,stack]; exact h.room
  have buf := h.buf.same p.mem
  have source := input.move h.room h.frame
  have sep := source.separate
  have args : StringCall a src xs bs :=
    ⟨buf,room,source.area,by omega,by rw [p.mem]; exact source.data,
      source.clean,arg.trans h.dst,read,small,fits⟩
  obtain ⟨b,call⟩ := invoke (buf.image.write (.inr (by
    have low := room.push
    unfold ToolsShared.Room at room
    omega)))
  obtain ⟨u,out⟩ := args.finish call low
  have frame := out.frame
  unfold putFootprint Spills at frame
  rw [p.mem,stack] at frame
  exact ⟨u,(h.route.join (away p.route h.clear)).join
    (.cons off call.trace (away out.path (by decide))),h.clear,
    ⟨out.ready,out.rip,wide,out.buf.image.code found⟩,out.buf,h.frame.trans frame,
    (out.keep 4 (by decide)).trans stack,h.room,(out.keep 3 (by decide)).trans (dst.trans h.dst)⟩

theorem Part.finish (h : Part s t c pc xs) (tail : GuardedTail) (input : Source s src bs)
    (p : ToolsTrace.Cursor c t a 0x1c22) (sp : stackPtr a = stackPtr t)
    (dst : gpr a 3 = gpr t 3) (read : gpr a 6 = src)
    (pos : 0 < xs.length) (small : xs.length < 16384) (fits : xs.length + bs.length ≤ 16384) :
    ∃ u, Away s u ∧ Output s u (true, xs ++ bs) := by
  have room : ToolsShared.Room a := by rw [ToolsShared.Room,sp,h.sp]; exact h.room
  have buf := h.buf.same p.mem
  have source := input.move h.room h.frame
  have sep := source.separate
  have site : Binary.Site ToolsEffects.body1b4c a 0x1c22 :=
    ⟨p.ready,p.rip,wide,buf.image.code ToolsEffects.body1b4cFound⟩
  obtain ⟨u,route,out⟩ := tail site buf room (dst.trans h.dst) read source.area (by omega)
    (by rw [p.mem]; exact source.data) source.clean pos small fits
  exact ⟨u,(h.route.join (away p.route h.clear)).join route,
    prepend (saved h.room h.sp h.frame) (prepend (stable p.mem sp) out)⟩

end JobChannel.HTTPS.Agent.ProcessResults.Edit
