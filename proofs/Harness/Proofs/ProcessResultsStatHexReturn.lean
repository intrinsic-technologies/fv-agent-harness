import Harness.Proofs.ProcessResultsStatHexStack
import Harness.Proofs.ProcessResultsLibrary

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 3400000

namespace JobChannel.HTTPS.Agent.ProcessResults.Stat.Hex
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open ToolsShared
open ToolsArgs (slotSP)
open _root_.JobChannel.Harness (literal)

variable {s a b u t : CPU} {xs : Bytes} {ret k : Nat} {d : Reg}

private structure Saved (s u : CPU) (ret : Nat) : Prop where
  room : ToolsShared.Room s
  image : Loaded u.external
  slots : ∀ i, i < 4 → memLoad u.external (slotSP s (i+1)) 64 = cell s ret i

private theorem saved (h : Entered s a b ret xs) (out : Formatted b u xs) : Saved s u ret := by
  have base : replyBufferAddr.toNat = 0x10002c200 := rfl
  have len : (0x10000c008 : Word).toNat = 0x10000c008 := rfl
  refine ⟨h.room,out.buf.image,?_⟩
  intro i hi
  have pos := h.room.sp (i+1) (by omega)
  have room := h.room
  unfold ToolsShared.Room at room
  rw [out.frame.load _ _ (by omega) (by unfold updates SpanAt; intros; omega),h.slots i hi]

private theorem Saved.same (h : Saved s u ret) (mem : t.external = u.external) :
    Saved s t ret :=
  ⟨h.room,by rw [mem]; exact h.image,fun i hi => by rw [mem]; exact h.slots i hi⟩

private theorem Saved.top (h : Saved s u ret) (small : k < 4)
    (sp : stackPtr u = slotSP s (k+1)) : stackTop u = cell s ret k := by
  change memLoad u.external (stackPtr u) 64 = _
  rw [sp,h.slots k small]

private theorem Saved.read (h : Saved s u ret) (small : k < 4)
    (sp : stackPtr u = slotSP s (k+1)) : DataReadable u (stackPtr u) 8 := by
  have pos := h.room.sp (k+1) (by omega)
  have room := h.room
  unfold ToolsShared.Room at room
  exact h.image.read (.inr (by rw [sp]; omega))

private theorem popSP (p : ToolsTrace.Restored u t d (stackTop u))
    (sp : stackPtr u = slotSP s (k+1)) : stackPtr t = slotSP s k := by
  rw [p.rsp,sp]
  exact BitVec.sub_add_cancel _ 8

theorem finish (h : Entered s a b ret xs) (out : Formatted b u xs)
    (call : ToolsTrace.Pushed s a 0x14f0 (pcAt ret))
    (low : (pcAt ret).toNat < memoryLimit Mem) :
    ∃ t, LibraryReturn s t ret (xs ++ literal (toString (gpr s 6).toNat)) ∧
      ToolsTrace.LocalPath region a t := by
  have su := saved h out
  have spu : stackPtr u = slotSP s 4 := (out.keep 4 (by decide)).trans h.sp
  obtain ⟨c,rc,ic,pc⟩ := ToolsTrace.popReg out.site (su.read (k := 3) (by decide) spu)
    0x15a2 3 1 (pop_r64_effect_step_data 0x1000015a1 0x5b (by decide) (by decide))
    (pop_r64_effect_exact_data 0x1000015a1 0x5b (by decide)) rfl rfl rfl
  have sc := su.same pc.mem
  have spc := popSP (k := 3) pc spu
  have hc : Binary.Site region c 0x15a2 := ⟨rc,ic,wide,sc.image.code found⟩
  obtain ⟨e,re,ie,pe⟩ := ToolsTrace.popReg hc (sc.read (k := 2) (by decide) spc)
    0x15a4 14 2 (pop_r64_rex_effect_step_data 0x1000015a2 0x41 0x5e (by decide) (by decide) (by decide))
    (pop_r64_rex_effect_exact_data 0x1000015a2 0x41 0x5e (by decide) (by decide)) rfl rfl rfl
  have se := sc.same pe.mem
  have spe := popSP (k := 2) pe spc
  have he : Binary.Site region e 0x15a4 := ⟨re,ie,wide,se.image.code found⟩
  obtain ⟨f,rf,ifp,pf⟩ := ToolsTrace.popReg he (se.read (k := 1) (by decide) spe)
    0x15a5 5 1 (pop_r64_effect_step_data 0x1000015a4 0x5d (by decide) (by decide))
    (pop_r64_effect_exact_data 0x1000015a4 0x5d (by decide)) rfl rfl rfl
  have sf := se.same pf.mem
  have spf := popSP (k := 1) pf spe
  have hf : Binary.Site region f 0x15a5 := ⟨rf,ifp,wide,sf.image.code found⟩
  have target : stackTop f = pcAt ret := sf.top (k := 0) (by decide) spf
  obtain ⟨t,done⟩ := ToolsTrace.ret hf (sf.read (k := 0) (by decide) spf)
    (by rw [target]; exact low) rfl rfl
  have ip := done.rip.trans target
  have mu : Member region u := by rw [Member,out.site.rip]; decide
  have mc : Member region c := by rw [Member,ic]; decide
  have me : Member region e := by rw [Member,ie]; decide
  have mf : Member region f := by rw [Member,ifp]; decide
  have path : ToolsTrace.LocalPath region a t := (h.path.join out.path).join
    (.cons mu pc.trace (.cons mc pe.trace (.cons me pf.trace
      (.cons mf (done.trace (by rw [ip]; exact call.resume)) (.nil _)))))
  have mem := done.mem.trans (pf.mem.trans (pe.mem.trans pc.mem))
  refine ⟨t,⟨.cons call.trace (.ofLocal path),done.ready,ip,.fit ?_,?_,?_⟩,path⟩
  · rw [← h.keep 6 (by decide)]; exact out.buf.same mem
  · rw [mem]
    exact (h.frame.widen (Q := libraryWrites s) (fun _ hi => Or.inl hi)).trans
      (out.frame.widen (by
        intro i hi
        rcases hi with hit | hit
        · exact .inr (.inl hit)
        · exact .inr (.inr (.inl hit))))
  · intro j ne
    by_cases rsp : j = 4
    · subst j
      change stackPtr t = stackPtr s
      rw [done.rsp,spf]
      exact BitVec.sub_add_cancel _ 8
    rw [done.keep j (by rw [List.mem_singleton]; exact rsp)]
    by_cases rbp : j = 5
    · subst j; exact pf.set.trans (se.top (k := 1) (by decide) spe)
    rw [pf.keep j (by simp only [List.mem_cons,List.not_mem_nil,or_false,not_or]; exact ⟨rsp,rbp⟩)]
    by_cases r14 : j = 14
    · subst j; exact pe.set.trans (sc.top (k := 2) (by decide) spc)
    rw [pe.keep j (by simp only [List.mem_cons,List.not_mem_nil,or_false,not_or]; exact ⟨rsp,r14⟩)]
    by_cases rbx : j = 3
    · subst j; exact pc.set.trans (su.top (k := 3) (by decide) spu)
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at ne
    rcases ne with ⟨a0,a1,a2,_,_,a8,a9,a10,a11⟩
    rw [pc.keep j (by simp only [List.mem_cons,List.not_mem_nil,or_false,not_or]; exact ⟨rsp,rbx⟩),
      out.keep j (by
        simp only [List.mem_cons,List.not_mem_nil,or_false,not_or]
        exact ⟨a0,a1,a2,rbx,a8,a9,a10,a11,r14⟩),
      h.keep j (by simp only [List.mem_cons,List.not_mem_nil,or_false,not_or]; exact ⟨rsp,rbp⟩)]

theorem oneDigit (buf : PartialReply s xs) (small : xs.length < 16384)
    (room : ToolsShared.Room s) (dst : gpr s 7 = 0x10000c000)
    (digit : (gpr s 6).toNat < 8) (one : gpr s 2 = 1)
    (call : ToolsTrace.Pushed s a 0x14f0 (pcAt ret))
    (low : (pcAt ret).toNat < memoryLimit Mem) :
    ∃ t, LibraryReturn s t ret (xs ++ literal (toString (gpr s 6).toNat)) ∧
      ToolsTrace.LocalPath region a t := by
  obtain ⟨b,h⟩ := enter buf room one call
  obtain ⟨u,out⟩ := format h.site h.buf ((h.keep 7 (by decide)).trans dst) small
    ((h.keep 2 (by decide)).trans one) (by rw [h.keep 6 (by decide)]; exact digit)
  exact finish h out call low

end JobChannel.HTTPS.Agent.ProcessResults.Stat.Hex
