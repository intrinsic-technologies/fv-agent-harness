import Harness.Proofs.ProcessResultsWriteFileBranches
import Harness.Proofs.ProcessResultsWriteFileSteps
import Harness.Proofs.ProcessResultsDecimalGuardSpec
import Harness.Proofs.ProcessResultsLibrary
import Harness.Proofs.ProcessResultsStringReturn

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

namespace JobChannel.HTTPS.Agent.ProcessResults.WriteFile
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open ToolsShared Harness.Spec.Headline
open _root_.JobChannel.Harness

variable {s t u : CPU} {a : Tools.Action} {pc ret : Nat} {xs bs : Bytes} {src : Word}

structure Progress (s t : CPU) (pc : Nat) (xs : Bytes) : Prop where
  path : SafePath s t
  site : Binary.Site replyCode t pc
  buf : PartialReply t xs
  room : ToolsShared.Room t
  frame : Changed s.external t.external (libraryWrites s)
  sp : stackPtr t = stackPtr s

private theorem room_move (h : ToolsShared.Room t) (sp : stackPtr u = stackPtr t) :
    ToolsShared.Room u := by
  unfold ToolsShared.Room
  rw [sp]
  exact h

theorem Progress.advance (h : Progress s t pc xs) (c : ToolsTrace.Cursor replyCode t u ret)
    (sp : stackPtr u = stackPtr t) : Progress s u ret xs :=
  ⟨h.path.join (guarded c.route),c.toSite,h.buf.same c.mem,room_move h.room sp,
    by rw [c.mem]; exact h.frame,sp.trans h.sp⟩

theorem Progress.push (h : Progress s t pc xs) : DataWritable t (pushAddr t) 8 := by
  have low := h.room.push
  have range := h.room
  unfold ToolsShared.Room at range
  exact h.buf.image.write (.inr (by omega))

private theorem Progress.finish (h : Progress s t pc xs)
    (go : SafePath t u) (ready : ReadyToStep u) (ip : u.RIP = pcAt ret)
    (buf : PartialReply u bs) (frame : Changed t.external u.external (libraryWrites t))
    (sp : stackPtr u = stackPtr t) : Progress s u ret bs := by
  refine ⟨h.path.join go,⟨ready,ip,wide,buf.image.code replyFound⟩,buf,
    room_move h.room sp,h.frame.trans ?_,sp.trans h.sp⟩
  exact frame.widen (by unfold libraryWrites Spills; rw [h.sp]; intros; assumption)

private theorem Progress.put (h : Progress s t pc xs) (msg : Message src bs)
    (dst : gpr t 7 = 0x10000c000) (read : gpr t 6 = src)
    (small : xs.length < 16384) (fits : xs.length + bs.length ≤ 16384)
    (call : ToolsTrace.Pushed t u 0x1190 (pcAt ret))
    (below : (pcAt ret).toNat < memoryLimit Mem)
    (off : ProcessTools.OffGate t) :
    ∃ b, Progress s b ret (xs ++ bs) ∧ gpr b 3 = gpr t 3 ∧ gpr b 14 = gpr t 14 := by
  obtain ⟨b,out⟩ := msg.invoke h.buf h.room dst read small fits call below
  refine ⟨b,h.finish (.cons off call.trace (guarded out.path)) out.ready out.rip out.buf
    (out.frame.widen ?_) (out.keep 4 (by decide)),out.keep 3 (by decide),out.keep 14 (by decide)⟩
  intro i hit
  rcases hit with spill | bytes | len
  · left
    unfold Spills at spill ⊢
    omega
  · exact .inr (.inl bytes)
  · exact .inr (.inr (.inl len))

private theorem wrote (h : Returned s a 0x1956) (ok : 0 ≤ (gpr s 14).toInt) :
    ∃ t, Progress s t 0x1975 (literal "wrote ") ∧ gpr t 3 = 0x10000c000 ∧
      gpr t 14 = gpr s 14 := by
  obtain ⟨b,pb,eb⟩ := closed h
  rw [ite_eq_right (Int.not_lt.mpr ok)] at pb
  have sp : stackPtr b = stackPtr s := congrFun eb 4
  have base : Progress s b 0x195f [] := ⟨guarded pb.route,pb.toSite,h.buf.same pb.mem,
    room_move (room h) sp,by rw [pb.mem]; exact .refl,sp⟩
  obtain ⟨c,pc,ptr,dst,read,count,rsp⟩ := wroteArgs pb.toSite
  have input := base.advance pc rsp
  obtain ⟨d,call⟩ := wroteCall pc.toSite input.push
  obtain ⟨t,out,rbx,total⟩ := input.put .wrote dst read (by decide) (by decide) call (by decide)
    (by unfold ProcessTools.OffGate; rw [pc.rip]; decide)
  exact ⟨t,out,rbx.trans ptr,total.trans (count.trans (congrFun eb 14))⟩

private theorem digits (dec : Decimal.GuardedSigned) (h : Progress s t 0x1975 (literal "wrote "))
    (ptr : gpr t 3 = 0x10000c000) {n : Nat} (count : (gpr t 14).toInt = n) :
    ∃ u, Progress s u 0x1980 (literal "wrote " ++ literal (toString n)) ∧
      gpr u 3 = 0x10000c000 := by
  obtain ⟨b,pb,rbx,dst,read,sp⟩ := decimalArgs h.site
  have input := h.advance pb sp
  obtain ⟨c,call⟩ := decimalCall pb.toSite input.push
  obtain ⟨u,out,path⟩ := dec (.fit input.buf) input.room (dst.trans ptr) call (by decide)
  have off : ProcessTools.OffGate b := by unfold ProcessTools.OffGate; rw [pb.rip]; decide
  have size := signedLength count
  have small : (literal "wrote " ++ literal (toString n)).length ≤ resultMax := by
    rw [List.length_append,show (literal "wrote ").length = 6 by rfl]
    change _ ≤ 16384
    omega
  have showCount : toString (gpr b 6).toInt = toString n := by rw [read,countString count]
  have buf := out.buf
  change Accum u (literal "wrote " ++ literal (toString (gpr b 6).toInt)) at buf
  rw [showCount] at buf
  exact ⟨u,input.finish (.cons off call.trace path) out.ready out.rip (buf.partial small) out.frame
    (out.keep 4 (by decide)),(out.keep 3 (by decide)).trans (rbx.trans ptr)⟩

def notice (n : Nat) := literal ("wrote " ++ toString n ++ " bytes to ")

theorem noticeSize {v : Word} {n : Nat} (count : v.toInt = n) :
    0 < (notice n).length ∧ (notice n).length ≤ 36 := by
  have limit := signedLength count
  rw [notice,literal_append,literal_append,List.length_append,List.length_append,
    show (literal "wrote ").length = 6 by rfl,show (literal " bytes to ").length = 10 by rfl]
  omega

theorem message (dec : Decimal.GuardedSigned) (h : Returned s a 0x1956)
    (count : (gpr s 14).toInt = a.value.length) :
    ∃ t, Progress s t 0x1c22 (notice a.value.length) ∧ gpr t 3 = 0x10000c000 ∧
      gpr t 6 = 0x10002c0d0 := by
  obtain ⟨b,pb,rbx,total⟩ := wrote h (by omega)
  obtain ⟨c,pc,ptr⟩ := digits dec pb rbx ((congrArg BitVec.toInt total).trans count)
  obtain ⟨d,pd,keep,dst,read,sp⟩ := bytesToArgs pc.site
  have input := pc.advance pd sp
  obtain ⟨e,call⟩ := bytesToCall pd.toSite input.push
  have limit := signedLength count
  have left : (literal "wrote ").length = 6 := rfl
  have right : (literal " bytes to ").length = 10 := rfl
  obtain ⟨g,pg,reg,_⟩ := input.put .bytesTo (dst.trans ptr) read
    (by rw [List.length_append]; omega) (by rw [List.length_append]; omega) call (by decide)
    (by unfold ProcessTools.OffGate; rw [pd.rip]; decide)
  obtain ⟨t,pt,rt,path,rsp⟩ := pathArgs pg.site
  rw [notice,literal_append,literal_append]
  exact ⟨t,pg.advance pt rsp,rt.trans (reg.trans (keep.trans ptr)),path⟩

end JobChannel.HTTPS.Agent.ProcessResults.WriteFile
