import Harness.Proofs.ToolsSharedLib
import Harness.Proofs.ProcessResultsDecimalGuard
import Harness.Proofs.ProcessResultsDecimalUnsignedBody

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

namespace JobChannel.HTTPS.Agent.ProcessResults.Decimal
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open ToolsShared
open Controller (word natWord)

variable {s origin : CPU}

private theorem x1271 (h : ToolsTrace.Cursor unsignedCode origin s 0x1271) :
    ∃ t, ToolsTrace.Cursor unsignedCode origin t 0x1274 ∧ gpr t = setReg (gpr s) 5 (gpr s 4) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1274
    (mov_r64_r64_effect_step 0x100001271 0x48 0xe5 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100001271 0x48 0xe5 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact written (t := t) (s := s) (d := 5) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 5,.rip]; simp; exact ne) rfl)

private theorem x1274 (h : ToolsTrace.Cursor unsignedCode origin s 0x1274) :
    ∃ t, ToolsTrace.Cursor unsignedCode origin t 0x1278 ∧ gpr t = setReg (gpr s) 4 (gpr s 4 - 32) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1278
    (sub_r64_imm8_effect_step 0x100001274 0x48 0xec 32 (by decide) (by decide) (by decide))
    (sub_r64_imm8_effect_exact 0x100001274 0x48 0xec 32 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact written (t := t) (s := s) (d := 4) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 4,.flags,.rip]; simp; exact ne) rfl)

private theorem x1324 (h : ToolsTrace.Cursor unsignedCode origin s 0x1324) :
    ∃ t, ToolsTrace.Cursor unsignedCode origin t 0x1328 ∧ gpr t = setReg (gpr s) 4 (gpr s 4 + 32) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1328
    (add_r64_imm8_effect_step 0x100001324 0x48 0xc4 32 (by decide) (by decide) (by decide))
    (add_r64_imm8_effect_exact 0x100001324 0x48 0xc4 32 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact written (t := t) (s := s) (d := 4) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 4,.flags,.rip]; simp; exact ne) rfl)

theorem unsignedCall (liftStack : Lift) : GuardedUnsigned := by
  intro s a xs ret old room ptr call low
  have sp := room.push
  have bounds := room
  unfold ToolsShared.Room at bounds
  have stk : (pushAddr a).toNat = (pushAddr s).toNat - 8 := by
    rw [pushAddr,call.sp,sub_nat (by change 8 ≤ _; omega)]
    rfl
  have ca : Changed s.external a.external (SpanAt (pushAddr s) 8) := by
    rw [call.mem]
    exact change _ _ _ (by omega)
  have ha : Accum a xs := liftStack old ca (by unfold SpanAt; intros; omega)
  have start : Binary.Site unsignedCode a 0x1270 :=
    ⟨call.ready,call.rip,wide,ha.descriptor.image.code unsignedFound⟩
  obtain ⟨b,push⟩ := ToolsTrace.pushReg start (ha.descriptor.image.write (.inr (by omega)))
    0x1271 5 1 (push_r64_effect_step_data 0x100001270 0x55 (by decide))
    (push_r64_effect_exact_data 0x100001270 0x55 (by decide)) rfl rfl rfl
  have cb : Changed a.external b.external (SpanAt (pushAddr a) 8) := by
    rw [push.mem]
    exact change _ _ _ (by omega)
  have hb : Accum b xs := liftStack ha cb (by unfold SpanAt; intros; omega)
  have move : Binary.Site unsignedCode b 0x1271 :=
    ⟨push.ready,push.rip,wide,hb.descriptor.image.code unsignedFound⟩
  obtain ⟨c,pc,gc⟩ := x1271 move.tracked
  have hc : Accum c xs := hb.same pc.mem
  have sc : stackPtr c = pushAddr a := by
    change gpr c 4 = _
    rw [gc]
    exact push.sp
  have bp : gpr c 5 = pushAddr a := by rw [gc]; exact push.sp

  obtain ⟨e,pe,ge⟩ := x1274 pc.toSite.tracked
  have he : Accum e xs := hc.same pe.mem
  have path : Safe a e := .cons (off start.rip) push.trace (safePath (pc.route.join pe.route))
  have reg (r : Reg) (free : r ≠ 4) (ne : r ≠ 5) : gpr e r = gpr s r := by
    have ok : r ∉ ([4] : List Reg) := by simpa using free
    rw [ge,setReg,ite_eq_right free,gc,setReg,ite_eq_right ne,
      push.keep r ok,call.keep r ok]
  have base : (gpr e 5).toNat + 16 = (stackPtr s).toNat := by
    have eq : gpr e 5 = gpr c 5 := by rw [ge]; rfl
    rw [eq,bp]
    omega
  obtain ⟨w,body⟩ := unsignedBody liftStack room pe.toSite he
    ((reg 7 (by decide) (by decide)).trans ptr) base
  obtain ⟨v,pv,gv⟩ := x1324 body.site.tracked
  have pv' : Safe a v := (path.join (safePath body.path)).join (safePath pv.route)
  have pos : stackPtr v = pushAddr a := by
    change gpr v 4 = _
    rw [gv]
    change gpr w 4 + 32 = _
    rw [body.keep 4 (by unfold work; decide),ge]
    change (stackPtr c - 32) + 32 = _
    rw [BitVec.sub_add_cancel,sc]
  have hv := body.buf.same (t := v) pv.mem
  have top : stackTop v = gpr s 5 := by
    change memLoad v.external (stackPtr v) 64 = _
    rw [pos,pv.mem,outside body.writes _ (by omega) (by omega) (by omega),pe.mem,
      pc.mem,push.slot,call.keep 5 (by decide)]
  obtain ⟨q,rq,iq,pop⟩ := ToolsTrace.popReg pv.toSite
    (hv.descriptor.image.read (.inr (by rw [pos]; omega))) 0x1329 5 1
    (pop_r64_effect_step_data 0x100001328 0x5d (by decide) (by decide))
    (pop_r64_effect_exact_data 0x100001328 0x5d (by decide)) rfl rfl rfl
  have hq := hv.same (t := q) pop.mem
  have back : Binary.Site unsignedCode q 0x1329 :=
    ⟨rq,iq,wide,hq.descriptor.image.code unsignedFound⟩
  have here : stackPtr q = pushAddr s := by
    have popped : stackPtr q = stackPtr v + 8 := pop.rsp
    rw [popped,pos,pushAddr,BitVec.sub_add_cancel,call.sp]
  have ra : stackTop q = pcAt ret := by
    change memLoad q.external (stackPtr q) 64 = _
    rw [here,pop.mem,pv.mem,outside body.writes _ (by omega) (by omega) (by omega),
      pe.mem,pc.mem,
      cb.load _ _ (by omega) (by unfold SpanAt; intros; omega),call.slot]
  obtain ⟨t,out⟩ := ToolsTrace.ret back
    (hq.descriptor.image.read (.inr (by rw [here]; omega))) (by rw [ra]; exact low) rfl rfl
  have resumed := out.rip.trans ra
  have exit := out.trace (by rw [resumed]; exact call.resume)
  have safe : Safe a t := pv'.join (.cons (off pv.rip) pop.trace
    (.cons (off back.rip) exit (.nil _)))
  refine ⟨t,⟨.cons call.trace (safeRoute safe),out.ready,resumed,?_,?_,?_⟩,safe⟩
  · change Accum t (xs ++ _root_.JobChannel.Harness.literal (toString (gpr s 6).toNat))
    rw [bytes,← reg 6 (by decide) (by decide)]
    exact hq.same out.mem
  · rw [out.mem,pop.mem,pv.mem]
    have delta := frame body.writes
    rw [pe.mem,pc.mem] at delta
    exact (ca.widen (Q := libraryWrites s) (by
      intro j hj
      left
      unfold SpanAt at hj
      unfold Spills
      omega)).trans ((cb.widen (by
        intro j hj
        left
        unfold SpanAt at hj
        unfold Spills
        omega)).trans delta)
  · intro j hj
    by_cases rsp : j = 4
    · subst j
      change stackPtr t = stackPtr s
      rw [out.rsp,here,pushAddr,BitVec.sub_add_cancel]
    have ne : j ∉ ([4] : List Reg) := by simpa using rsp
    rw [out.keep j ne]
    by_cases rbp : j = 5
    · subst j
      exact pop.set.trans top
    rw [pop.keep j (by simp only [List.mem_cons,List.not_mem_nil,or_false,not_or]; exact ⟨rsp,rbp⟩)]
    have free : ∀ i, i ∉ ([0,1,2,6,7,8,9,10,11] : List Reg) → i ∉ work :=
      by unfold work; decide
    rw [gv,setReg,ite_eq_right rsp,body.keep j (free j hj),reg j rsp rbp]

end JobChannel.HTTPS.Agent.ProcessResults.Decimal
