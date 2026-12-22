import Harness.Proofs.ToolsSharedLib
import Harness.Proofs.ProcessResultsDecimalSignedBranch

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

private theorem x1331 (h : ToolsTrace.Cursor signedCode origin s 0x1331) :
    ∃ t, ToolsTrace.Cursor signedCode origin t 0x1334 ∧ gpr t = setReg (gpr s) 5 (gpr s 4) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1334
    (mov_r64_r64_effect_step 0x100001331 0x48 0xe5 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100001331 0x48 0xe5 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact written (t := t) (s := s) (d := 5) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 5,.rip]; simp; exact ne) rfl)

private theorem x1335 (h : ToolsTrace.Cursor signedCode origin s 0x1335) :
    ∃ t, ToolsTrace.Cursor signedCode origin t 0x1339 ∧ gpr t = setReg (gpr s) 4 (gpr s 4 - 24) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1339
    (sub_r64_imm8_effect_step 0x100001335 0x48 0xec 24 (by decide) (by decide) (by decide))
    (sub_r64_imm8_effect_exact 0x100001335 0x48 0xec 24 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact written (t := t) (s := s) (d := 4) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 4,.flags,.rip]; simp; exact ne) rfl)

private theorem x14e5 (h : ToolsTrace.Cursor minusCode origin s 0x14e5) :
    ∃ t, ToolsTrace.Cursor minusCode origin t 0x14e9 ∧ gpr t = setReg (gpr s) 4 (gpr s 4 + 24) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x14e9
    (add_r64_imm8_effect_step 0x1000014e5 0x48 0xc4 24 (by decide) (by decide) (by decide))
    (add_r64_imm8_effect_exact 0x1000014e5 0x48 0xc4 24 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact written (t := t) (s := s) (d := 4) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 4,.flags,.rip]; simp; exact ne) rfl)

theorem signedCall (liftStack : Lift) : GuardedSigned := by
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
  have start : Binary.Site signedCode a 0x1330 :=
    ⟨call.ready,call.rip,wide,ha.descriptor.image.code signedFound⟩
  obtain ⟨b,push⟩ := ToolsTrace.pushReg start (ha.descriptor.image.write (.inr (by omega)))
    0x1331 5 1 (push_r64_effect_step_data 0x100001330 0x55 (by decide))
    (push_r64_effect_exact_data 0x100001330 0x55 (by decide)) rfl rfl rfl
  have cb : Changed a.external b.external (SpanAt (pushAddr a) 8) := by
    rw [push.mem]
    exact change _ _ _ (by omega)
  have hb : Accum b xs := liftStack ha cb (by unfold SpanAt; intros; omega)
  have move : Binary.Site signedCode b 0x1331 :=
    ⟨push.ready,push.rip,wide,hb.descriptor.image.code signedFound⟩
  obtain ⟨c,pc,gc⟩ := x1331 move.tracked
  have hc : Accum c xs := hb.same pc.mem
  have sc : stackPtr c = pushAddr a := by
    change gpr c 4 = _
    rw [gc]
    exact push.sp
  have bp : gpr c 5 = pushAddr a := by rw [gc]; exact push.sp

  have save : (pushAddr c).toNat = (pushAddr a).toNat - 8 := by
    rw [pushAddr,sc,sub_nat (by change 8 ≤ _; omega)]
    rfl
  obtain ⟨d,spill⟩ := ToolsTrace.pushReg pc.toSite (hc.descriptor.image.write (.inr (by omega)))
    0x1335 3 1 (push_r64_effect_step_data 0x100001334 0x53 (by decide))
    (push_r64_effect_exact_data 0x100001334 0x53 (by decide)) rfl rfl rfl
  have cd : Changed c.external d.external (SpanAt (pushAddr c) 8) := by
    rw [spill.mem]
    exact change _ _ _ (by omega)
  have hd : Accum d xs := liftStack hc cd (by unfold SpanAt; intros; omega)
  have sub : Binary.Site signedCode d 0x1335 :=
    ⟨spill.ready,spill.rip,wide,hd.descriptor.image.code signedFound⟩
  obtain ⟨e,pe,ge⟩ := x1335 sub.tracked
  have he : Accum e xs := hd.same pe.mem
  have path : Safe a e := .cons (off start.rip) push.trace
    ((safePath pc.route).join (.cons (off pc.rip) spill.trace (safePath pe.route)))
  have reg (r : Reg) (free : r ≠ 4) (ne : r ≠ 5) : gpr e r = gpr s r := by
    have ok : r ∉ ([4] : List Reg) := by simpa using free
    rw [ge,setReg,ite_eq_right free,spill.keep r ok,gc,setReg,ite_eq_right ne,
      push.keep r ok,call.keep r ok]
  have base : (gpr e 5).toNat + 16 = (stackPtr s).toNat := by
    have eq : gpr e 5 = gpr c 5 := by rw [ge]; exact spill.keep 5 (by decide)
    rw [eq,bp]
    omega
  obtain ⟨w,body⟩ := signedBranch liftStack room pe.toSite he
    ((reg 7 (by decide) (by decide)).trans ptr) base
  obtain ⟨v,pv,gv⟩ := x14e5 body.site.tracked
  have pv' : Safe a v := (path.join body.path).join (safePath pv.route)
  have pos : stackPtr v = pushAddr c := by
    change gpr v 4 = _
    rw [gv]
    change gpr w 4 + 24 = _
    rw [body.keep 4 (by unfold signedWork work; decide),ge]
    change (stackPtr d - 24) + 24 = _
    rw [BitVec.sub_add_cancel,spill.sp]
  have hv := body.buf.same (t := v) pv.mem

  have rbx : stackTop v = gpr s 3 := by
    change memLoad v.external (stackPtr v) 64 = _
    rw [pos,pv.mem,outside body.writes _ (by omega) (by omega) (by omega),pe.mem,
      spill.slot,gc]
    exact (push.keep 3 (by decide)).trans (call.keep 3 (by decide))
  obtain ⟨u,ru,iu,restore⟩ := ToolsTrace.popReg pv.toSite
    (hv.descriptor.image.read (.inr (by rw [pos]; omega))) 0x14ea 3 1
    (pop_r64_effect_step_data 0x1000014e9 0x5b (by decide) (by decide))
    (pop_r64_effect_exact_data 0x1000014e9 0x5b (by decide)) rfl rfl rfl
  have hu := hv.same (t := u) restore.mem
  have last : Binary.Site minusCode u 0x14ea :=
    ⟨ru,iu,wide,hu.descriptor.image.code minusFound⟩
  have pu : Safe a u := pv'.join (.cons (off pv.rip) restore.trace (.nil _))
  have pos' : stackPtr u = pushAddr a := by
    have popped : stackPtr u = stackPtr v + 8 := restore.rsp
    rw [popped,pos,pushAddr,BitVec.sub_add_cancel,sc]
  have top : stackTop u = gpr s 5 := by
    change memLoad u.external (stackPtr u) 64 = _
    rw [pos',restore.mem,pv.mem,outside body.writes _ (by omega) (by omega) (by omega),pe.mem,
      cd.load _ _ (by omega) (by unfold SpanAt; intros; omega),pc.mem,push.slot,call.keep 5 (by decide)]
  obtain ⟨q,rq,iq,pop⟩ := ToolsTrace.popReg last
    (hu.descriptor.image.read (.inr (by rw [pos']; omega))) 0x14eb 5 1
    (pop_r64_effect_step_data 0x1000014ea 0x5d (by decide) (by decide))
    (pop_r64_effect_exact_data 0x1000014ea 0x5d (by decide)) rfl rfl rfl
  have hq := hu.same (t := q) pop.mem
  have back : Binary.Site minusCode q 0x14eb :=
    ⟨rq,iq,wide,hq.descriptor.image.code minusFound⟩
  have here : stackPtr q = pushAddr s := by
    have popped : stackPtr q = stackPtr u + 8 := pop.rsp
    rw [popped,pos',pushAddr,BitVec.sub_add_cancel,call.sp]
  have ra : stackTop q = pcAt ret := by
    change memLoad q.external (stackPtr q) 64 = _
    rw [here,pop.mem,restore.mem,pv.mem,outside body.writes _ (by omega) (by omega) (by omega),
      pe.mem,cd.load _ _ (by omega) (by unfold SpanAt; intros; omega),pc.mem,
      cb.load _ _ (by omega) (by unfold SpanAt; intros; omega),call.slot]
  obtain ⟨t,out⟩ := ToolsTrace.ret back
    (hq.descriptor.image.read (.inr (by rw [here]; omega))) (by rw [ra]; exact low) rfl rfl
  have resumed := out.rip.trans ra
  have exit := out.trace (by rw [resumed]; exact call.resume)
  have safe : Safe a t := pu.join (.cons (off last.rip) pop.trace
    (.cons (off back.rip) exit (.nil _)))
  refine ⟨t,⟨.cons call.trace (safeRoute safe),out.ready,resumed,?_,?_,?_⟩,safe⟩
  · change Accum t (xs ++ _root_.JobChannel.Harness.literal (toString (gpr s 6).toInt))
    rw [← reg 6 (by decide) (by decide)]
    exact hq.same out.mem
  · rw [out.mem,pop.mem,restore.mem,pv.mem]
    have delta := frame body.writes
    rw [pe.mem] at delta
    have extra := cd.widen (Q := libraryWrites s) (by
      intro j hj
      left
      unfold SpanAt at hj
      unfold Spills
      omega)
    rw [pc.mem] at extra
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
        omega)).trans (extra.trans delta))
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
    by_cases rbx' : j = 3
    · subst j
      exact restore.set.trans rbx
    rw [restore.keep j (by simp only [List.mem_cons,List.not_mem_nil,or_false,not_or]; exact ⟨rsp,rbx'⟩)]
    have free : ∀ i, i ∉ ([0,1,2,6,7,8,9,10,11] : List Reg) → i ≠ 3 → i ∉ signedWork :=
      by unfold signedWork work; decide
    rw [gv,setReg,ite_eq_right rsp,body.keep j (free j hj rbx'),reg j rsp rbp]

end JobChannel.HTTPS.Agent.ProcessResults.Decimal
