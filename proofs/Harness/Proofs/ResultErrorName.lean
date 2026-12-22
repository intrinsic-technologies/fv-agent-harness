import Harness.Proofs.ResultErrorChoice

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 3200000

namespace JobChannel.HTTPS.Agent.ProcessResults.Err
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open ToolsShared
open _root_.JobChannel.Harness (literal)
open Harness.Spec.Headline

variable {s a t : CPU} {xs : Bytes} {ret : Nat}

theorem accumAbove {P : Nat → Prop} (buf : Accum s xs)
    (frame : Changed s.external t.external P) (lo : ∀ j, P j → 0x100030200 ≤ j) :
    Accum t xs := by
  cases buf with
  | fit data => exact .fit (data.move frame lo)
  | full d count flag over =>
    have len : (0x10000c008 : Word).toNat = 0x10000c008 := rfl
    have err : (0x10000c018 : Word).toNat = 0x10000c018 := rfl
    refine .full (d.move frame (by intro j hit; have := lo j hit; omega)) ?_ ?_ over
    · rw [frame.load _ _ (by decide) (by intro j _ _ hit; have := lo j hit; omega),count]
    · rw [frame.load _ _ (by decide) (by intro j _ _ hit; have := lo j hit; omega)]
      exact flag

private theorem setFramePointer (p : Binary.Site nameCode s 0x15b1) :
    ∃ t, ToolsTrace.Cursor nameCode s t 0x15b4 ∧ gpr t = setReg (gpr s) 5 (gpr s 4) := by
  obtain ⟨t,pt,e⟩ := ToolsTrace.exec p.tracked 0x15b4
    (mov_r64_r64_effect_step 0x1000015b1 0x48 0xe5 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x1000015b1 0x48 0xe5 (by decide) (by decide))
    p.rip rfl rfl rfl rfl
  exact ⟨t,pt,written (t := t) (s := s) (d := 5) e.writes (fun x ne =>
    e.agrees.agree (.reg x) (by change _ ∉ [Component.reg 5,.rip]; simp; exact ne) rfl)⟩

theorem errnoName (buf : Accum s xs) (room : ToolsShared.Room s)
    (call : ToolsTrace.Pushed s a 0x15b0 (pcAt ret))
    (low : (pcAt ret).toNat < memoryLimit Mem) :
    ∃ t, LibraryReturn s t ret xs ∧ Safe a t ∧
      Message (gpr t 0) (literal (ResultIO.errno (gpr s 7).toInt)) := by
  have sp := room.push
  unfold ToolsShared.Room at room
  have stk : (pushAddr a).toNat = (pushAddr s).toNat - 8 := by
    rw [pushAddr,call.sp,sub_nat (by change 8 ≤ _; omega)]
    rfl
  have sa : Changed s.external a.external (SpanAt (pushAddr s) 8) := by
    rw [call.mem]
    exact change _ _ _ (by omega)
  have la := sa.live buf.descriptor.image
  have entry : Binary.Site nameCode a 0x15b0 := ⟨call.ready,call.rip,wide,la.code nameCodeFound⟩
  obtain ⟨b,push⟩ := ToolsTrace.pushReg entry (la.write (.inr (by omega))) 0x15b1 5 1
    (push_r64_effect_step_data 0x1000015b0 0x55 (by decide))
    (push_r64_effect_exact_data 0x1000015b0 0x55 (by decide)) rfl rfl rfl
  have ab : Changed a.external b.external (SpanAt (pushAddr a) 8) := by
    rw [push.mem]
    exact change _ _ _ (by omega)
  have image := ab.live la
  obtain ⟨c,pc,ec⟩ := setFramePointer ⟨push.ready,push.rip,wide,image.code nameCodeFound⟩
  have arg : gpr c 7 = gpr s 7 := by
    rw [ec]
    exact (push.keep 7 (by decide)).trans (call.keep 7 (by decide))
  obtain ⟨d,trace,mem,keep,str,offD,finish⟩ :=
    selectName pc.toSite (gpr s 7).toInt (by rw [arg])
  have db := mem.trans pc.mem
  have ld : Loaded d.external := db.symm ▸ image
  have sd : stackPtr d = pushAddr a := by
    change gpr d 4 = _
    rw [keep 4 (by decide),ec]
    exact push.sp
  have bp : stackTop d = gpr s 5 := by
    change memLoad d.external (stackPtr d) 64 = _
    rw [db,sd,push.slot,call.keep 5 (by decide)]
  obtain ⟨e,pop,offE,leave⟩ := finish (ld.read (.inr (by rw [sd]; omega))) ld
  have se : stackPtr e = pushAddr s := by
    rw [pop.rsp,sd,pushAddr,show BitVec.ofNat 64 (8*1) = 8 from rfl,
      BitVec.sub_add_cancel,call.sp]
  have le : Loaded e.external := pop.mem.symm ▸ ld
  have top : stackTop e = pcAt ret := by
    change memLoad e.external (stackPtr e) 64 = _
    rw [se,pop.mem,db,ab.load _ _ (by omega) (by unfold SpanAt; intros; omega),call.slot]
  obtain ⟨t,out⟩ := leave (le.read (.inr (by rw [se]; omega))) (by rw [top]; exact low)
  have ip := out.rip.trans top
  have step := out.trace (by rw [ip]; exact call.resume)
  have path : Safe a t := .cons (offAt call.rip) push.trace
    (((namePath pc.route).join trace).join (.cons offD pop.trace (.cons offE step (.nil _))))
  have changed : Changed s.external t.external (Spills s 2) := by
    rw [out.mem,pop.mem,db]
    exact (sa.widen (Q := Spills s 2) (by unfold Spills SpanAt; intros; omega)).trans
      (ab.widen (by unfold Spills SpanAt; intros; omega))
  refine ⟨t,⟨.cons call.trace (routeOf path),out.ready,ip,
    accumAbove buf changed (by unfold Spills; intros; omega),
    changed.widen (by unfold Spills libraryWrites; intros; left; unfold Spills; omega),?_⟩,path,?_⟩
  · intro j ne
    by_cases rsp : j = 4
    · subst j
      change stackPtr t = stackPtr s
      rw [out.rsp,se,pushAddr,BitVec.sub_add_cancel]
    have ne4 : j ∉ ([4] : List Reg) := by simpa using rsp
    rw [out.keep j ne4]
    by_cases rbp : j = 5
    · subst j
      rw [pop.set,bp]
    have ne0 : j ∉ ([0] : List Reg) := by
      intro eq
      rw [List.mem_singleton] at eq
      subst j
      exact ne (by decide)
    have ne45 : j ∉ ([4,5] : List Reg) := by
      simp only [List.mem_cons,List.not_mem_nil,or_false,not_or]
      exact ⟨rsp,rbp⟩
    rw [pop.keep j ne45,keep j ne0,ec,setReg,ite_eq_right rbp,
      push.keep j ne4,call.keep j ne4]
  · rw [out.keep 0 (by decide),pop.keep 0 (by decide)]
    exact str

end JobChannel.HTTPS.Agent.ProcessResults.Err
