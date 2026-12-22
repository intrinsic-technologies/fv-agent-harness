import Harness.Proofs.ResultErrorBody
import Harness.Proofs.ResultErrorName

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 4800000

namespace JobChannel.HTTPS.Agent.ProcessResults.Err
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open ToolsShared
open ToolsArgs (slotSP)
variable {s a : CPU} {ret : Nat} {xs : Bytes}

theorem startCall (track : Prop) (call : ToolsTrace.Pushed s a 0x2270 (pcAt ret))
    (room : ToolsShared.Room s) (low : 0x103ef0120 ≤ (stackPtr s).toNat)
    (buf : Accum s xs) :
    ∃ t, Body track a s t ret 0x2287 xs ∧ gpr t 7 = 0x10000c000 ∧ gpr t 6 = gpr s 7 := by
  have high := room.2
  have one := room.sp 1 (by decide)
  have two := room.sp 2 (by decide)
  have three := room.sp 3 (by decide)
  have four := room.sp 4 (by decide)
  have addr1 : pushAddr s = slotSP s 1 := rfl
  have addr2 : pushAddr a = slotSP s 2 := by rw [pushAddr,call.sp]; rfl
  have sa : Changed s.external a.external (SpanAt (slotSP s 1) 8) := by
    rw [call.mem,addr1]
    exact change _ _ _ (by omega)
  have la := sa.live buf.descriptor.image
  have start : Binary.Site callCode a 0x2270 := ⟨call.ready,call.rip,wide,la.code callCodeFound⟩
  obtain ⟨b,saveBP⟩ := push2270 start (la.write (.inr (by rw [addr2]; omega)))
  have ab : Changed a.external b.external (SpanAt (slotSP s 2) 8) := by
    rw [saveBP.mem,addr2]
    exact change _ _ _ (by omega)
  have lb := ab.live la
  have bsite : Binary.Site callCode b 0x2271 := ⟨saveBP.ready,saveBP.rip,wide,lb.code callCodeFound⟩
  obtain ⟨c,pc,ec⟩ := step2271 bsite.tracked
  have lc : Loaded c.external := pc.mem.symm ▸ lb
  have csp : stackPtr c = slotSP s 2 := by
    change gpr c 4 = _
    rw [ec]
    exact saveBP.sp.trans addr2
  have addr3 : pushAddr c = slotSP s 3 := by rw [pushAddr,csp]; rfl
  obtain ⟨d,save14⟩ := push2274 pc.toSite (lc.write (.inr (by rw [addr3]; omega)))
  have bd : Changed b.external d.external (SpanAt (slotSP s 3) 8) := by
    rw [save14.mem,pc.mem,addr3]
    exact change _ _ _ (by omega)
  have ld := bd.live lb
  have addr4 : pushAddr d = slotSP s 4 := by rw [pushAddr,save14.sp,addr3]; rfl
  obtain ⟨e,saveBX⟩ := push2276 ⟨save14.ready,save14.rip,wide,ld.code callCodeFound⟩
    (ld.write (.inr (by rw [addr4]; omega)))
  have de : Changed d.external e.external (SpanAt (slotSP s 4) 8) := by
    rw [saveBX.mem,addr4]
    exact change _ _ _ (by omega)
  have le := de.live ld
  have startArgs : Binary.Site callCode e 0x2277 :=
    ⟨saveBX.ready,saveBX.rip,wide,le.code callCodeFound⟩
  obtain ⟨f,pf,ef⟩ := step2277 startArgs.tracked
  obtain ⟨g,pg,eg⟩ := step227a pf
  obtain ⟨h,ph,eh⟩ := step227d pg
  obtain ⟨t,pt,et⟩ := step2284 ph
  have changes : Changed s.external t.external (Spills s 4) := by
    rw [pt.mem]
    exact (((sa.widen (Q := Spills s 4) (by unfold SpanAt Spills; intros; omega)).trans
      (ab.widen (by unfold SpanAt Spills; intros; omega))).trans
      (bd.widen (by unfold SpanAt Spills; intros; omega))).trans
      (de.widen (by unfold SpanAt Spills; intros; omega))
  have stable (x : Reg) (h4 : x ≠ 4) (h5 : x ≠ 5) : gpr e x = gpr s x := by
    have skip : x ∉ ([4] : List Reg) := by simpa using h4
    rw [saveBX.keep x skip,save14.keep x skip,ec,setReg,ite_eq_right h5,
      saveBP.keep x skip,call.keep x skip]
  have bp : memLoad b.external (slotSP s 2) 64 = gpr s 5 := by
    rw [← addr2,saveBP.slot,call.keep 5 (by decide)]
  have reg14 : memLoad d.external (slotSP s 3) 64 = gpr s 14 := by
    rw [← addr3,save14.slot,ec]
    exact (saveBP.keep 14 (by decide)).trans (call.keep 14 (by decide))
  have bx : memLoad e.external (slotSP s 4) 64 = gpr s 3 := by
    rw [← addr4,saveBX.slot,save14.keep 3 (by decide),ec]
    exact (saveBP.keep 3 (by decide)).trans (call.keep 3 (by decide))
  have ip : memLoad a.external (slotSP s 1) 64 = pcAt ret := call.slot
  have path : Safe a t := .cons (offAt call.rip) saveBP.trace
    ((callPath pc.route).join (.cons (offAt pc.rip) save14.trace
      (.cons (offAt save14.rip) saveBX.trace (callPath pt.route))))
  refine ⟨t,⟨.cons call.trace (routeOf path),fun _ => path,pt.toSite,
    accumAbove buf changes (by unfold Spills; intros; omega),
    changes.widen (by intro j hit; left; unfold Spills at hit ⊢; omega),room,low,
    ?_,?_,?_,?_,?_,?_,?_,?_⟩,?_,?_⟩
  · change gpr t 4 = _
    rw [et,eh,eg,ef]
    exact saveBX.sp.trans addr4
  · rw [et,eh,eg,ef]
    exact stable 6 (by decide) (by decide)
  · rw [et,eh]; rfl
  · intro x ne
    have neq (y : Reg) (h : y ∈ ([0,1,2,3,4,5,6,7,8,9,10,11,14] : List Reg)) :
        x ≠ y := by intro eq; subst x; exact ne h
    rw [et,setReg,ite_eq_right (neq 7 (by decide)),eh,setReg,ite_eq_right (neq 14 (by decide)),
      eg,setReg,ite_eq_right (neq 6 (by decide)),ef,setReg,ite_eq_right (neq 3 (by decide))]
    exact stable x (neq 4 (by decide)) (neq 5 (by decide))
  · rw [pt.mem,bx]
  · rw [pt.mem,de.load _ _ (by omega) (by unfold SpanAt; intros; omega),reg14]
  · rw [pt.mem,de.load _ _ (by omega) (by unfold SpanAt; intros; omega),
      bd.load _ _ (by omega) (by unfold SpanAt; intros; omega),bp]
  · rw [pt.mem,de.load _ _ (by omega) (by unfold SpanAt; intros; omega),
      bd.load _ _ (by omega) (by unfold SpanAt; intros; omega),
      ab.load _ _ (by omega) (by unfold SpanAt; intros; omega),ip]
  · rw [et,eh]; rfl
  · rw [et,eh,eg,ef]
    exact stable 7 (by decide) (by decide)

end JobChannel.HTTPS.Agent.ProcessResults.Err
