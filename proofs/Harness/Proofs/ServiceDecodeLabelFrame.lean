import Harness.Proofs.ServiceDecodeRemember
import Harness.Proofs.ServiceDecodeLabelOps
set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2200000
namespace JobChannel.HTTPS.Agent.ServiceElf.Decode
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open _root_.JobChannel.Harness
open ToolsArgs (slotSP savedMemory libSpill writePrefix)
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ]
  {s t u v : X86.State σ} {m m' : σ} {i j k a stop pc : Nat} {x : Word}
  {raw buf bs xs ys : Bytes} {chunks : List Bytes}

variable {P Q : Nat → Prop} {c : Region} {ancestor : X86.State σ} {n l : Nat}
variable {seen : List Bytes} {opt : Option Bytes} {v : Nat}

structure LabelAt (s t : X86.State σ) (pc : Nat) : Prop extends Binary.Site labelCode t pc where
  args : CalleeArgs s
  path : Walk s t
  delta : Changed s.external t.external (Spills s 5)
  bp : memLoad t.external (slotSP s 1) 64 = gpr s 5
  bx : memLoad t.external (slotSP s 2) 64 = gpr s 3
  sp : stackPtr t = slotSP s 3
  keep : ∀ r ∈ ([12,13,14,15] : List Reg), gpr t r = gpr s r

structure LabelDone (s t : X86.State σ) (x : Word) : Prop where
  result : Back s t t.external x
  delta : Changed s.external t.external (Spills s 5)

theorem LabelAt.loaded (p : LabelAt s t pc) : Loaded t.external := p.delta.live p.args.loaded

theorem LabelAt.later (p : LabelAt s t i) (q : Cursor labelCode t u j)
    (sp : gpr u 4 = gpr t 4)
    (r12 : gpr u 12 = gpr t 12) (r13 : gpr u 13 = gpr t 13)
    (r14 : gpr u 14 = gpr t 14) (r15 : gpr u 15 = gpr t 15) :
    LabelAt s u j := by
  refine ⟨q.toSite,p.args,p.path.join q.path,q.mem.symm ▸ p.delta,?_,?_,sp.trans p.sp,?_⟩
  · rw [q.mem,p.bp]
  · rw [q.mem,p.bx]
  · intro r hr
    refine Eq.trans ?_ (p.keep r hr)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl <;> assumption

variable [StackModel σ]

theorem labelReturn (p : LabelAt s t 0x4725) (val : gpr t 0 = x) :
    ∃ u, LabelDone s u x := by
  have := p.args.room.sp 1 (by decide)
  have := p.args.room.sp 2 (by decide)
  obtain ⟨lo,hi⟩ := p.args.room
  obtain ⟨a,ha,ga⟩ := x4725 p.toSite.start
  have sp : stackPtr a = slotSP s 2 := by
    change gpr a 4 = _
    rw [ga]
    change stackPtr t + 8 = _
    rw [p.sp,slotSP,BitVec.sub_add_cancel]
  have live : Loaded a.external := ha.mem.symm ▸ p.loaded
  obtain ⟨b,rb,ib,wb⟩ := ha.toSite.popReg
    (by rw [sp]; exact live.read (.inr (.inl (by omega)))) 0x472a 3 1
    (pop_r64_effect_step_data 0x100004729 0x5b (by decide) (by decide))
    (pop_r64_effect_exact_data 0x100004729 0x5b (by decide)) rfl rfl rfl
  have sb : stackPtr b = slotSP s 1 := by rw [wb.rsp,sp,slotSP]; exact BitVec.sub_add_cancel _ _
  have lb : Loaded b.external := wb.mem.symm ▸ live
  have pb : Binary.Site labelCode b 0x472a := ⟨rb,ib,p.wide,lb.code labelFound⟩
  obtain ⟨c,rc,ic,wc⟩ := pb.popReg
    (by rw [sb]; exact lb.read (.inr (.inl (by omega)))) 0x472b 5 1
    (pop_r64_effect_step_data 0x10000472a 0x5d (by decide) (by decide))
    (pop_r64_effect_exact_data 0x10000472a 0x5d (by decide)) rfl rfl rfl
  have sc : stackPtr c = stackPtr s := by rw [wc.rsp,sb,slotSP]; exact BitVec.sub_add_cancel _ _
  have lc : Loaded c.external := wc.mem.symm ▸ lb
  have pc : Binary.Site labelCode c 0x472b := ⟨rc,ic,p.wide,lc.code labelFound⟩
  have target : stackTop c = stackTop s := by
    change memLoad c.external (stackPtr c) 64 = _
    rw [sc,wc.mem,wb.mem,ha.mem,p.delta.load _ _ (by omega) (by unfold Spills; intros; omega)]
    rfl
  obtain ⟨u,r⟩ := ret pc (by rw [sc]; exact lc.read (.inr (.inl (by omega))))
    (by rw [target]; exact p.args.target) rfl rfl
  have endMem := r.mem.trans (wc.mem.trans (wb.mem.trans ha.mem))
  refine ⟨u,⟨(((p.path.join ha.path).join (walk_one wb.step)).join (walk_one wc.step)).join
    (walk_one r.step),r.rip.trans target,r.ready,by rw [r.rsp,sc],rfl,?_,?_⟩,endMem.symm ▸ p.delta⟩
  · intro j hj
    have all : ∀ j ∈ preserved, j ≠ 4 ∧ (j = 3 ∨ j = 5 ∨ j ∈ ([12,13,14,15] : List Reg)) := by decide
    obtain ⟨ne,cases⟩ := all j hj
    rw [r.keep j (by simpa using ne)]
    rcases cases with rfl|rfl|other
    · rw [wc.keep 3 (by decide),wb.set]
      change memLoad a.external (stackPtr a) 64 = _
      rw [sp,ha.mem,p.bx]
    · rw [wc.set]
      change memLoad b.external (stackPtr b) 64 = _
      rw [sb,wb.mem,ha.mem,p.bp]
    · have ok : ∀ j ∈ ([12,13,14,15] : List Reg), j ≠ 3 ∧ j ≠ 5 := by decide
      obtain ⟨n3,n5⟩ := ok j other
      rw [wc.keep j (by simp; exact ⟨ne,n5⟩),wb.keep j (by simp; exact ⟨ne,n3⟩),ga,setReg,
        ite_eq_right ne,p.keep j other]
  · rw [r.keep 0 (by decide),wc.keep 0 (by decide),wb.keep 0 (by decide),ga]; exact val

theorem labelEnter [Separate σ] (h : Binary.Site labelCode s 0x46de) (args : CalleeArgs s) :
    ∃ t, LabelAt s t 0x46e4 ∧ ∀ j, j ≠ 4 → j ≠ 5 → gpr t j = gpr s j := by
  obtain ⟨lo,hi⟩ := args.room
  have := args.room.sp 1 (by decide)
  have := args.room.sp 2 (by decide)
  have := args.room.sp 3 (by decide)
  have ptr : pushAddr s = slotSP s 1 := rfl
  obtain ⟨a,wa⟩ := x46de h (by rw [ptr]; exact args.loaded.write (.inr (.inl (by omega))))
  have da : Changed s.external a.external (SpanAt (slotSP s 1) 8) := by
    rw [wa.mem,ptr]; exact change _ _ _ (by omega)
  have pa : Binary.Site labelCode a 0x46df :=
    ⟨wa.ready,wa.rip,h.wide,(da.live args.loaded).code labelFound⟩
  obtain ⟨b,hb,gb⟩ := x46df pa.start
  have live : Loaded b.external := hb.mem.symm ▸ da.live args.loaded
  have atB : pushAddr b = slotSP s 2 := by
    have sp : stackPtr b = stackPtr a := by change gpr b 4 = _; rw [gb]; rfl
    rw [pushAddr,sp,wa.sp,ptr]; rfl
  obtain ⟨c,wc⟩ := x46e2 hb.toSite (by rw [atB]; exact live.write (.inr (.inl (by omega))))
  have dc : Changed b.external c.external (SpanAt (slotSP s 2) 8) := by
    rw [wc.mem,atB]; exact change _ _ _ (by omega)
  have lc := dc.live live
  have pc : Binary.Site labelCode c 0x46e3 := ⟨wc.ready,wc.rip,h.wide,lc.code labelFound⟩
  have atC : pushAddr c = slotSP s 3 := by rw [pushAddr,wc.sp,atB]; rfl
  obtain ⟨u,wu⟩ := x46e3 pc (by rw [atC]; exact lc.write (.inr (.inl (by omega))))
  have du : Changed c.external u.external (SpanAt (slotSP s 3) 8) := by
    rw [wu.mem,atC]; exact change _ _ _ (by omega)
  have same (j : Reg) (n4 : j ≠ 4) (n5 : j ≠ 5) : gpr u j = gpr s j := by
    rw [wu.keep j (by simpa using n4),wc.keep j (by simpa using n4),
      gb,setReg,ite_eq_right n5,wa.keep j (by simpa using n4)]
  have keep : ∀ r ∈ ([12,13,14,15] : List Reg), r ≠ 4 ∧ r ≠ 5 := by decide
  refine ⟨u,⟨⟨wu.ready,wu.rip,h.wide,(du.live lc).code labelFound⟩,args,
    (((walk_one wa.step).join hb.path).join (walk_one wc.step)).join (walk_one wu.step),
    ?_,?_,?_,wu.sp.trans atC,fun r hr => same r (keep r hr).1 (keep r hr).2⟩,same⟩
  · rw [hb.mem] at dc
    exact ((da.widen (by unfold SpanAt Spills; intros; omega)).trans
      (dc.widen (by unfold SpanAt Spills; intros; omega))).trans
      (du.widen (by unfold SpanAt Spills; intros; omega))
  · rw [du.load _ _ (by omega) (by unfold SpanAt; intros; omega),
      dc.load _ _ (by omega) (by unfold SpanAt; intros; omega),hb.mem,← ptr,wa.slot]
  · rw [du.load _ _ (by omega) (by unfold SpanAt; intros; omega),← atB,wc.slot,gb]
    exact wa.keep 3 (by decide)

end JobChannel.HTTPS.Agent.ServiceElf.Decode
