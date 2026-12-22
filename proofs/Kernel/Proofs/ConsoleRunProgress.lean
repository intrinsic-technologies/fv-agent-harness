import Kernel.Proofs.ConsoleRunSuffix

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.Console
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {dest : Destination}
  {b₀ b : PlatformState} {i entry n offset size : Nat} {m : Ram} {r : Regs}
  {pc atCall ret next : Addr} {mask : UInt8}
  {report : List Uart.Write} {bytes : List UInt8}

namespace Wait

theorem samplePlan (he : EnvValid c6iMetalLayout e) (pos : Position w e sig b₀ i b)
    (loop : LoopAt n mask (view b)) :
    Resume.Plan e sig (ReportStep dest w e sig b₀) i b (fun j c =>
      Passed w e sig b₀ i b j c ∧ (Finished e sig b₀ mask j c ∨
        ((view c).pc = 0x20a4bc ∧ (view c).regs[1] = bump n))) := by
  have arg : (regRdi b.cpu).toNat % 256 = mask.toNat := by
    have eq := congrArg BitVec.toNat loop.arg
    rw [BitVec.toNat_setWidth] at eq
    exact eq
  have plan := poll (dest := dest) he pos ⟨loop.ip,loop.port⟩ arg
  apply (plan.plan.map (Q := ReportStep dest w e sig b₀) (fun _ _ _ _ _ h => Or.inr h)).bind
  rintro j a ⟨mid,quiet,mem,k,le,rfl,ip,regs,_,ready⟩
  obtain ⟨saved,cert⟩ := loop.sampled (c := a) (status := e.uartStatus k) ip regs
  have post := mid.follow (dest := dest) he cert (by
    intro y hy
    rw [hy.ram]
    exact Frame.refl _)
  apply post.plan.weaken
  intro l c result
  have frame := result.unchanged (fun _ hy => hy.ram)
  obtain ⟨y,answer,matchY,_⟩ := result.final
  have keep : KeepsRegs [0,9,10] (view b).regs (view c).regs := by
    rw [matchY.regs]
    exact (saved.mono (by simp)).trans (answer.keep.mono (by simp))
  refine ⟨⟨result.pos,Nat.le_trans (Nat.le_succ_of_le le) result.le,quiet.trans result.silent,
    mem.trans frame,keep.mono (by simp)⟩,?_⟩
  rcases answer.result with ⟨pc,exitVal⟩ | again
  · left
    refine ⟨matchY.pc.trans pc,?_⟩
    rw [matchY.regs]
    exact exitVal.imp_right fun pair => ⟨pair.1,result.ready (ready pair.2.1 pair.2.2)⟩
  · exact .inr ⟨matchY.pc.trans again,(keep 1 (by decide) (by decide)).trans loop.count⟩

theorem countdownPlan (he : EnvValid c6iMetalLayout e) (pos : Position w e sig b₀ i b)
    (ip : (view b).pc = 0x20a4bc) (count : (view b).regs[1] = bump (n+1))
    (bound : n < 200000) :
    Resume.Plan e sig (ReportStep dest w e sig b₀) i b (fun j c =>
      Passed w e sig b₀ i b j c ∧ (Finished e sig b₀ mask j c ∨
        ((view c).pc = 0x20a4a0 ∧ (view c).regs[1] = bump n ∧ 0 < n))) := by
  have cert := Decide.countExit ip count bound
  have post := pos.follow (dest := dest) he cert (by
    intro y hy
    rw [hy.ram]
    exact Frame.refl _)
  apply post.plan.weaken
  intro j c result
  have frame := result.unchanged (fun _ hy => hy.ram)
  obtain ⟨y,out,mt,_⟩ := result.final
  refine ⟨⟨result.pos,result.le,result.silent,frame,?_⟩,?_⟩
  · rw [mt.regs]
    exact out.keep.mono (by simp)
  · rcases out.result with ⟨pc,zero⟩ | ⟨pc,remaining,positive⟩
    · exact .inl ⟨mt.pc.trans pc,.inl (by rw [mt.regs,zero])⟩
    · exact .inr ⟨mt.pc.trans pc,by rw [mt.regs,remaining],positive⟩

theorem spinPlan (he : EnvValid c6iMetalLayout e) (pos : Position w e sig b₀ i b)
    (loop : LoopAt n mask (view b)) (positive : 0 < n) (bound : n ≤ 200000) :
    Resume.Plan e sig (ReportStep dest w e sig b₀) i b (fun j c =>
      Passed w e sig b₀ i b j c ∧ Finished e sig b₀ mask j c) := by
  induction n generalizing i b with
  | zero => omega
  | succ n ih =>
    apply (samplePlan (dest := dest) he pos loop).bind
    rintro j a ⟨pass,done | ⟨ip,count⟩⟩
    · exact .here ⟨pass,done⟩
    apply (countdownPlan (mask := mask) (dest := dest) he pass.pos ip count (by omega)).bind
    rintro k c ⟨decrement,done | ⟨pc,remaining,nonzero⟩⟩
    · exact .here ⟨pass.trans decrement,done⟩
    have path := pass.trans decrement
    have again := loop.restart path.keep pc remaining
    exact (ih path.pos again nonzero (by omega)).weaken fun result =>
      ⟨path.trans result.1,result.2⟩

theorem runPlan (he : EnvValid c6iMetalLayout e) (pos : Position w e sig b₀ i b)
    (call : Call pc ret) (ip : (view b).pc = pc) (sp : (view b).regs[4] = 0x123fd40)
    (arg : (view b).regs[7].setWidth 8 = mask.toBitVec) :
    Resume.Plan e sig (ReportStep dest w e sig b₀) i b
      (Result w e sig b₀ ret mask i b) := by
  apply (beginCall (dest := dest) he pos call ip sp arg).plan.bind
  intro j a setup
  apply (spinPlan (dest := dest) he setup.pos setup.loop (by decide) (by decide)).bind
  rintro k c ⟨pass,pc',value⟩
  have saved := setup.saved.frame (pass.frame.mono (stack_stable pos.ready.cpu.world))
  have rsp := (pass.keep 4 (by decide) (by decide)).trans setup.sp
  have cert := leave call pc' rsp saved
  have post := pass.pos.follow (dest := dest) he cert (by
    intro y hy
    rw [hy.ram]
    exact Frame.refl _)
  apply post.plan.weaken
  intro l d done
  have frame := done.unchanged (fun _ hy => hy.ram)
  obtain ⟨y,out,mt,_⟩ := done.final
  refine ⟨done.pos,Nat.le_trans setup.le (Nat.le_trans pass.le done.le),
    setup.silent.trans (pass.silent.trans done.silent),
    setup.frame.trans ((pass.frame.trans frame).mono fun _ hp => hp.1),
    mt.pc.trans out.pc,?_,?_,?_,?_⟩
  · rw [mt.regs,out.sp]
  · rw [mt.regs,out.base]
  · rw [mt.regs]
    exact (setup.keep.mono (by simp)).trans
      ((pass.keep.mono (by simp)).trans (out.keep.mono (by simp)))
  · rw [mt.regs,out.keep 0 (by decide) (by decide)]
    exact value.imp_right fun pair => ⟨pair.1,done.ready pair.2⟩

theorem invokePlan (he : EnvValid c6iMetalLayout e) (pos : Position w e sig b₀ i b)
    (req : Request pc atCall ret mask) (ip : (view b).pc = pc) (sp : (view b).regs[4] = 0x123fd40) :
    Resume.Plan e sig (ReportStep dest w e sig b₀) i b (fun j c =>
      Preserved w e sig b₀ i b j c ∧ (view c).pc = ret ∧
      ((view c).regs[0] = 0 ∨ ((view c).regs[0] = 1 ∧
        uartReadyFor e (traceWith e sig b₀) (obsWith e sig b₀) j mask))) := by
  have first := pos.follow (dest := dest) he (request req ip) (by
    rintro y ⟨_,_,_,ram⟩
    rw [ram]
    exact Frame.refl _)
  apply first.plan.bind
  intro k a mid
  have mem := mid.unchanged (fun _ h => h.2.2.2)
  obtain ⟨y,⟨pc',arg,saved,_⟩,mt,_⟩ := mid.final
  have rsp : (view a).regs[4] = 0x123fd40 := by
    rw [mt.regs,saved 4 (by decide) (by decide),sp]
  have maskAt : (view a).regs[7].setWidth 8 = mask.toBitVec := by rw [mt.regs,arg]
  apply (runPlan (dest := dest) he mid.pos req.call (mt.pc.trans pc') rsp maskAt).weaken
  intro j c out
  refine ⟨⟨out.pos,Nat.le_trans mid.le out.le,mid.silent.trans out.silent,
    (mem.mono fun _ hp => hp.1).trans out.frame,out.sp,?_,?_⟩,out.pc,out.value⟩
  · rw [out.base,mt.regs,saved 5 (by decide) (by decide)]
  · have regs := out.keep
    rw [mt.regs] at regs
    exact (saved.mono (by simp)).trans (regs.mono (by simp))

theorem testRequestPlan (he : EnvValid c6iMetalLayout e) (pos : Position w e sig b₀ i b)
    (req : Request pc atCall ret mask) (test : Test ret next)
    (ip : (view b).pc = pc) (sp : (view b).regs[4] = 0x123fd40) :
    Resume.Plan e sig (ReportStep dest w e sig b₀) i b (fun j c =>
      Preserved w e sig b₀ i b j c ∧ ((view c).pc = 0x20a46c ∨
        ((view c).pc = next ∧ uartReadyFor e (traceWith e sig b₀) (obsWith e sig b₀) j mask))) := by
  apply (invokePlan (dest := dest) he pos req ip sp).bind
  rintro k a ⟨pre,pc',answer⟩
  have last := pre.pos.follow (dest := dest) he (branch test pc') (by
    rintro y ⟨_,_,ram⟩
    rw [ram]
    exact Frame.refl _)
  apply last.plan.weaken
  intro j c final
  have mem := final.unchanged (fun _ h => h.2.2)
  obtain ⟨y,⟨target,regs,_⟩,mt,_⟩ := final.final
  have same := mt.regs.trans regs
  refine ⟨⟨final.pos,Nat.le_trans pre.le final.le,pre.silent.trans final.silent,
    pre.frame.trans (mem.mono fun _ hp => hp.1),?_,?_,?_⟩,?_⟩
  · rw [same,pre.sp]
  · rw [same,pre.base]
  · rw [same]; exact pre.keep
  · rw [mt.pc,target]
    rcases answer with zero | ⟨one,ready⟩
    · left
      rw [zero,ite_eq_left (by decide)]
    · right
      refine ⟨?_,final.ready ready⟩
      rw [one,ite_eq_right (by decide)]

end Wait

namespace Tx

theorem streamPlan (he : EnvValid c6iMetalLayout e)
    (h : Sending dest w e sig b₀ entry report m offset size bytes i b)
    (pc : (view b).pc = loopPc offset size) (buf : Buffer offset bytes m)
    (count : offset + bytes.length = size) :
    Resume.Plan e sig (ReportStep dest w e sig b₀) i b (End w e sig b₀ m) := by
  induction bytes generalizing offset i b with
  | nil =>
    have stop : (view b).pc = 0x20a462 := pc.trans (ite_eq_left count)
    apply (Wait.invokePlan (dest := dest) he h.pos .finish stop h.regs.sp).weaken
    rintro j c ⟨pass,epilogue,_⟩
    exact (h.waited pass).finish epilogue
  | cons ch rest ih =>
    have bound : size ≤ 280 := count ▸ buf.1
    rw [List.length_cons] at count
    have lt : offset < size := by omega
    have send : (view b).pc = 0x20a440 := pc.trans (ite_eq_right (Nat.ne_of_lt lt))
    apply (Wait.testRequestPlan (dest := dest) he h.pos .send .send send h.regs.sp).bind
    rintro j a ⟨pass,stop | ⟨loadPc,ready⟩⟩
    · exact .here ((h.waited pass).finish stop)
    apply ((h.waited pass).put he loadPc buf ready).plan.bind
    rintro k c ⟨sent,advancePc⟩
    apply (sent.next he advancePc lt bound).plan.bind
    rintro l d ⟨step,target⟩
    exact ih step target buf.tail (by omega)

theorem setupOrExitPlan (he : EnvValid c6iMetalLayout e) (pos : Position w e sig b₀ i b)
    (built : Built bytes (view b))
    (cur : Cursor dest w e (traceWith e sig b₀) (obsWith e sig b₀) entry i report
      (setupLog ++ writes bytes)) :
    Resume.Plan e sig (ReportStep dest w e sig b₀) i b (fun j c =>
      End w e sig b₀ b.cpu.external j c ∨
      Configured dest w e sig b₀ entry report b.cpu.external bytes j c) := by
  apply (Wait.testRequestPlan (dest := dest) he pos .setup .setup built.pc built.sp).bind
  rintro k a ⟨waited,stop | ⟨proceed,ready⟩⟩
  · exact .here (.inl ⟨waited.pos,waited.frame.mono (fun _ hp => hp.1),stop,waited.sp,
      waited.base.trans built.bp⟩)
  have cert := arm proceed (built.lens.waited waited)
  have plan := waited.pos.follow (dest := dest) he cert (by
    rintro y ⟨_,_,_,ram⟩
    rw [ram]; exact Frame.refl _)
  apply plan.plan.bind
  intro l c mid
  have fr := mid.unchanged (fun _ out => out.2.2.2)
  obtain ⟨y,⟨tx,armed,keep,_⟩,mt,_⟩ := mid.final
  have addr : (view c).regs[13] = 0xea600003 := by rw [mt.regs,armed.port]
  have setup := configure he mid.pos (mt.pc.trans tx) addr (mid.ready ready)
    ((waited.cursor cur).through mid.le mid.silent)
  apply (setup.plan.map (Q := ReportStep dest w e sig b₀) (fun _ _ _ _ _ acc => Or.inr acc)).weaken
  intro j d out
  have rs : (view d).regs = y.regs := Eq.trans out.regs mt.regs
  refine .inr ⟨out.pos,out.cursor,?_,out.ip,?_,?_,?_,out.latch⟩
  · exact (waited.frame.mono (fun _ hp => hp.1)).trans
      ((fr.mono (fun _ hp => hp.1.1)).trans (out.frame.mono fun _ hp => ⟨hp.1.1,hp.2⟩))
  · rw [rs,keep 4 (by decide) (by decide),waited.sp]
  · rw [rs,keep 5 (by decide) (by decide),waited.base,built.bp]
  · rw [rs]; exact armed

theorem outputPlan (he : EnvValid c6iMetalLayout e) (pos : Position w e sig b₀ i b)
    (built : Built bytes (view b))
    (cur : Cursor dest w e (traceWith e sig b₀) (obsWith e sig b₀) entry i report
      (setupLog ++ writes bytes)) :
    Resume.Plan e sig (ReportStep dest w e sig b₀) i b (End w e sig b₀ b.cpu.external) := by
  apply (setupOrExitPlan he pos built cur).bind
  rintro j a (stop | configured)
  · exact .here stop
  have bound : bytes.length ≤ 280 := by simpa using built.buf.1
  apply (configured.start he built.size bound).plan.bind
  rintro k c ⟨sending,pc⟩
  exact streamPlan he sending pc built.buf (Nat.zero_add _)

end Tx

namespace Report

theorem suffixPlan (he : EnvValid c6iMetalLayout e) (pos : Position w e sig b₀ i b)
    (built : Tx.Built bytes (view b)) (saved : Saved r b.cpu.external)
    (cur : Cursor dest w e (traceWith e sig b₀) (obsWith e sig b₀) entry i report
      (setupLog ++ Tx.writes bytes)) :
    Resume.Plan e sig (ReportStep dest w e sig b₀) i b (fun j c =>
      Position w e sig b₀ j c ∧ Restored r (view c) ∧
      Frame (Tx.Retained w) b.cpu.external c.cpu.external) := by
  apply (Tx.outputPlan he pos built cur).bind
  intro k a exitState
  have stack := saved.retained pos.ready.cpu.world exitState.frame
  have cert := restore exitState.pc exitState.sp stack
  have plan := exitState.pos.follow (dest := dest) he cert (by
    rintro y ⟨_,ram⟩
    rw [ram]; exact Frame.refl _)
  apply plan.plan.weaken
  intro j c out
  have fr := out.unchanged (fun _ result => result.2)
  obtain ⟨y,⟨post,_⟩,mt,_⟩ := out.final
  exact ⟨out.pos,post.ofMatches mt,exitState.frame.trans (fr.mono fun _ hp => hp.1.1)⟩

end Report

end Kernel.Proofs.Direct.Console
