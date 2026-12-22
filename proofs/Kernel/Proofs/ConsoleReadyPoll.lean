import Kernel.Proofs.ConsoleRunRequest

namespace Kernel.Proofs.Direct.Console.Wait
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open scoped X86.Runtime.Syntax X86.Machine.Hardware

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

private theorem readyBranch {x : View} {base : Addr}
    (ip : x.pc = 0x20a4a4) (sample : x.regs[10] = 0x60)
    (arg : x.regs[7].setWidth 8 = 0x40) (one : x.regs[6] = 1) (zero : x.regs[8] = 0)
    (sp : x.regs[4] = 0x123fd30) (stack : Saved 0x20a3f3 base x.ram) :
    NicExec.GuardCert 12 x (fun y => y.pc = 0x20a3f7 ∧ y.regs[4] = 0x123fd40 ∧
      y.regs[5] = base ∧ KeepsRegs [0,4,5,9] x.regs y.regs ∧ y.ram = x.ram) := by
  refine (copy (status := 0x60) ip sample).bind (m := 11) ?_
  rintro a ⟨pc,s,r,ka,ma⟩
  have mask : a.regs[7].setWidth 8 = 0x40 := by rw [ka 7 (by decide) (by decide),arg]
  refine (Decide.select pc s mask ((ka 6 (by decide) (by decide)).trans one)).bind (m := 9) ?_
  intro b hb
  have same : b.regs[10].setWidth 8 = 0x60 := by
    rw [hb.keep 10 (by decide) (by decide)]
    exact r
  have k := (ka.mono (d := [0,9]) (by simp)).trans hb.keep
  refine (Decide.classify hb.pc same ((k 8 (by decide) (by decide)).trans zero)).bind (m := 6) ?_
  intro c hc
  have bits : c.regs[9].setWidth 8 = 0x40 := by
    rw [hc.keep 9 (by decide) (by decide)]
    exact hb.masked
  have kc := k.trans (hc.keep.mono (by simp))
  refine (Decide.dispatch (hc.pc.trans (ite_eq_right (by decide))) bits).bind (m := 4) ?_
  rintro d ⟨dp,dr,dm⟩
  have md := dm.trans (hc.ram.trans (hb.ram.trans ma))
  have kd : KeepsRegs [0,9] x.regs d.regs := by rw [dr]; exact kc
  have yes : d.regs[0] = 1 := by
    rw [dr]
    exact hc.hit (by decide) (hb.hit (by decide))
  refine (leave (bp := base) .setup (dp.trans (ite_eq_right (by decide)))
    ((kd 4 (by decide) (by decide)).trans sp) (by rw [md]; exact stack)).bind (m := 2) ?_
  intro t ht
  refine (branch .setup ht.pc).weaken ?_
  rintro y ⟨yp,yr,ym⟩
  rw [ht.keep 0 (by decide) (by decide),yes,ite_eq_right (by decide)] at yp
  rw [yr]
  exact ⟨yp,ht.sp,ht.base,(kd.mono (by simp)).trans (ht.keep.mono (by simp)),
    ym.trans (ht.ram.trans md)⟩

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {dest : Destination}
  {i : Nat} {b₀ b : PlatformState}

variable [Kernel.Proofs.NetworkConfig]

theorem testSetupReadyPlan (he : EnvValid c6iMetalLayout e) (pos : Position w e sig b₀ i b)
    (uart : ∀ k, e.uartStatus k = 0x60)
    (ip : (view b).pc = 0x20a3e9) (sp : (view b).regs[4] = 0x123fd40) :
    Resume.Plan e sig (ReportStep dest w e sig b₀) i b (fun j c =>
      Preserved w e sig b₀ i b j c ∧ (view c).pc = 0x20a3f7 ∧
      uartReadyFor e (traceWith e sig b₀) (obsWith e sig b₀) j 0x40) := by
  have first := pos.follow (dest := dest) he (request .setup ip) (by
    rintro y ⟨_,_,_,ram⟩
    rw [ram]
    exact Frame.refl _)
  apply first.plan.bind
  intro j a ask
  have mem := ask.unchanged (fun _ h => h.2.2.2)
  obtain ⟨y,⟨pc,arg,saved,_⟩,mt,_⟩ := ask.final
  have rsp : (view a).regs[4] = 0x123fd40 := by rw [mt.regs,saved 4 (by decide) (by decide),sp]
  have mask : (view a).regs[7].setWidth 8 = (0x40 : UInt8).toBitVec := by rw [mt.regs,arg]
  apply (beginCall (dest := dest) he ask.pos .setup (mt.pc.trans pc) rsp mask).plan.bind
  intro l t setup
  have req : (regRdi t.cpu).toNat % 256 = (0x40 : UInt8).toNat := by
    have eq := congrArg BitVec.toNat setup.loop.arg
    rw [BitVec.toNat_setWidth] at eq
    exact eq
  have plan := poll (dest := dest) (mask := 0x40) he setup.pos ⟨setup.loop.ip,setup.loop.port⟩ req
  apply (plan.plan.map (Q := ReportStep dest w e sig b₀) (fun _ _ _ _ _ h => Or.inr h)).bind
  rintro _ u ⟨mid,quiet,frame,k,le,rfl,atPc,regs,_,ready⟩
  rw [uart k] at regs ready
  have rs : (view u).regs = Vector.set (view t).regs 10 0x60 := regs
  have keep : KeepsRegs [10] (view t).regs (view u).regs := by
    intro p hp ne
    simp at ne
    simp [rs,Ne.symm ne]
  have cert := readyBranch (x := view u) atPc (by simp [rs])
    (by rw [keep 7 (by decide) (by decide)]; exact setup.loop.arg)
    ((keep 6 (by decide) (by decide)).trans setup.loop.one)
    ((keep 8 (by decide) (by decide)).trans setup.loop.zero)
    ((keep 4 (by decide) (by decide)).trans setup.sp)
    (setup.saved.frame (frame.mono (stack_stable pos.ready.cpu.world)))
  have last := mid.follow (dest := dest) he cert (by
    rintro z ⟨_,_,_,_,ram⟩
    rw [ram]
    exact Frame.refl _)
  apply last.plan.weaken
  intro n c out
  have endFrame := out.unchanged (fun _ h => h.2.2.2.2)
  obtain ⟨z,⟨done,stack,bp,rest,_⟩,matchZ,_⟩ := out.final
  refine ⟨⟨out.pos,Nat.le_trans ask.le (Nat.le_trans setup.le (Nat.le_trans (Nat.le_succ_of_le le) out.le)),
    ask.silent.trans (setup.silent.trans (quiet.trans out.silent)),
    (mem.mono fun _ hp => hp.1).trans
      (setup.frame.trans ((frame.trans endFrame).mono fun _ hp => hp.1)),?_,?_,?_⟩,
    matchZ.pc.trans done,out.ready (ready (by decide) (by decide))⟩
  · rw [matchZ.regs,stack]
  · rw [matchZ.regs,bp,mt.regs,saved 5 (by decide) (by decide)]
  · rw [matchZ.regs]
    have init : KeepsRegs [7] (view b).regs (view a).regs := by rw [mt.regs]; exact saved
    exact (init.mono (by simp)).trans ((setup.keep.mono (by simp)).trans
      ((keep.mono (by simp)).trans (rest.mono (by simp))))

end Kernel.Proofs.Direct.Console.Wait
